module

public import DCH.Unified.JoinDelete.SubOps
import Mathlib.Tactic

/-! Verified 10-field `PointerMachine` helper routines shared by `Engine.lean` and
`Impl.lean`:
1. `unlinkDllCode` — unlink & release one DLL cell and decrement `node[1]`
2. `spliceReportCode` — splice a `ReportPacket10` into a fork's `LocEntry` DLL,
   push onto `intBase[8]` stacks, update child `above` pointers, and link `tailPend`
3. `rebuildExtractorLeafCode` — free old extractor leaf cells & rebuild from `u[2]`
4. `lockstepUpdateLocsCode` — update `u[2]` `LocEntry` locators in-place & free report
5. `clearRootVisCode` — clear `rootVisFlag`/`rootCell` along a chain (for `join`)
6. `buildRootChainCode` — construct `rcRows` DLL from `u[2]` (for `join`)
7. `spliceRootReportCode` — splice new `rootCell`s & rewrite report to `Packet10 d` (for `delete`) -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame Merger Finset FingerTree.Code.Flow
open DCH.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-! ### Common Helper Lemmas for `cReg` Routines -/

theorem rows_insert_union_right {F : ℕ} {h1 h2 : Rows F} {a : ℕ} {v : Fin F → Word}
    (hnot : a ∉ h1) : (h1 ∪ h2).insert a v = h1 ∪ h2.insert a v := by
  apply Finmap.ext_lookup; intro k
  by_cases ek : k = a
  · subst ek; rw [Finmap.lookup_insert, Finmap.lookup_union_right hnot, Finmap.lookup_insert]
  · rw [Finmap.lookup_insert_of_ne _ ek]
    by_cases h1k : k ∈ h1
    · rw [Finmap.lookup_union_left h1k, Finmap.lookup_union_left h1k]
    · rw [Finmap.lookup_union_right h1k, Finmap.lookup_union_right h1k, Finmap.lookup_insert_of_ne _ ek]

theorem seqList_cons_le {R F : ℕ} (g : Fin R) {P Q : Routine R F} {Qs : List (Routine R F)}
    {s u t : Store R F} {k1 k2 p : ℕ}
    (h1 : P.Runs s u k1 p) (h2 : (seqList g (Q :: Qs)).Runs u t k2 p) :
    (seqList g (P :: Q :: Qs)).Runs s t (k1 + 1 + k2) p :=
  (seqList_cons g h1 h2).mono le_rfl (max_le le_rfl le_rfl)

theorem seqList_pair_le {R F : ℕ} (g : Fin R) {P Q : Routine R F}
    {s u t : Store R F} {k1 k2 p : ℕ}
    (h1 : P.Runs s u k1 p) (h2 : Q.Runs u t k2 p) :
    (seqList g [P, Q]).Runs s t (k1 + 1 + k2) p :=
  (seqList_pair g h1 h2).mono le_rfl (max_le le_rfl le_rfl)

theorem preservesEngine_put {M : PhysMerger} (s : Store (Regs M) 10)
    {i : Fin 24} (hi : 10 ≤ i.val) (w : Word) :
    PreservesEngine s (s.put (cReg M i) w) := by
  intro j
  have hne : cReg M ⟨j.val, by omega⟩ ≠ cReg M i := fun h => by
    have := congrArg Fin.val (cReg_inj M h); dsimp at this; omega
  simp [Store.put, Function.update_of_ne hne]

theorem preservesEngine_updHeap {M : PhysMerger} (s : Store (Regs M) 10) (h' : Rows 10) :
    PreservesEngine s ⟨s.reg, h'⟩ :=
  fun _ => rfl

theorem preservesEngine_alloc {M : PhysMerger} (s : Store (Regs M) 10)
    {i : Fin 24} (hi : 10 ≤ i.val) (a : ℕ) (h' : Rows 10) :
    PreservesEngine s ⟨Function.update s.reg (cReg M i) (.ptr a), h'⟩ := by
  intro j
  have hne : cReg M ⟨j.val, by omega⟩ ≠ cReg M i := fun h => by
    have := congrArg Fin.val (cReg_inj M h); dsimp at this; omega
  simp [Function.update_of_ne hne]

/-- Running an `ifEq r rNil` optional single-field update (`updField`) on a heap! -/
theorem ifEq_nil_write_runs {M : PhysMerger} {s : Store (Regs M) 10}
    {rPtr rVal : Fin (Regs M)} {f : Fin 10} {optA : Option ℕ}
    (hptr : s.reg rPtr = optPtr optA)
    (hnil : s.reg (rNil M) = .nil)
    (hin : ∀ a, optA = some a → a ∈ s.heap) :
    (ifEq rPtr (rNil M) (.skip (Regs M) 10) (rWrite rPtr f rVal)).Runs s
      ⟨s.reg, updField s.heap optA f (s.reg rVal)⟩ 2 s.size := by
  cases optA with
  | none =>
    have heq : s.reg rPtr = s.reg (rNil M) := by rw [hptr, hnil]; rfl
    have h1 := ifEq_true (Q := rWrite rPtr f rVal) heq (Routine.skip_runs s)
    exact h1.mono (by omega) (by simp)
  | some a =>
    have hne : s.reg rPtr ≠ s.reg (rNil M) := by rw [hptr, hnil]; simp [optPtr]
    obtain ⟨row, hl⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (hin a rfl))
    have h1 := rWrite_runs s rPtr f rVal (by simpa [optPtr] using hptr) hl
    have h2 := ifEq_false (P := .skip (Regs M) 10) hne h1
    have hEq : updField s.heap (some a) f (s.reg rVal) = s.heap.insert a (Function.update row f (s.reg rVal)) := by
      simp [updField, hl]
    rw [hEq]
    exact h2.mono (by omega) (by simp)

/-- Running an `ifEq rPrev rNil (rWrite rNode fHead rVal) (rWrite rPrev fNext rVal)` link step! -/
theorem ifEq_nil_link_runs {M : PhysMerger} {s : Store (Regs M) 10}
    {rNode rPrev rVal : Fin (Regs M)} {fHead fNext : Fin 10}
    {nodeAddr : ℕ} {nodeRow : Fin 10 → Word} {optPrev : Option ℕ}
    (hnode : s.reg rNode = .ptr nodeAddr)
    (hprev : s.reg rPrev = optPtr optPrev)
    (hnil : s.reg (rNil M) = .nil)
    (hnodeLk : s.heap.lookup nodeAddr = some nodeRow)
    (hprevIn : ∀ pa, optPrev = some pa → pa ∈ s.heap) :
    (ifEq rPrev (rNil M) (rWrite rNode fHead rVal) (rWrite rPrev fNext rVal)).Runs s
      ⟨s.reg, optPrev.elim (s.heap.insert nodeAddr (Function.update nodeRow fHead (s.reg rVal)))
        (fun pa => updField s.heap (some pa) fNext (s.reg rVal))⟩ 2 s.size := by
  cases optPrev with
  | none =>
    have heq : s.reg rPrev = s.reg (rNil M) := by rw [hprev, hnil]; rfl
    exact (ifEq_true (Q := rWrite rPrev fNext rVal) heq (rWrite_runs s rNode fHead rVal hnode hnodeLk)).mono (by omega) (by simp)
  | some pa =>
    have hne : s.reg rPrev ≠ s.reg (rNil M) := by rw [hprev, hnil]; simp [optPtr]
    obtain ⟨row, hl⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (hprevIn pa rfl))
    have h1 := rWrite_runs s rPrev fNext rVal (by simpa [optPtr] using hprev) hl
    have hEq : updField s.heap (some pa) fNext (s.reg rVal) = s.heap.insert pa (Function.update row fNext (s.reg rVal)) := by
      simp [updField, hl]
    simp only [Option.elim_some, hEq]
    exact (ifEq_false hne h1).mono (by omega) (by simp)

/-! ### Routine 1: `unlinkDllCode` -/

/-- Unlinks `rA1` (a cell in `rA0`'s DLL rooted at `rA0[2]`), decrements `rA0[1]`,
frees `rA1`, and returns `(cPrev, cNext)` in `(rA2, rA3)`. Preserves `cReg M 0..9` and `rA0`. -/
def unlinkDllCode (M : PhysMerger) : Routine (Regs M) 10 :=
  seqList (rNil M) [
    rRead (rA1 M) 2 (rA2 M),
    rRead (rA1 M) 1 (rA3 M),
    ifEq (rA2 M) (rNil M) (rWrite (rA0 M) 2 (rA3 M)) (rWrite (rA2 M) 1 (rA3 M)),
    ifEq (rA3 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA3 M) 2 (rA2 M)),
    rRead (rA0 M) 1 (rA4 M),
    rConst 1 (rA5 M),
    rArith .sub (rA4 M) (rA5 M) (rA4 M),
    rWrite (rA0 M) 1 (rA4 M),
    rFree (rA1 M)
  ]

theorem unlinkDll_runs (M : PhysMerger) {α : Type}
    {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    (hupd1 : ∀ x n n' p, Function.update (mkRowFn x n p) 1 (optPtr n') = mkRowFn x n' p)
    (hupd2 : ∀ x n p p', Function.update (mkRowFn x n p) 2 (optPtr p') = mkRowFn x n p')
    (hf1 : ∀ x n p, mkRowFn x n p 1 = optPtr n)
    (hf2 : ∀ x n p, mkRowFn x n p 2 = optPtr p)
    {nodeAddr a : ℕ} {x : α} {A B : List (ℕ × α)} {headOpt : Option ℕ}
    {nodeRow : Fin 10 → Word} {dllRows frame : Rows 10}
    (hd : DLL mkRowFn dllRows none headOpt (A ++ (a, x) :: B))
    (hnodeNotDll : nodeAddr ∉ dllRows)
    (hnodeRow1 : nodeRow 1 = .scalar ((A ++ (a, x) :: B).length : ℝ))
    (hnodeRow2 : nodeRow 2 = optPtr headOpt)
    (hdis : (dllRows.insert nodeAddr nodeRow).Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = dllRows.insert nodeAddr nodeRow ∪ frame)
    (hA0 : s.reg (rA0 M) = .ptr nodeAddr)
    (hA1 : s.reg (rA1 M) = .ptr a)
    (hNil : s.reg (rNil M) = .nil) :
    ∃ t dllRows',
      let head' := (A ++ B).head?.map Prod.fst
      let nodeRow' := Function.update (Function.update nodeRow 2 (optPtr head')) 1
        (.scalar ((A ++ B).length : ℝ))
      (unlinkDllCode M).Runs s t 25 s.size ∧
      t.heap = dllRows'.insert nodeAddr nodeRow' ∪ frame ∧
      (dllRows'.insert nodeAddr nodeRow').Disjoint frame ∧
      nodeAddr ∉ dllRows' ∧
      DLL mkRowFn dllRows' none head' (A ++ B) ∧
      t.reg (rA0 M) = .ptr nodeAddr ∧
      t.reg (rA2 M) = optPtr (A.getLast?.map Prod.fst) ∧
      t.reg (rA3 M) = optPtr (B.head?.map Prod.fst) ∧
      PreservesEngine s t := by
  let cPrev := A.getLast?.map Prod.fst
  let cNext := B.head?.map Prod.fst
  let head' := (A ++ B).head?.map Prod.fst
  have hlenPos : A.length < (A ++ (a, x) :: B).length := by rw [List.length_append, List.length_cons]; omega
  have haAt := hd.lookup_at hlenPos
  have hgetA : (A ++ (a, x) :: B)[A.length] = (a, x) := by rw [List.getElem_append_right (le_refl _)]; simp
  have hnxtA : (A ++ (a, x) :: B)[A.length + 1]?.map Prod.fst = cNext := by
    rw [List.getElem?_append_right (by omega), show A.length + 1 - A.length = 1 by omega]
    cases B <;> rfl
  have hprvA : (if _h0 : A.length = 0 then (none : Option ℕ) else some (A ++ (a, x) :: B)[A.length - 1].1) = cPrev := by
    by_cases hA : A = []
    · simp [hA, cPrev]
    · have hpos : A.length ≠ 0 := by have := List.length_pos_of_ne_nil hA; omega
      simp only [hpos, ↓reduceDIte, cPrev, List.getLast?_eq_getLast_of_ne_nil hA, Option.map_some, Option.some.injEq]
      rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
  rw [hgetA, hnxtA, hprvA] at haAt
  have haInDll : a ∈ dllRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some haAt)
  have hneAN : a ≠ nodeAddr := fun e => hnodeNotDll (e ▸ haInDll)
  have hnotF_N : nodeAddr ∉ frame := fun m => hdis nodeAddr (Finmap.mem_insert.mpr (.inl rfl)) m
  have hnotF_dll : ∀ k ∈ dllRows, k ∉ frame := fun k hk hf => hdis k (Finmap.mem_insert.mpr (.inr hk)) hf
  have hlkA : s.heap.lookup a = some (mkRowFn x cNext cPrev) := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr haInDll)),
      Finmap.lookup_insert_of_ne _ hneAN, haAt]
  have hlkN : s.heap.lookup nodeAddr = some nodeRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  -- Step 1 & 2: read cPrev and cNext
  have p1 := rRead_runs s (rA1 M) 2 (rA2 M) hA1 hlkA
  let s1 := s.put (rA2 M) (optPtr cPrev)
  have hs1 : s.put (rA2 M) (mkRowFn x cNext cPrev 2) = s1 := by simp [s1, hf2]
  rw [hs1] at p1
  have p2 := rRead_runs s1 (rA1 M) 1 (rA3 M) (by simp [s1, Store.put, hA1]) hlkA
  let s2 := s1.put (rA3 M) (optPtr cNext)
  have hs2 : s1.put (rA3 M) (mkRowFn x cNext cPrev 1) = s2 := by simp [s2, hf1]
  rw [hs2] at p2
  -- Verify cPrev and cNext live in dllRows (when some)
  have hcPrevIn : ∀ pa, cPrev = some pa → pa ∈ dllRows := by
    intro pa hpa
    by_cases hA : A = []
    · simp [cPrev, hA] at hpa
    · have hgl : A.getLast? = some (A.getLast hA) := List.getLast?_eq_getLast_of_ne_nil hA
      simp only [cPrev, hgl, Option.map_some, Option.some.injEq] at hpa
      have hm : pa ∈ (A ++ (a, x) :: B).map Prod.fst :=
        List.mem_map.mpr ⟨A.getLast hA, List.mem_append_left _ (List.getLast_mem hA), hpa⟩
      exact Finmap.mem_keys.mp (hd.keys_eq.1 ▸ List.mem_toFinset.mpr hm)
  have hcNextIn : ∀ na, cNext = some na → na ∈ dllRows := by
    intro na hna
    cases hB : B with
    | nil => simp [cNext, hB] at hna
    | cons b0 bs =>
      simp only [cNext, hB, List.head?_cons, Option.map_some, Option.some.injEq] at hna
      have hm : na ∈ (A ++ (a, x) :: B).map Prod.fst :=
        List.mem_map.mpr ⟨b0, List.mem_append_right _ (List.Mem.tail _ (by rw [hB]; exact List.Mem.head _)), hna⟩
      exact Finmap.mem_keys.mp (hd.keys_eq.1 ▸ List.mem_toFinset.mpr hm)
  -- Step 3: link cPrev or nodeRow[2] to cNext
  have p3 := ifEq_nil_link_runs (s := s2) (rNode := rA0 M) (rPrev := rA2 M) (rVal := rA3 M)
    (fHead := 2) (fNext := 1) (nodeAddr := nodeAddr) (nodeRow := nodeRow) (optPrev := cPrev)
    (by simp [s2, s1, Store.put, hA0]) (by simp [s2, s1, Store.put])
    (by simp [s2, s1, Store.put, hNil]) hlkN
    (fun pa hpa => by
      change pa ∈ s.heap; rw [hheap]
      exact Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (hcPrevIn pa hpa)))))
  let h1Dll := updField dllRows cPrev 1 (optPtr cNext)
  let nodeRow1 := Function.update nodeRow 2 (optPtr head')
  have hhead' : cPrev.elim (Function.update nodeRow 2 (optPtr cNext)) (fun _ => nodeRow) = nodeRow1 := by
    by_cases hA : A = []
    · have hcp : cPrev = none := by simp [cPrev, hA]
      have hhe : head' = cNext := by simp [head', cNext, hA]
      simp [hcp, hhe, nodeRow1]
    · have hcp : cPrev = some (A.getLast hA).1 := by
        simp [cPrev, List.getLast?_eq_getLast_of_ne_nil hA]
      have hhe : head' = headOpt := by
        rw [hd.head_eq]; simp only [head']
        rw [List.head?_append_of_ne_nil _ hA, List.head?_append_of_ne_nil _ hA]
      simp only [hcp, Option.elim_some, nodeRow1, hhe]
      funext k; by_cases hk : k = 2
      · subst hk; simp [hnodeRow2]
      · simp [Function.update_of_ne hk]
  have hs3Heap : cPrev.elim (s2.heap.insert nodeAddr (Function.update nodeRow 2 (s2.reg (rA3 M))))
      (fun pa => updField s2.heap (some pa) 1 (s2.reg (rA3 M))) =
      h1Dll.insert nodeAddr nodeRow1 ∪ frame := by
    have hr3 : s2.reg (rA3 M) = optPtr cNext := by simp [s2, Store.put]
    have hh2 : s2.heap = dllRows.insert nodeAddr nodeRow ∪ frame := hheap
    rw [hr3, hh2]
    cases hc : cPrev with
    | none =>
      have hnr : Function.update nodeRow 2 (optPtr cNext) = nodeRow1 := by simpa [hc] using hhead'
      rw [Option.elim_none, rows_insert_union hnotF_N, rows_insert_insert, hnr]
      simp [h1Dll, hc]
    | some pa =>
      have hpaDll : pa ∈ dllRows := hcPrevIn pa hc
      have hnePN : pa ≠ nodeAddr := fun e => hnodeNotDll (e ▸ hpaDll)
      have hnr : nodeRow = nodeRow1 := by simpa [hc] using hhead'
      rw [Option.elim_some, updField_union_left 1 (optPtr cNext) hdis (fun _ h => Finmap.mem_insert.mpr (.inr (Option.some.inj h ▸ hpaDll)))]
      congr 1
      obtain ⟨rp, hlp⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hpaDll)
      have hlk' : (dllRows.insert nodeAddr nodeRow).lookup pa = some rp := by
        rw [Finmap.lookup_insert_of_ne _ hnePN, hlp]
      simp only [h1Dll, hc, updField, hlk', hlp]
      rw [hnr]
      apply Finmap.ext_lookup; intro k
      by_cases ek : k = nodeAddr
      · subst ek; rw [Finmap.lookup_insert_of_ne _ hnePN.symm, Finmap.lookup_insert, Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ ek]
        by_cases ep : k = pa
        · subst ep; simp
        · rw [Finmap.lookup_insert_of_ne _ ep, Finmap.lookup_insert_of_ne _ ek, Finmap.lookup_insert_of_ne _ ep]
  rw [hs3Heap] at p3
  let s3 : Store (Regs M) 10 := ⟨s2.reg, h1Dll.insert nodeAddr nodeRow1 ∪ frame⟩
  -- Step 4: if cNext ≠ nil, write cNext[2] := cPrev
  have h1NodeNot : nodeAddr ∉ h1Dll := fun m => hnodeNotDll (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m))
  have h1Dis : (h1Dll.insert nodeAddr nodeRow1).Disjoint frame := by
    rw [rows_disjoint_iff_keys, keys_insert_eq, updField_keys, ← keys_insert_eq, ← rows_disjoint_iff_keys]; exact hdis
  have hcNextIn1 : ∀ na, cNext = some na → na ∈ h1Dll := fun na hna =>
    Finmap.mem_keys.mp ((updField_keys ..).symm ▸ Finmap.mem_keys.mpr (hcNextIn na hna))
  have p4 := ifEq_nil_write_runs (s := s3) (rPtr := rA3 M) (rVal := rA2 M) (f := 2) (optA := cNext)
    (by simp [s3, s2, Store.put]) (by simp [s3, s2, s1, Store.put, hNil])
    (fun na hna => Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (hcNextIn1 na hna)))))
  let h2Dll := updField h1Dll cNext 2 (optPtr cPrev)
  have hs4Heap : updField s3.heap cNext 2 (s3.reg (rA2 M)) = h2Dll.insert nodeAddr nodeRow1 ∪ frame := by
    have hr2 : s3.reg (rA2 M) = optPtr cPrev := by simp [s3, s2, s1, Store.put]
    rw [hr2]
    change updField (h1Dll.insert nodeAddr nodeRow1 ∪ frame) cNext 2 (optPtr cPrev) = _
    rw [updField_union_left 2 (optPtr cPrev) h1Dis (fun na hna => Finmap.mem_insert.mpr (.inr (hcNextIn1 na hna)))]
    congr 1
    cases hc : cNext with
    | none => simp [h2Dll, hc]
    | some na =>
      have hna1 : na ∈ h1Dll := hcNextIn1 na hc
      have hneNN : na ≠ nodeAddr := fun e => h1NodeNot (e ▸ hna1)
      obtain ⟨rn, hln⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hna1)
      have hlk' : (h1Dll.insert nodeAddr nodeRow1).lookup na = some rn := by
        rw [Finmap.lookup_insert_of_ne _ hneNN, hln]
      simp only [h2Dll, hc, updField, hlk', hln]
      apply Finmap.ext_lookup; intro k
      by_cases ek : k = nodeAddr
      · subst ek; rw [Finmap.lookup_insert_of_ne _ hneNN.symm, Finmap.lookup_insert, Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ ek]
        by_cases en : k = na
        · subst en; simp
        · rw [Finmap.lookup_insert_of_ne _ en, Finmap.lookup_insert_of_ne _ ek, Finmap.lookup_insert_of_ne _ en]
  rw [hs4Heap] at p4
  let s4 : Store (Regs M) 10 := ⟨s2.reg, h2Dll.insert nodeAddr nodeRow1 ∪ frame⟩
  -- Steps 5–8: decrement nodeRow1[1]
  have hlkN4 : s4.heap.lookup nodeAddr = some nodeRow1 := by
    rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have hnr1_1 : nodeRow1 1 = .scalar ((A ++ (a, x) :: B).length : ℝ) := by
    simp [nodeRow1, hnodeRow1]
  have p5 := rRead_runs s4 (rA0 M) 1 (rA4 M) (by simp [s4, s2, s1, Store.put, hA0]) hlkN4
  let s5 := s4.put (rA4 M) (.scalar ((A ++ (a, x) :: B).length : ℝ))
  have hs5 : s4.put (rA4 M) (nodeRow1 1) = s5 := by simp [s5, hnr1_1]
  rw [hs5] at p5
  have p6 := rConst_runs s5 1 (rA5 M)
  let s6 := s5.put (rA5 M) (.scalar 1)
  have p7 := rArith_runs s6 .sub (rA4 M) (rA5 M) (rA4 M) (vx := ((A ++ (a, x) :: B).length : ℝ)) (vy := 1)
    (by simp [s6, s5, Store.put]) (by simp [s6, Store.put])
  have hsubEq : (((A ++ (a, x) :: B).length : ℝ) - 1) = ((A ++ B).length : ℝ) := by
    simp [List.length_append, List.length_cons]; ring
  let s7 := s6.put (rA4 M) (.scalar ((A ++ B).length : ℝ))
  have hs7 : s6.put (rA4 M) (.scalar (Arithmetic.sub.eval ((A ++ (a, x) :: B).length : ℝ) 1)) = s7 := by
    simp only [s7, Arithmetic.eval, hsubEq]
  rw [hs7] at p7
  have p8 := rWrite_runs s7 (rA0 M) 1 (rA4 M) (by simp [s7, s6, s5, s4, s2, s1, Store.put, hA0]) hlkN4
  let nodeRow' := Function.update nodeRow1 1 (.scalar ((A ++ B).length : ℝ))
  have hs8Heap : s7.heap.insert nodeAddr (Function.update nodeRow1 1 (s7.reg (rA4 M))) =
      h2Dll.insert nodeAddr nodeRow' ∪ frame := by
    have hr4 : s7.reg (rA4 M) = .scalar ((A ++ B).length : ℝ) := by simp [s7, Store.put]
    change (h2Dll.insert nodeAddr nodeRow1 ∪ frame).insert nodeAddr _ = _
    rw [hr4, rows_insert_union hnotF_N, rows_insert_insert]
  rw [hs8Heap] at p8
  let s8 : Store (Regs M) 10 := ⟨s7.reg, h2Dll.insert nodeAddr nodeRow' ∪ frame⟩
  -- Step 9: free a (`rFree (rA1 M)`)
  have haIn2 : a ∈ h2Dll := Finmap.mem_keys.mp ((updField_keys ..).symm ▸ (updField_keys ..).symm ▸ Finmap.mem_keys.mpr haInDll)
  have haIn8 : a ∈ s8.heap := Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr haIn2)))
  have p9 := rFree_runs s8 (rA1 M) (by simp [s8, s7, s6, s5, s4, s2, s1, Store.put, hA1]) haIn8
  let dllRows' := h2Dll.erase a
  have hNotN' : nodeAddr ∉ dllRows' := fun m => h1NodeNot (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr (Finmap.mem_erase.mp m).2))
  have hDis' : (dllRows'.insert nodeAddr nodeRow').Disjoint frame := by
    intro k hk hf
    rcases Finmap.mem_insert.mp hk with rfl | hkd
    · exact hnotF_N hf
    · have hk0 : k ∈ dllRows := Finmap.mem_keys.mp (updField_keys .. ▸ updField_keys .. ▸ Finmap.mem_keys.mpr (Finmap.mem_erase.mp hkd).2)
      exact hnotF_dll k hk0 hf
  have hs9Heap : s8.heap.erase a = dllRows'.insert nodeAddr nodeRow' ∪ frame := by
    change (h2Dll.insert nodeAddr nodeRow' ∪ frame).erase a = _
    rw [rows_erase_union (hnotF_dll a haInDll)]
    congr 1
    apply Finmap.ext_lookup; intro k
    by_cases ek : k = a
    · subst ek; rw [Finmap.lookup_erase, Finmap.lookup_insert_of_ne _ hneAN, Finmap.lookup_erase]
    · rw [Finmap.lookup_erase_ne ek]
      by_cases en : k = nodeAddr
      · subst en; simp
      · rw [Finmap.lookup_insert_of_ne _ en, Finmap.lookup_insert_of_ne _ en, Finmap.lookup_erase_ne ek]
  rw [hs9Heap] at p9
  let t : Store (Regs M) 10 := ⟨s7.reg, dllRows'.insert nodeAddr nodeRow' ∪ frame⟩
  -- Size equalities (no allocations!)
  have hsz3 : s3.size = s.size := by
    simp only [Store.size, s3, hheap]
    rw [rows_union_card h1Dis, rows_union_card hdis,
      keys_insert_card_of_notMem _ (fun m => h1NodeNot (Finmap.mem_keys.mp m)),
      keys_insert_card_of_notMem _ (fun m => hnodeNotDll (Finmap.mem_keys.mp m)), updField_keys]
  have h2NodeNot : nodeAddr ∉ h2Dll := fun m => h1NodeNot (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m))
  have h2Dis : (h2Dll.insert nodeAddr nodeRow1).Disjoint frame := by
    rw [rows_disjoint_iff_keys, keys_insert_eq, updField_keys, ← keys_insert_eq, ← rows_disjoint_iff_keys]; exact h1Dis
  have hsz4 : s4.size = s.size := by
    simp only [Store.size, s4, hheap]
    rw [rows_union_card h2Dis, rows_union_card hdis,
      keys_insert_card_of_notMem _ (fun m => h2NodeNot (Finmap.mem_keys.mp m)),
      keys_insert_card_of_notMem _ (fun m => hnodeNotDll (Finmap.mem_keys.mp m)), updField_keys, updField_keys]
  have hsz8 : s8.size = s.size := by
    have h2Dis' : (h2Dll.insert nodeAddr nodeRow').Disjoint frame := by
      rw [rows_disjoint_iff_keys, keys_insert_eq, ← keys_insert_eq, ← rows_disjoint_iff_keys]; exact h2Dis
    simp only [Store.size, s8, hheap]
    rw [rows_union_card h2Dis', rows_union_card hdis,
      keys_insert_card_of_notMem _ (fun m => h2NodeNot (Finmap.mem_keys.mp m)),
      keys_insert_card_of_notMem _ (fun m => hnodeNotDll (Finmap.mem_keys.mp m)), updField_keys, updField_keys]
  have hcomb := seqList_cons (rNil M) p1 (seqList_cons (rNil M) p2 (seqList_cons (rNil M) p3
    (seqList_cons (rNil M) p4 (seqList_cons (rNil M) p5 (seqList_cons (rNil M) p6
      (seqList_cons (rNil M) p7 (seqList_pair (rNil M) p8 p9)))))))
  have hszs : s1.size = s.size ∧ s2.size = s.size ∧ s5.size = s.size ∧ s6.size = s.size ∧ s7.size = s.size :=
    ⟨rfl, rfl, hsz4, hsz4, hsz4⟩
  refine ⟨t, dllRows', hcomb.mono (by omega) (by omega), rfl, hDis', hNotN',
    hd.unlink_mid hupd1 hupd2,
    by simp [t, s7, s6, s5, s4, s2, s1, Store.put, hA0],
    by simp [t, s7, s6, s5, s4, s2, s1, Store.put, cPrev],
    by simp [t, s7, s6, s5, s4, s2, s1, Store.put, cNext], ?_⟩
  exact (((((preservesEngine_put s (i := 12) (by decide) _).trans
    (preservesEngine_put s1 (i := 13) (by decide) _)).trans
    (preservesEngine_updHeap s2 _)).trans
    (preservesEngine_updHeap s3 _)).trans
    (preservesEngine_put s4 (i := 14) (by decide) _)).trans
    (((preservesEngine_put s5 (i := 15) (by decide) _).trans
      (preservesEngine_put s6 (i := 14) (by decide) _)).trans
      (preservesEngine_updHeap s7 _))

/-- Appending one fresh cell `(a, x)` at the tail of a forward-built DLL segment `S`
starting after `initPrev`! -/
theorem DLL.snoc {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    (hupd1 : ∀ x n n' p, Function.update (mkRowFn x n p) 1 (optPtr n') = mkRowFn x n' p)
    {segH : Rows 10} {initPrev segHead : Option ℕ} {S : List (ℕ × α)}
    (hd : DLL mkRowFn segH initPrev segHead S) {a : ℕ} {x : α} (hnot : a ∉ segH) :
    let segH1 := updField segH (S.getLast?.map Prod.fst) 1 (.ptr a)
    let newRow := mkRowFn x none ((S.getLast?.map Prod.fst).or initPrev)
    DLL mkRowFn (segH1.insert a newRow) initPrev (segHead.or (some a)) (S ++ [(a, x)]) := by
  dsimp only
  obtain ⟨hHead, hnd, hkeys, hlk⟩ := DLL_iff.mp hd
  have haNotS : a ∉ S.map Prod.fst := fun m => hnot (Finmap.mem_keys.mp (hkeys ▸ List.mem_toFinset.mpr m))
  let segH1 := updField segH (S.getLast?.map Prod.fst) 1 (.ptr a)
  let newRow := mkRowFn x none ((S.getLast?.map Prod.fst).or initPrev)
  apply DLL_iff.mpr
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases S with
    | nil => rw [hHead]; rfl
    | cons s0 ss => rw [hHead]; rfl
  · rw [List.map_append, List.map_singleton, List.nodup_append]
    exact ⟨hnd, List.nodup_singleton a, fun y hy z hz eq => by
      have hz' : z = a := List.mem_singleton.mp hz; subst hz'; subst eq; exact haNotS hy⟩
  · rw [keys_insert_eq, updField_keys, hkeys, List.map_append, List.map_singleton, List.toFinset_append,
      List.toFinset_cons, List.toFinset_nil]
    ext k; simp
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < S.length
    · have hget : (S ++ [(a, x)])[i] = S[i] := List.getElem_append_left hlt
      have hne : S[i].1 ≠ a := fun eq => haNotS (List.mem_map.mpr ⟨S[i], List.getElem_mem hlt, eq⟩)
      rw [hget, Finmap.lookup_insert_of_ne _ hne]
      have hprevEq : (if _h0 : i = 0 then initPrev else some (S ++ [(a, x)])[i - 1].1) =
          (if _h0 : i = 0 then initPrev else some S[i - 1].1) := by
        split_ifs with h0
        · rfl
        · rw [List.getElem_append_left (by omega)]
      by_cases hlast : i + 1 = S.length
      · have hSne : S ≠ [] := by intro e; rw [e] at hlt; simp at hlt
        have hgl : S.getLast?.map Prod.fst = some S[i].1 := by
          rw [List.getLast?_eq_getLast_of_ne_nil hSne, Option.map_some, List.getLast_eq_getElem]
          have hidx : S.length - 1 = i := by omega
          simp only [hidx]
        have hnxt : (S ++ [(a, x)])[i + 1]?.map Prod.fst = some a := by
          rw [List.getElem?_append_right (by omega), show i + 1 - S.length = 0 by omega]; rfl
        change (updField segH (S.getLast?.map Prod.fst) 1 (.ptr a)).lookup S[i].1 = _
        rw [hgl, updField_lookup_self 1 (.ptr a) (hlk i hlt)]
        have hup := hupd1 S[i].2 (S[i + 1]?.map Prod.fst) (some a) (if _h0 : i = 0 then initPrev else some S[i - 1].1)
        simp only [optPtr] at hup
        rw [hup, hnxt, hprevEq]
      · have hlt1 : i + 1 < S.length := by omega
        have hSne : S ≠ [] := by intro e; rw [e] at hlt; simp at hlt
        have hneLast : S.getLast?.map Prod.fst ≠ some S[i].1 := by
          rw [List.getLast?_eq_getLast_of_ne_nil hSne, Option.map_some, List.getLast_eq_getElem]
          intro eq
          have h1 := Option.some.inj eq
          have hinj := List.nodup_iff_injective_getElem.mp hnd
          have hfin : (⟨S.length - 1, by simp; omega⟩ : Fin (S.map Prod.fst).length) = ⟨i, by simp; omega⟩ :=
            hinj (by simpa using h1)
          have hval := congrArg Fin.val hfin; dsimp at hval; omega
        rw [updField_lookup_ne 1 (.ptr a) hneLast, hlk i hlt, hprevEq]
        have hnxt : (S ++ [(a, x)])[i + 1]?.map Prod.fst = S[i + 1]?.map Prod.fst :=
          by rw [List.getElem?_append_left hlt1]
        rw [hnxt]
    · have hiEq : i = S.length := by omega
      have hget : (S ++ [(a, x)])[i] = (a, x) := by
        rw [List.getElem_append_right (by omega)]; simp [hiEq]
      have hnxt : (S ++ [(a, x)])[i + 1]?.map Prod.fst = none := by
        rw [List.getElem?_eq_none (by rw [List.length_append, List.length_singleton]; omega)]; rfl
      have hprv : (if _h0 : i = 0 then initPrev else some (S ++ [(a, x)])[i - 1].1) =
          (S.getLast?.map Prod.fst).or initPrev := by
        by_cases hS : S = []
        · subst hS; simp [hiEq]
        · have hpos : i ≠ 0 := by have := List.length_pos_of_ne_nil hS; omega
          simp only [hpos, ↓reduceDIte, List.getLast?_eq_getLast_of_ne_nil hS, Option.map_some, Option.some_or]
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
          have hidx : i - 1 = S.length - 1 := by omega
          simp only [hidx]
      rw [hget, Finmap.lookup_insert, hnxt, hprv]

/-! ### Routine 2: `lockstepUpdateLocsCode` -/

/-- Walks `u[2]` (`rA0`) and a `ReportPacket10` (`rA1`) of the same points in lockstep,
updating each `LocEntry`'s `mergerLoc` (field `3`), `side := 1` (field `5`), `below := nil`
(field `6`), and releasing each report cell (`rFree`). Zero allocations! -/
def lockstepUpdateLocsCode (M : PhysMerger) : Routine (Regs M) 10 :=
  seqList (rNil M) [
    rConst 1 (rA2 M),
    repeatWhileNeq (rA0 M) (rNil M) (rNil M) (seqList (rNil M) [
      rRead (rA1 M) 3 (rA3 M),
      rRead (rA1 M) 1 (rA4 M),
      rWrite (rA0 M) 3 (rA3 M),
      rWrite (rA0 M) 5 (rA2 M),
      rWrite (rA0 M) 6 (rNil M),
      rFree (rA1 M),
      rRead (rA0 M) 1 (rA0 M),
      rCopy (rA4 M) (rA1 M)
    ])
  ]

theorem lockstepUpdateLocs_runs (M : PhysMerger) {d : Directory} {locOld locNew : LocatorTable}
    {forkNode : ℕ} {oldSide : Point → Bool} {oldBelow : Point → Option ℕ} {above : ℕ → Option ℕ}
    {entries : List (ℕ × Point)} {prevOpt headOpt : Option ℕ}
    {eRows outRows frame : Rows 10} {outAddrs : List ℕ}
    (hd : DLL (fun q n p => locEntryRow (d.base q) n p (locOld.locate q) forkNode (oldSide q) (oldBelow q) (above (d.base q)))
      eRows prevOpt headOpt entries)
    (hrep : ReportPacket10 d (eRows ∪ outRows ∪ frame) locNew (optPtr outAddrs.head?) (entries.map Prod.snd) outAddrs)
    (houtKeys : outRows.keys = outAddrs.toFinset) (houtNd : outAddrs.Nodup)
    (hdisEO : eRows.Disjoint outRows) (hdisEF : eRows.Disjoint frame) (hdisOF : outRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = eRows ∪ outRows ∪ frame)
    (hA0 : s.reg (rA0 M) = optPtr headOpt)
    (hA1 : s.reg (rA1 M) = optPtr outAddrs.head?)
    (hNil : s.reg (rNil M) = .nil) :
    ∃ t eRows',
      (lockstepUpdateLocsCode M).Runs s t (20 * entries.length + 5) s.size ∧
      t.heap = eRows' ∪ frame ∧
      eRows'.keys = eRows.keys ∧
      DLL (fun q n p => locEntryRow (d.base q) n p (locNew.locate q) forkNode true none (above (d.base q)))
        eRows' prevOpt headOpt entries ∧
      PreservesEngine s t := by
  let body : Routine (Regs M) 10 := seqList (rNil M) [
    rRead (rA1 M) 3 (rA3 M), rRead (rA1 M) 1 (rA4 M),
    rWrite (rA0 M) 3 (rA3 M), rWrite (rA0 M) 5 (rA2 M), rWrite (rA0 M) 6 (rNil M),
    rFree (rA1 M), rRead (rA0 M) 1 (rA0 M), rCopy (rA4 M) (rA1 M)]
  let loop := repeatWhileNeq (rA0 M) (rNil M) (rNil M) body
  have hloop : ∀ (es : List (ℕ × Point)) (oas : List ℕ) (preOpt hdOpt : Option ℕ)
      (eR oR fr : Rows 10) (st : Store (Regs M) 10),
      DLL (fun q n p => locEntryRow (d.base q) n p (locOld.locate q) forkNode (oldSide q) (oldBelow q) (above (d.base q)))
        eR preOpt hdOpt es →
      ReportPacket10 d (eR ∪ oR ∪ fr) locNew (optPtr oas.head?) (es.map Prod.snd) oas →
      oR.keys = oas.toFinset → oas.Nodup →
      eR.Disjoint oR → eR.Disjoint fr → oR.Disjoint fr →
      st.heap = eR ∪ oR ∪ fr →
      st.reg (rA0 M) = optPtr hdOpt →
      st.reg (rA1 M) = optPtr oas.head? →
      st.reg (rA2 M) = .scalar 1 →
      st.reg (rNil M) = .nil →
      ∃ t eR',
        loop.Runs st t (20 * es.length + 1) st.size ∧
        t.heap = eR' ∪ fr ∧
        eR'.keys = eR.keys ∧
        DLL (fun q n p => locEntryRow (d.base q) n p (locNew.locate q) forkNode true none (above (d.base q)))
          eR' preOpt hdOpt es ∧
        PreservesEngine st t := by
    intro es
    induction es with
    | nil =>
      intro oas preOpt hdOpt eR oR fr st hde hre hoK _ _ _ _ hhp h0 _ _ hN
      obtain ⟨rfl, rfl⟩ := hde
      cases oas with
      | cons _ _ => exact hre.elim
      | nil =>
        have hoEmpty : oR = ∅ := by
          apply Finmap.ext_lookup; intro k; rw [Finmap.lookup_empty, Finmap.lookup_eq_none]
          intro m; have := Finmap.mem_keys.mpr m; rw [hoK] at this; simp at this
        have hheq : st.heap = ∅ ∪ fr := by rw [hhp, hoEmpty]; ext k; simp
        exact ⟨st, ∅, whileNeq_done (by rw [h0, hN]; rfl), hheq, rfl, ⟨rfl, rfl⟩, PreservesEngine.refl st⟩
    | cons eq_ rest ih =>
      obtain ⟨e, q⟩ := eq_
      intro oas preOpt hdOpt eR oR fr st hde hre hoK hoNd hdEO hdEF hdOF hhp h0 h1 h2 hN
      cases oas with
      | nil => exact hre.elim
      | cons oa orest =>
        obtain ⟨rfl, restE, heNotRest, rfl, hrestE⟩ := hde
        obtain ⟨_, oRow, hlkO, _, ho3, htailRep⟩ := hre
        obtain ⟨hoaNotOrest, hndOrest⟩ := List.nodup_cons.mp hoNd
        let oldRow := locEntryRow (d.base q) (rest.head?.map Prod.fst) preOpt (locOld.locate q) forkNode (oldSide q) (oldBelow q) (above (d.base q))
        have heInE : e ∈ restE.insert e oldRow := Finmap.mem_insert.mpr (.inl rfl)
        have hoaInO : oa ∈ oR := Finmap.mem_keys.mp (hoK ▸ List.mem_toFinset.mpr (List.Mem.head _))
        have heNeOa : e ≠ oa := fun eq => hdEO e heInE (eq ▸ hoaInO)
        have heNotFr : e ∉ fr := fun m => hdEF e heInE m
        have hoaNotFr : oa ∉ fr := fun m => hdOF oa hoaInO m
        have hoaNotE : oa ∉ restE.insert e oldRow := fun m => hdEO oa m hoaInO
        have hlkE : st.heap.lookup e = some oldRow := by
          rw [hhp, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl heInE)),
            Finmap.lookup_union_left heInE, Finmap.lookup_insert]
        have hlkO' : st.heap.lookup oa = some oRow := hhp ▸ hlkO
        have ho1 : oRow 1 = optPtr orest.head? := by
          cases rest with
          | nil =>
            cases orest with
            | nil => exact htailRep
            | cons _ _ => exact htailRep.elim
          | cons _ _ =>
            cases orest with
            | nil => exact htailRep.elim
            | cons _ _ => exact htailRep.1
        -- Execute 8 instructions of loop body
        have p1 := rRead_runs st (rA1 M) 3 (rA3 M) (by simpa [optPtr] using h1) hlkO'
        let st1 := st.put (rA3 M) (.ptr (locNew.locate q))
        have hp1 : st.put (rA3 M) (oRow 3) = st1 := by simp [st1, ho3]
        rw [hp1] at p1
        have p2 := rRead_runs st1 (rA1 M) 1 (rA4 M) (by simp [st1, Store.put, h1, optPtr]) hlkO'
        let st2 := st1.put (rA4 M) (optPtr orest.head?)
        have hp2 : st1.put (rA4 M) (oRow 1) = st2 := by simp [st2, ho1]
        rw [hp2] at p2
        let r1 := Function.update oldRow 3 (.ptr (locNew.locate q))
        let r2 := Function.update r1 5 (.scalar 1)
        let newRow := Function.update r2 6 .nil
        have hnewEq : newRow = locEntryRow (d.base q) (rest.head?.map Prod.fst) preOpt (locNew.locate q) forkNode true none (above (d.base q)) := by
          funext k; fin_cases k <;> simp [newRow, r2, r1, oldRow, locEntryRow, mkRow, optPtr]
        have p3 := rWrite_runs st2 (rA0 M) 3 (rA3 M) (by simp [st2, st1, Store.put, h0, optPtr]) hlkE
        have hp3h : st2.heap.insert e (Function.update oldRow 3 (st2.reg (rA3 M))) = st.heap.insert e r1 := by
          simp [st2, st1, Store.put, r1]
        rw [hp3h] at p3
        let st3 : Store (Regs M) 10 := ⟨st2.reg, st.heap.insert e r1⟩
        have p4 := rWrite_runs st3 (rA0 M) 5 (rA2 M) (by simp [st3, st2, st1, Store.put, h0, optPtr]) (Finmap.lookup_insert _)
        have hp4h : st3.heap.insert e (Function.update r1 5 (st3.reg (rA2 M))) = st.heap.insert e r2 := by
          simp [st3, st2, st1, Store.put, h2, r2]
        rw [hp4h] at p4
        let st4 : Store (Regs M) 10 := ⟨st2.reg, st.heap.insert e r2⟩
        have p5 := rWrite_runs st4 (rA0 M) 6 (rNil M) (by simp [st4, st2, st1, Store.put, h0, optPtr]) (Finmap.lookup_insert _)
        have hp5h : st4.heap.insert e (Function.update r2 6 (st4.reg (rNil M))) = st.heap.insert e newRow := by
          simp [st4, st2, st1, Store.put, hN, newRow]
        rw [hp5h] at p5
        let st5 : Store (Regs M) 10 := ⟨st2.reg, st.heap.insert e newRow⟩
        have hoaIn5 : oa ∈ st5.heap := Finmap.mem_insert.mpr (.inr (hhp ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hoaInO)))))
        have p6 := rFree_runs st5 (rA1 M) (by simp [st5, st2, st1, Store.put, h1, optPtr]) hoaIn5
        let st6 : Store (Regs M) 10 := ⟨st2.reg, st5.heap.erase oa⟩
        have hlkE6 : st6.heap.lookup e = some newRow := by
          simp [st6, st5, Finmap.lookup_erase_ne heNeOa]
        have p7 := rRead_runs st6 (rA0 M) 1 (rA0 M) (by simp [st6, st2, st1, Store.put, h0, optPtr]) hlkE6
        let st7 := st6.put (rA0 M) (optPtr (rest.head?.map Prod.fst))
        have hp7 : st6.put (rA0 M) (newRow 1) = st7 := by simp [st7, hnewEq, locEntryRow, mkRow]
        rw [hp7] at p7
        have p8 := rCopy_runs st7 (rA4 M) (rA1 M)
        let st8 := st7.put (rA1 M) (optPtr orest.head?)
        have hp8 : st7.put (rA1 M) (st7.reg (rA4 M)) = st8 := by simp [st8, st7, st6, st2, Store.put]
        rw [hp8] at p8
        -- Prepare recursive call on `(rest, orest)` with `fr' := fr.insert e newRow`
        let oR' := oR.erase oa
        let fr' := fr.insert e newRow
        have hoK' : oR'.keys = orest.toFinset := by
          ext k; rw [Finmap.mem_keys, Finmap.mem_erase, ← Finmap.mem_keys, hoK]
          simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
          exact ⟨fun ⟨hne, h⟩ => h.resolve_left hne, fun hm => ⟨fun eq => hoaNotOrest (eq ▸ hm), .inr hm⟩⟩
        have hdEO' : restE.Disjoint oR' := fun k hk ho =>
          hdEO k (Finmap.mem_insert.mpr (.inr hk)) (Finmap.mem_erase.mp ho).2
        have hdEF' : restE.Disjoint fr' := fun k hk hf => by
          rcases Finmap.mem_insert.mp hf with rfl | hkf
          · exact heNotRest hk
          · exact hdEF k (Finmap.mem_insert.mpr (.inr hk)) hkf
        have hdOF' : oR'.Disjoint fr' := fun k ho hf => by
          rcases Finmap.mem_insert.mp hf with hke | hkf
          · rw [hke] at ho; exact hdEO e heInE (Finmap.mem_erase.mp ho).2
          · exact hdOF k (Finmap.mem_erase.mp ho).2 hkf
        have hh8 : st8.heap = restE ∪ oR' ∪ fr' := by
          change (st.heap.insert e newRow).erase oa = restE ∪ oR' ∪ fr'
          rw [hhp]
          apply Finmap.ext_lookup; intro k
          by_cases hkoa : k = oa
          · subst k
            have hn1 : oa ∉ restE := fun m => hoaNotE (Finmap.mem_insert.mpr (.inr m))
            have hn2 : oa ∉ oR' := Finmap.notMem_erase_self
            have hn3 : oa ∉ fr' := fun m => (Finmap.mem_insert.mp m).elim heNeOa.symm hoaNotFr
            rw [Finmap.lookup_erase, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hn1 hn2),
              Finmap.lookup_eq_none.mpr hn3]
          · rw [Finmap.lookup_erase_ne hkoa]
            by_cases hke : k = e
            · subst k
              have hn1 : e ∉ restE ∪ oR' := fun m => (Finmap.mem_union.mp m).elim heNotRest (fun ho => hdEO e heInE (Finmap.mem_erase.mp ho).2)
              rw [Finmap.lookup_insert, Finmap.lookup_union_right hn1, Finmap.lookup_insert]
            · rw [Finmap.lookup_insert_of_ne _ hke]
              by_cases hkr : k ∈ restE
              · have hm1 : k ∈ restE.insert e oldRow := Finmap.mem_insert.mpr (.inr hkr)
                rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hm1)), Finmap.lookup_union_left hm1,
                  Finmap.lookup_insert_of_ne _ hke,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkr)), Finmap.lookup_union_left hkr]
              · have hn1 : k ∉ restE.insert e oldRow := fun m => (Finmap.mem_insert.mp m).elim hke hkr
                by_cases hko : k ∈ oR
                · have hko' : k ∈ oR' := Finmap.mem_erase.mpr ⟨hkoa, hko⟩
                  rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hko)), Finmap.lookup_union_right hn1,
                    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hko')), Finmap.lookup_union_right hkr,
                    Finmap.lookup_erase_ne hkoa]
                · have hko' : k ∉ oR' := fun m => hko (Finmap.mem_erase.mp m).2
                  rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hn1 hko),
                    Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkr hko'),
                    Finmap.lookup_insert_of_ne _ hke]
        have hrepRest : ReportPacket10 d (restE ∪ oR' ∪ fr') locNew (optPtr orest.head?) (rest.map Prod.snd) orest := by
          have liftR : ∀ {ps : List Point} {as_ : List ℕ} {w : Word},
              ReportPacket10 d (restE.insert e oldRow ∪ oR ∪ fr) locNew w ps as_ →
              (∀ a ∈ as_, a ∈ oR') →
              ReportPacket10 d (restE ∪ oR' ∪ fr') locNew w ps as_ := by
            intro ps
            induction ps with
            | nil => intro as_ w hp _; cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
            | cons qx qs ihp =>
              intro as_ w hp hsub
              cases as_ with
              | nil => exact hp.elim
              | cons ax ast =>
                obtain ⟨rfl, rowx, lkx, r0x, r3x, tailx⟩ := hp
                have haxO' : ax ∈ oR' := hsub ax (List.Mem.head _)
                have haxO : ax ∈ oR := (Finmap.mem_erase.mp haxO').2
                have haxNe : ax ≠ oa := (Finmap.mem_erase.mp haxO').1
                have haxNotE : ax ∉ restE.insert e oldRow := fun m => hdEO ax m haxO
                have haxNotR : ax ∉ restE := fun m => haxNotE (Finmap.mem_insert.mpr (.inr m))
                have lkx' : (restE ∪ oR' ∪ fr').lookup ax = some rowx := by
                  rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haxO')), Finmap.lookup_union_right haxNotR,
                    Finmap.lookup_erase_ne haxNe]
                  rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haxO)), Finmap.lookup_union_right haxNotE] at lkx
                  exact lkx
                exact ⟨rfl, rowx, lkx', r0x, r3x, ihp tailx (fun b hb => hsub b (List.Mem.tail _ hb))⟩
          rw [ho1] at htailRep
          apply liftR htailRep
          intro ax hax
          have hne : ax ≠ oa := fun eq => hoaNotOrest (eq ▸ hax)
          exact Finmap.mem_erase.mpr ⟨hne, Finmap.mem_keys.mp (hoK ▸ List.mem_toFinset.mpr (List.Mem.tail _ hax))⟩
        obtain ⟨t, restE', hRest, htHeap, hrestKeys, hrestDll, hpresRest⟩ :=
          ih orest (some e) (rest.head?.map Prod.fst) restE oR' fr' st8
            hrestE hrepRest hoK' hndOrest hdEO' hdEF' hdOF' hh8
            (by simp [st8, st7, Store.put]) (by simp [st8, Store.put])
            (by simp [st8, st7, st6, st2, st1, Store.put, h2])
            (by simp [st8, st7, st6, st2, st1, Store.put, hN])
        -- Combine body + recursive call
        have hsz : st1.size = st.size ∧ st2.size = st.size ∧ st3.size = st.size ∧ st4.size = st.size ∧
            st5.size = st.size ∧ st6.size ≤ st.size ∧ st7.size ≤ st.size ∧ st8.size ≤ st.size := by
          have hmE : e ∈ st.heap.keys := Finmap.mem_of_lookup_eq_some hlkE
          have s3 : st3.size = st.size := keys_insert_card_of_mem _ hmE
          have s4 : st4.size = st.size := keys_insert_card_of_mem _ hmE
          have s5 : st5.size = st.size := keys_insert_card_of_mem _ hmE
          have s6 : st6.size ≤ st.size := (keys_erase_card_le st5.heap oa).trans_eq s5
          exact ⟨rfl, rfl, s3, s4, s5, s6, s6, s6⟩
        have hbody : body.Runs st st8 15 st.size := by
          have c := seqList_cons (rNil M) p1 (seqList_cons (rNil M) p2 (seqList_cons (rNil M) p3
            (seqList_cons (rNil M) p4 (seqList_cons (rNil M) p5 (seqList_cons (rNil M) p6
              (seqList_pair (rNil M) p7 p8))))))
          exact c.mono (by omega) (by omega)
        have hneLoop : st.reg (rA0 M) ≠ st.reg (rNil M) := by rw [h0, hN]; simp [optPtr]
        have hfull := whileNeq_step (g := rNil M) hneLoop hbody hRest
        have heNotRest' : e ∉ restE' := fun m => heNotRest (Finmap.mem_keys.mp (hrestKeys ▸ Finmap.mem_keys.mpr m))
        have hHeapOut : t.heap = restE'.insert e newRow ∪ fr := by
          rw [htHeap]
          have hdis_fr : restE'.Disjoint fr' := by
            rw [rows_disjoint_iff_keys, hrestKeys, ← rows_disjoint_iff_keys]; exact hdEF'
          have hdis_f : restE'.Disjoint fr := fun k hk hf => hdis_fr k hk (Finmap.mem_insert.mpr (.inr hf))
          rw [rows_union_comm hdis_fr, ← rows_insert_union heNotRest',
            rows_union_comm (rows_disjoint_comm hdis_f), rows_insert_union heNotFr]
        refine ⟨t, restE'.insert e newRow, hfull.mono (by simp; omega) (by omega), hHeapOut,
          by rw [keys_insert_eq, keys_insert_eq, hrestKeys],
          ⟨rfl, restE', heNotRest', by rw [hnewEq], hrestDll⟩, ?_⟩
        exact ((((((preservesEngine_put st (i := 13) (by decide) _).trans
          (preservesEngine_put st1 (i := 14) (by decide) _)).trans
          (preservesEngine_updHeap st2 _)).trans
          (preservesEngine_updHeap st3 _)).trans
          (preservesEngine_updHeap st4 _)).trans
          (((preservesEngine_updHeap st5 _).trans
            (preservesEngine_put st6 (i := 10) (by decide) _)).trans
            (preservesEngine_put st7 (i := 11) (by decide) _))).trans hpresRest
  have p0 := rConst_runs s 1 (rA2 M)
  let s1 := s.put (rA2 M) (.scalar 1)
  obtain ⟨t, eRows', hL, hh, hk, hd', hpres⟩ :=
    hloop entries outAddrs prevOpt headOpt eRows outRows frame s1 hd hrep houtKeys houtNd
      hdisEO hdisEF hdisOF hheap (by simp [s1, Store.put, hA0]) (by simp [s1, Store.put, hA1])
      (by simp [s1, Store.put]) (by simp [s1, Store.put, hNil])
  have hcomb := seqList_pair (rNil M) p0 hL
  refine ⟨t, eRows', hcomb.mono (by omega) (by have : s1.size = s.size := rfl; omega), hh, hk, hd',
    (preservesEngine_put s (i := 12) (by decide) _).trans hpres⟩

/-! ### Routine 3: `clearRootVisCode` -/

/-- Walks a spine along field `1` (starting at `rA0`, each cell's field `0` holds an `intBase`
pointer in `baseRows`) and clears `b[4] := nil`, `b[5] := nil`. Zero allocations! -/
def clearRootVisCode (M : PhysMerger) : Routine (Regs M) 10 :=
  repeatWhileNeq (rA0 M) (rNil M) (rNil M) (seqList (rNil M) [
    rRead (rA0 M) 0 (rA1 M),
    rWrite (rA1 M) 4 (rNil M),
    rWrite (rA1 M) 5 (rNil M),
    rRead (rA0 M) 1 (rA0 M)
  ])

theorem clearRootVis_runs (M : PhysMerger) {cells : List (ℕ × ℕ)} {baseRows frame : Rows 10}
    (hnd : (cells.map Prod.fst).Nodup)
    (hsp : ∀ i (hi : i < cells.length), ∃ row, frame.lookup cells[i].1 = some row ∧
      row 0 = .ptr cells[i].2 ∧ row 1 = optPtr (cells[i + 1]?.map Prod.fst))
    (hinB : ∀ cb ∈ cells, cb.2 ∈ baseRows)
    (hdis : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = baseRows ∪ frame)
    (hA0 : s.reg (rA0 M) = optPtr (cells.head?.map Prod.fst))
    (hNil : s.reg (rNil M) = .nil) :
    ∃ t baseRows',
      (clearRootVisCode M).Runs s t (12 * cells.length + 1) s.size ∧
      t.heap = baseRows' ∪ frame ∧
      baseRows'.keys = baseRows.keys ∧
      (∀ b, b ∉ cells.map Prod.snd → baseRows'.lookup b = baseRows.lookup b) ∧
      (∀ b row, baseRows.lookup b = some row → b ∈ cells.map Prod.snd →
        baseRows'.lookup b = some (Function.update (Function.update row 4 .nil) 5 .nil)) ∧
      PreservesEngine s t := by
  let body : Routine (Regs M) 10 := seqList (rNil M) [
    rRead (rA0 M) 0 (rA1 M), rWrite (rA1 M) 4 (rNil M),
    rWrite (rA1 M) 5 (rNil M), rRead (rA0 M) 1 (rA0 M)]
  induction cells generalizing baseRows s with
  | nil =>
    exact ⟨s, baseRows, whileNeq_done (by rw [hA0, hNil]; rfl), hheap, rfl,
      fun _ _ => rfl, fun _ _ _ hm => by simp at hm, PreservesEngine.refl s⟩
  | cons cb rest ih =>
    obtain ⟨c, b⟩ := cb
    obtain ⟨_, hndRest⟩ := List.nodup_cons.mp hnd
    obtain ⟨cRow, hlkC, hc0, hc1⟩ := hsp 0 (Nat.zero_lt_succ _)
    simp only [List.getElem_cons_zero] at hlkC hc0 hc1
    have hbInB : b ∈ baseRows := hinB (c, b) (List.Mem.head _)
    have hbNotF : b ∉ frame := fun m => hdis b hbInB m
    have hcNotB : c ∉ baseRows := fun m => hdis c m (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkC))
    obtain ⟨bRow, hlkB⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hbInB)
    have hlkCS : s.heap.lookup c = some cRow := by rw [hheap, Finmap.lookup_union_right hcNotB, hlkC]
    have hlkBS : s.heap.lookup b = some bRow := by rw [hheap, Finmap.lookup_union_left hbInB, hlkB]
    have hnextEq : ((c, b) :: rest)[1]?.map Prod.fst = rest.head?.map Prod.fst := by cases rest <;> rfl
    have hc1' : cRow 1 = optPtr (rest.head?.map Prod.fst) := hnextEq ▸ hc1
    have p1 := rRead_runs s (rA0 M) 0 (rA1 M) (by simpa [optPtr] using hA0) hlkCS
    let s1 := s.put (rA1 M) (.ptr b)
    have hs1 : s.put (rA1 M) (cRow 0) = s1 := by simp [s1, hc0]
    rw [hs1] at p1
    have p2 := rWrite_runs s1 (rA1 M) 4 (rNil M) (by simp [s1, Store.put]) hlkBS
    let bRow1 := Function.update bRow 4 .nil
    let bRow2 := Function.update bRow1 5 .nil
    have hs2h : s1.heap.insert b (Function.update bRow 4 (s1.reg (rNil M))) = baseRows.insert b bRow1 ∪ frame := by
      have hh1 : s1.heap = baseRows ∪ frame := hheap
      rw [hh1, rows_insert_union hbNotF]; simp [s1, Store.put, hNil, bRow1]
    rw [hs2h] at p2
    let s2 : Store (Regs M) 10 := ⟨s1.reg, baseRows.insert b bRow1 ∪ frame⟩
    have hlkB2 : s2.heap.lookup b = some bRow1 := by
      rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    have p3 := rWrite_runs s2 (rA1 M) 5 (rNil M) (by simp [s2, s1, Store.put]) hlkB2
    have hs3h : s2.heap.insert b (Function.update bRow1 5 (s2.reg (rNil M))) = baseRows.insert b bRow2 ∪ frame := by
      change (baseRows.insert b bRow1 ∪ frame).insert b _ = _
      rw [rows_insert_union hbNotF, rows_insert_insert]; simp [s2, s1, Store.put, hNil, bRow2]
    rw [hs3h] at p3
    let baseRows1 := baseRows.insert b bRow2
    let s3 : Store (Regs M) 10 := ⟨s1.reg, baseRows1 ∪ frame⟩
    have hkeys1 : baseRows1.keys = baseRows.keys := by
      rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
    have hdis1 : baseRows1.Disjoint frame := by
      rw [rows_disjoint_iff_keys, hkeys1, ← rows_disjoint_iff_keys]; exact hdis
    have hcNotB1 : c ∉ baseRows1 := fun m => hcNotB (Finmap.mem_keys.mp (hkeys1 ▸ Finmap.mem_keys.mpr m))
    have hlkC3 : s3.heap.lookup c = some cRow := by rw [Finmap.lookup_union_right hcNotB1, hlkC]
    have p4 := rRead_runs s3 (rA0 M) 1 (rA0 M) (by simp [s3, s1, Store.put, hA0, optPtr]) hlkC3
    let s4 := s3.put (rA0 M) (optPtr (rest.head?.map Prod.fst))
    have hs4 : s3.put (rA0 M) (cRow 1) = s4 := by simp [s4, hc1']
    rw [hs4] at p4
    have hsz2 : s2.size = s.size := by
      simp only [Store.size, s2, hheap]
      have hd1 : (baseRows.insert b bRow1).Disjoint frame := by
        rw [rows_disjoint_iff_keys, keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB), ← rows_disjoint_iff_keys]; exact hdis
      rw [rows_union_card hd1, rows_union_card hdis, keys_insert_card_of_mem _ (Finmap.mem_keys.mpr hbInB)]
    have hsz3 : s3.size = s.size := by
      simp only [Store.size, s3, hheap]
      rw [rows_union_card hdis1, rows_union_card hdis, hkeys1]
    have hbody : body.Runs s s4 7 s.size := by
      have c := seqList_cons (rNil M) p1 (seqList_cons (rNil M) p2 (seqList_pair (rNil M) p3 p4))
      exact c.mono (by omega) (by have hs1' : s1.size = s.size := rfl; omega)
    have hspRest : ∀ i (hi : i < rest.length), ∃ row, frame.lookup rest[i].1 = some row ∧
        row 0 = .ptr rest[i].2 ∧ row 1 = optPtr (rest[i + 1]?.map Prod.fst) := fun i hi =>
      hsp (i + 1) (Nat.succ_lt_succ hi)
    have hinBRest : ∀ x ∈ rest, x.2 ∈ baseRows1 := fun x hx =>
      Finmap.mem_keys.mp (hkeys1 ▸ Finmap.mem_keys.mpr (hinB x (List.Mem.tail _ hx)))
    obtain ⟨t, baseRows', hRest, htHeap, htKeys, htOut, htIn, hpresRest⟩ :=
      ih hndRest hspRest hinBRest hdis1 (s := s4) rfl (by simp [s4, Store.put]) (by simp [s4, s3, s1, Store.put, hNil])
    have hne : s.reg (rA0 M) ≠ s.reg (rNil M) := by rw [hA0, hNil]; simp [optPtr]
    have hfull := whileNeq_step (g := rNil M) hne hbody hRest
    refine ⟨t, baseRows', hfull.mono (by simp; omega) (by have : s4.size = s.size := hsz3; omega),
      htHeap, htKeys.trans hkeys1, ?_, ?_,
      (((preservesEngine_put s (i := 11) (by decide) _).trans (preservesEngine_updHeap s1 _)).trans
        ((preservesEngine_updHeap s2 _).trans (preservesEngine_put s3 (i := 10) (by decide) _))).trans hpresRest⟩
    · intro k hk
      have hneB : k ≠ b := fun eq => hk (eq ▸ List.Mem.head _)
      have hnotR : k ∉ rest.map Prod.snd := fun m => hk (List.Mem.tail _ m)
      rw [htOut k hnotR, Finmap.lookup_insert_of_ne _ hneB]
    · intro k row hlkK hkIn
      by_cases hkR : k ∈ rest.map Prod.snd
      · by_cases hkb : k = b
        · subst hkb
          have hrowEq : row = bRow := Option.some.inj (hlkK.symm.trans hlkB)
          subst hrowEq
          have hlk1 : baseRows1.lookup k = some bRow2 := Finmap.lookup_insert _
          rw [htIn k bRow2 hlk1 hkR]
          congr 1; funext f; fin_cases f <;> simp [bRow2, bRow1]
        · have hlk1 : baseRows1.lookup k = some row := by rw [Finmap.lookup_insert_of_ne _ hkb, hlkK]
          exact htIn k row hlk1 hkR
      · have hkb : k = b := (List.mem_cons.mp hkIn).resolve_right hkR
        subst hkb
        have hrowEq : row = bRow := Option.some.inj (hlkK.symm.trans hlkB)
        subst hrowEq
        rw [htOut k hkR, Finmap.lookup_insert]

/-! ### Common Helper for Forward DLL Construction (`ifEq_nil_snoc_runs`) -/

theorem ifEq_nil_snoc_runs {M : PhysMerger} {s : Store (Regs M) 10}
    {rPrev rNew rHead : Fin (Regs M)} {a : ℕ} {optPrev optHead : Option ℕ}
    (hprev : s.reg rPrev = optPtr optPrev)
    (hnew : s.reg rNew = .ptr a)
    (hhead : s.reg rHead = optPtr optHead)
    (hnil : s.reg (rNil M) = .nil)
    (hiff : optPrev = none ↔ optHead = none)
    (hin : ∀ pa, optPrev = some pa → pa ∈ s.heap) :
    (ifEq rPrev (rNil M) (rCopy rNew rHead) (rWrite rPrev 1 rNew)).Runs s
      ⟨Function.update s.reg rHead (optPtr (optHead.or (some a))),
        updField s.heap optPrev 1 (.ptr a)⟩ 2 s.size := by
  cases optPrev with
  | none =>
    have hhdN : optHead = none := hiff.mp rfl
    subst hhdN
    have heq : s.reg rPrev = s.reg (rNil M) := by rw [hprev, hnil]; rfl
    have h1 := rCopy_runs s rNew rHead
    rw [hnew] at h1
    exact (ifEq_true (Q := rWrite rPrev 1 rNew) heq h1).mono (by omega) (by simp)
  | some pa =>
    cases hhd : optHead with
    | none => exact absurd (hiff.mpr hhd) (Option.some_ne_none pa)
    | some hd =>
      have hne : s.reg rPrev ≠ s.reg (rNil M) := by rw [hprev, hnil]; simp [optPtr]
      obtain ⟨row, hl⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (hin pa rfl))
      have h1 := rWrite_runs s rPrev 1 rNew (by simpa [optPtr] using hprev) hl
      have hreg : Function.update s.reg rHead (optPtr ((some hd).or (some a))) = s.reg := by
        funext r; by_cases hr : r = rHead
        · subst hr; simp [hhead, hhd]
        · simp [Function.update_of_ne hr]
      have hhp : updField s.heap (some pa) 1 (.ptr a) = s.heap.insert pa (Function.update row 1 (s.reg rNew)) := by
        simp [updField, hl, hnew]
      rw [hreg, hhp]
      exact (ifEq_false (P := rCopy rNew rHead) hne h1).mono (by omega) (by simp)

/-! ### Routine 4: `rebuildExtractorLeafCode` -/

/-- Releases the old leaf DLL of extractor leaf `rA1`, walks the `LocEntry` spine starting
at `rA0` allocating a fresh `LeafCell` DLL, updates `b[6] := rA1, b[7] := nc` on each
`intBase`, and updates `rA1[1] := count, rA1[2] := newHead`. Preserves `cReg M 0..9`. -/
def rebuildExtractorLeafCode (M : PhysMerger) : Routine (Regs M) 10 :=
  seqList (rNil M) [
    rRead (rA1 M) 2 (rA2 M),
    freeSpine 1 (rA2 M) (rA3 M) (rNil M),
    rClear (rA2 M),
    rClear (rA3 M),
    rConst 0 (rA4 M),
    rConst 1 (rA5 M),
    repeatWhileNeq (rA0 M) (rNil M) (rNil M) (seqList (rNil M) [
      rRead (rA0 M) 0 (rA6 M),
      rAlloc (rA7 M),
      rWrite (rA7 M) 0 (rA6 M),
      rWrite (rA7 M) 2 (rA3 M),
      ifEq (rA3 M) (rNil M) (rCopy (rA7 M) (rA2 M)) (rWrite (rA3 M) 1 (rA7 M)),
      rCopy (rA7 M) (rA3 M),
      rWrite (rA6 M) 6 (rA1 M),
      rWrite (rA6 M) 7 (rA7 M),
      rArith .add (rA4 M) (rA5 M) (rA4 M),
      rRead (rA0 M) 1 (rA0 M)
    ]),
    rWrite (rA1 M) 1 (rA4 M),
    rWrite (rA1 M) 2 (rA2 M)
  ]

theorem rebuildExtractorLeaf_runs (M : PhysMerger)
    {xNode : ℕ} {oldXRow : Fin 10 → Word} {oldHead : Option ℕ} {oldAs : List ℕ}
    {entries : List (ℕ × Elem)} {oldCells baseRows frame : Rows 10}
    (hx0 : oldXRow 0 = .scalar 0)
    (hx2 : oldXRow 2 = optPtr oldHead)
    (hxRest : ∀ k : Fin 10, 3 ≤ k.val → oldXRow k = .nil)
    (hxNotOld : xNode ∉ oldCells)
    (holdKeys : oldCells.keys = oldAs.toFinset) (holdNd : oldAs.Nodup)
    (holdSp : Spine 1 oldCells (optPtr oldHead) oldAs)
    (hentSp : ∀ i (hi : i < entries.length), ∃ row, frame.lookup entries[i].1 = some row ∧
      row 0 = .ptr entries[i].2.1 ∧ row 1 = optPtr (entries[i + 1]?.map Prod.fst))
    (hentNdB : (entries.map (fun x => x.2.1)).Nodup)
    (hentInB : ∀ x ∈ entries, x.2.1 ∈ baseRows)
    (hdisOB : (oldCells.insert xNode oldXRow).Disjoint baseRows)
    (hdisOF : (oldCells.insert xNode oldXRow).Disjoint frame)
    (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = oldCells.insert xNode oldXRow ∪ baseRows ∪ frame)
    (hA0 : s.reg (rA0 M) = optPtr (entries.head?.map Prod.fst))
    (hA1 : s.reg (rA1 M) = .ptr xNode)
    (hNil : s.reg (rNil M) = .nil) :
    ∃ (t : Store (Regs M) 10) (newCells baseRows' : Rows 10) (newList : List (ℕ × Elem)) (newHead : Option ℕ),
      (rebuildExtractorLeafCode M).Runs s t
        (7 * oldAs.length + 25 * entries.length + 20)
        (max s.size (s.size - oldAs.length + entries.length)) ∧
      t.heap = newCells.insert xNode (leafNodeRow entries.length newHead) ∪ baseRows' ∪ frame ∧
      xNode ∉ newCells ∧
      (newCells.insert xNode (leafNodeRow entries.length newHead)).Disjoint baseRows' ∧
      (newCells.insert xNode (leafNodeRow entries.length newHead)).Disjoint frame ∧
      baseRows'.Disjoint frame ∧
      newList.map Prod.snd = entries.map Prod.snd ∧
      DLL (fun e n p => leafCellRow e.1 n p) newCells none newHead newList ∧
      baseRows'.keys = baseRows.keys ∧
      (∀ b, b ∉ entries.map (fun x => x.2.1) → baseRows'.lookup b = baseRows.lookup b) ∧
      (∀ nc e, (nc, e) ∈ newList → ∀ row, baseRows.lookup e.1 = some row →
        baseRows'.lookup e.1 = some (Function.update (Function.update row 6 (.ptr xNode)) 7 (.ptr nc))) ∧
      PreservesEngine s t := by
  have hxNotB : xNode ∉ baseRows := fun m => hdisOB xNode (Finmap.mem_insert.mpr (.inl rfl)) m
  have hxNotF : xNode ∉ frame := fun m => hdisOF xNode (Finmap.mem_insert.mpr (.inl rfl)) m
  let xSingle : Rows 10 := (∅ : Rows 10).insert xNode oldXRow
  have hdisOldX : oldCells.Disjoint (xSingle ∪ baseRows ∪ frame) := by
    intro k hk hrest
    rcases Finmap.mem_union.mp hrest with h1 | hf
    · rcases Finmap.mem_union.mp h1 with hx | hb
      · rcases Finmap.mem_insert.mp hx with rfl | he
        · exact hxNotOld hk
        · exact Finmap.notMem_empty he
      · exact hdisOB k (Finmap.mem_insert.mpr (.inr hk)) hb
    · exact hdisOF k (Finmap.mem_insert.mpr (.inr hk)) hf
  have hheapSplit : s.heap = oldCells ∪ (xSingle ∪ baseRows ∪ frame) := by
    rw [hheap]; apply Finmap.ext_lookup; intro k
    by_cases hko : k ∈ oldCells
    · have hne : k ≠ xNode := fun e => hxNotOld (e ▸ hko)
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hko)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hko)), Finmap.lookup_insert_of_ne _ hne,
        Finmap.lookup_union_left hko]
    · rw [Finmap.lookup_union_right hko]
      by_cases hkx : k = xNode
      · subst k
        have hx1 : xNode ∈ xSingle := Finmap.mem_insert.mpr (.inl rfl)
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hx1)), Finmap.lookup_union_left hx1, Finmap.lookup_insert]
      · have hnot1 : k ∉ oldCells.insert xNode oldXRow := fun m => (Finmap.mem_insert.mp m).elim hkx hko
        have hnotX : k ∉ xSingle := fun m => (Finmap.mem_insert.mp m).elim hkx Finmap.notMem_empty
        by_cases hkb : k ∈ baseRows
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hnot1,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hnotX]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnot1 hkb),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnotX hkb)]
  have hlkX : s.heap.lookup xNode = some oldXRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  -- Step 1: read oldHead, free oldCells
  have p1 := rRead_runs s (rA1 M) 2 (rA2 M) hA1 hlkX
  let s1 := s.put (rA2 M) (optPtr oldHead)
  have hs1 : s.put (rA2 M) (oldXRow 2) = s1 := by simp [s1, hx2]
  rw [hs1] at p1
  obtain ⟨s2, p2, hs2Heap, hs2A2, hs2Nil, hs2Reg⟩ :=
    freeSpine_runs 1 (rA2 M) (rA3 M) (rNil M) (by simp) (by simp) (by simp)
      (s := s1) (cells := oldCells) (frame := xSingle ∪ baseRows ∪ frame)
      hheapSplit hdisOldX holdKeys holdNd (by simpa [s1, Store.put] using holdSp)
  have hsz2 : s2.size = s.size - oldAs.length := by
    have h1 : s.size = oldAs.length + s2.size := by
      change s.heap.keys.card = oldAs.length + s2.heap.keys.card
      rw [hheapSplit, hs2Heap, rows_union_card hdisOldX, holdKeys, List.toFinset_card_of_nodup holdNd]
    omega
  have hpres2 : PreservesEngine s s2 := by
    intro j
    by_cases hj : j.val = 8
    · have : cReg M ⟨j.val, by omega⟩ = rNil M := by congr 1; ext; exact hj
      rw [this, hs2Nil, hNil]
    · have h1 : cReg M ⟨j.val, by omega⟩ ≠ rA2 M := by simp; intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h2 : cReg M ⟨j.val, by omega⟩ ≠ rA3 M := by simp; intro h; have := congrArg Fin.val h; dsimp at this; omega
      have h3 : cReg M ⟨j.val, by omega⟩ ≠ rNil M := by simp; intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [hs2Reg _ h1 h2 h3]
      exact preservesEngine_put s (i := 12) (by decide) _ j
  -- Steps 3–6: init rA2 := nil, rA3 := nil, rA4 := 0, rA5 := 1
  have p3 := rClear_runs s2 (rA2 M); let s3 := s2.put (rA2 M) .nil
  have p4 := rClear_runs s3 (rA3 M); let s4 := s3.put (rA3 M) .nil
  have p5 := rConst_runs s4 0 (rA4 M); let s5 := s4.put (rA4 M) (.scalar 0)
  have p6 := rConst_runs s5 1 (rA5 M); let s6 := s5.put (rA5 M) (.scalar 1)
  have hs6Heap : s6.heap = ∅ ∪ baseRows ∪ (xSingle ∪ frame) := by
    change s2.heap = _; rw [hs2Heap]
    apply Finmap.ext_lookup; intro k
    by_cases hkb : k ∈ baseRows
    · have hnx : k ∉ xSingle := fun m => (Finmap.mem_insert.mp m).elim (fun e => hxNotB (e ▸ hkb)) Finmap.notMem_empty
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hnx,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right Finmap.notMem_empty]
    · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim Finmap.notMem_empty hkb)]
      by_cases hkx : k ∈ xSingle
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkx)), Finmap.lookup_union_left hkx,
          Finmap.lookup_union_left hkx]
      · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkx hkb),
          Finmap.lookup_union_right hkx]
  -- Loop induction
  let loopBody : Routine (Regs M) 10 := seqList (rNil M) [
    rRead (rA0 M) 0 (rA6 M), rAlloc (rA7 M), rWrite (rA7 M) 0 (rA6 M), rWrite (rA7 M) 2 (rA3 M),
    ifEq (rA3 M) (rNil M) (rCopy (rA7 M) (rA2 M)) (rWrite (rA3 M) 1 (rA7 M)),
    rCopy (rA7 M) (rA3 M), rWrite (rA6 M) 6 (rA1 M), rWrite (rA6 M) 7 (rA7 M),
    rArith .add (rA4 M) (rA5 M) (rA4 M), rRead (rA0 M) 1 (rA0 M)]
  let loop := repeatWhileNeq (rA0 M) (rNil M) (rNil M) loopBody
  let bigFr : Rows 10 := xSingle ∪ frame
  have hdisBF' : baseRows.Disjoint bigFr :=
    rows_disjoint_comm (rows_disjoint_union_left.mpr ⟨fun k hk hb =>
      (Finmap.mem_insert.mp hk).elim (fun e => hxNotB (e ▸ hb)) Finmap.notMem_empty, rows_disjoint_comm hdisBF⟩)
  have hloop : ∀ (rem : List (ℕ × Elem)) (seg : List (ℕ × Elem)) (segHead : Option ℕ)
      (segH bR : Rows 10) (st : Store (Regs M) 10),
      (∀ i (hi : i < rem.length), ∃ row, frame.lookup rem[i].1 = some row ∧
        row 0 = .ptr rem[i].2.1 ∧ row 1 = optPtr (rem[i + 1]?.map Prod.fst)) →
      (rem.map (fun x => x.2.1)).Nodup →
      (∀ x ∈ rem, x.2.1 ∈ bR) →
      DLL (fun e n p => leafCellRow e.1 n p) segH none segHead seg →
      segH.Disjoint bR → segH.Disjoint bigFr → bR.Disjoint bigFr →
      st.heap = segH ∪ bR ∪ bigFr →
      st.reg (rA0 M) = optPtr (rem.head?.map Prod.fst) →
      st.reg (rA1 M) = .ptr xNode →
      st.reg (rA2 M) = optPtr segHead →
      st.reg (rA3 M) = optPtr (seg.getLast?.map Prod.fst) →
      st.reg (rA4 M) = .scalar (seg.length : ℝ) →
      st.reg (rA5 M) = .scalar 1 →
      st.reg (rNil M) = .nil →
      ∃ (t : Store (Regs M) 10) (segH' bR' : Rows 10) (addList : List (ℕ × Elem)) (headOut : Option ℕ),
        loop.Runs st t (25 * rem.length + 1) (st.size + rem.length) ∧
        t.heap = segH' ∪ bR' ∪ bigFr ∧
        segH'.Disjoint bR' ∧ segH'.Disjoint bigFr ∧ bR'.Disjoint bigFr ∧
        addList.map Prod.snd = rem.map Prod.snd ∧
        DLL (fun e n p => leafCellRow e.1 n p) segH' none headOut (seg ++ addList) ∧
        bR'.keys = bR.keys ∧
        (∀ b, b ∉ rem.map (fun x => x.2.1) → bR'.lookup b = bR.lookup b) ∧
        (∀ nc e, (nc, e) ∈ addList → ∀ row, bR.lookup e.1 = some row →
          bR'.lookup e.1 = some (Function.update (Function.update row 6 (.ptr xNode)) 7 (.ptr nc))) ∧
        t.reg (rA1 M) = .ptr xNode ∧
        t.reg (rA2 M) = optPtr headOut ∧
        t.reg (rA4 M) = .scalar ((seg.length + rem.length : ℕ) : ℝ) ∧
        PreservesEngine st t := by
    intro rem
    induction rem with
    | nil =>
      intro seg segHead segH bR st _ _ _ hd dSB dSF dBF hh h0 h1 h2 _ h4 _ hN
      refine ⟨st, segH, bR, [], segHead, whileNeq_done (by rw [h0, hN]; rfl),
        hh, dSB, dSF, dBF, rfl, by simpa using hd, rfl, fun _ _ => rfl,
        (fun _ _ h => by cases h), h1, h2, by simpa using h4, PreservesEngine.refl st⟩
    | cons ce rest ih =>
      obtain ⟨c, e⟩ := ce
      intro seg segHead segH bR st hsp hndB hinB hd dSB dSF dBF hh h0 h1 h2 h3 h4 h5 hN
      obtain ⟨heNotRest, hndRest⟩ := List.nodup_cons.mp hndB
      obtain ⟨cRow, hlkCF, hc0, hc1⟩ := hsp 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at hlkCF hc0 hc1
      have hnextEq : ((c, e) :: rest)[1]?.map Prod.fst = rest.head?.map Prod.fst := by cases rest <;> rfl
      have hc1' : cRow 1 = optPtr (rest.head?.map Prod.fst) := hnextEq ▸ hc1
      have hcInF : c ∈ frame := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkCF)
      have hcNotX : c ∉ xSingle := fun m => (Finmap.mem_insert.mp m).elim (fun eq => hxNotF (eq ▸ hcInF)) Finmap.notMem_empty
      have hcInBig : c ∈ bigFr := Finmap.mem_union.mpr (.inr hcInF)
      have hcNotSB : c ∉ segH ∪ bR := fun m => (Finmap.mem_union.mp m).elim (fun m1 => dSF c m1 hcInBig) (fun m2 => dBF c m2 hcInBig)
      have hlkC : st.heap.lookup c = some cRow := by
        rw [hh, Finmap.lookup_union_right hcNotSB, Finmap.lookup_union_right hcNotX, hlkCF]
      have hbInB : e.1 ∈ bR := hinB (c, e) (List.Mem.head _)
      have hbNotS : e.1 ∉ segH := fun m => dSB e.1 m hbInB
      have hbNotBig : e.1 ∉ bigFr := fun m => dBF e.1 hbInB m
      obtain ⟨bRow, hlkB⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hbInB)
      -- Step 1: read b := cur[0]
      have b1 := rRead_runs st (rA0 M) 0 (rA6 M) (by simpa [optPtr] using h0) hlkC
      let st1 := st.put (rA6 M) (.ptr e.1)
      have hb1 : st.put (rA6 M) (cRow 0) = st1 := by simp [st1, hc0]
      rw [hb1] at b1
      -- Step 2: alloc nc
      let nc := st1.heap.keys.sup Nat.succ
      have hncFresh : nc ∉ st.heap.keys := fresh_notMem st.heap
      have hncNotS : nc ∉ segH := fun m => hncFresh (by rw [hh]; simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
      have hncNotB : nc ∉ bR := fun m => hncFresh (by rw [hh]; simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
      have hncNotBig : nc ∉ bigFr := fun m => hncFresh (by rw [hh]; simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
      have b2 := rAlloc_runs st1 (rA7 M)
      let st2 : Store (Regs M) 10 := ⟨Function.update st1.reg (rA7 M) (.ptr nc), st1.heap.insert nc (fun _ => .nil)⟩
      -- Step 3 & 4: write nc[0] := b, nc[2] := prevCell
      have b3 := rWrite_runs st2 (rA7 M) 0 (rA6 M) (by simp [st2]) (Finmap.lookup_insert _)
      let row1 := Function.update (fun _ : Fin 10 => Word.nil) 0 (.ptr e.1)
      have hb3h : st2.heap.insert nc (Function.update (fun _ => .nil) 0 (st2.reg (rA6 M))) = st.heap.insert nc row1 := by
        simp [st2, st1, Store.put, row1]
      rw [hb3h] at b3
      let st3 : Store (Regs M) 10 := ⟨st2.reg, st.heap.insert nc row1⟩
      have b4 := rWrite_runs st3 (rA7 M) 2 (rA3 M) (by simp [st3, st2]) (Finmap.lookup_insert _)
      let newRow := leafCellRow e.1 none (seg.getLast?.map Prod.fst)
      have hnewRowEq : Function.update row1 2 (st3.reg (rA3 M)) = newRow := by
        have hr3 : st3.reg (rA3 M) = optPtr (seg.getLast?.map Prod.fst) := by simp [st3, st2, st1, Store.put, h3]
        rw [hr3]; funext k; fin_cases k <;> simp [row1, newRow, leafCellRow, mkRow, optPtr]
      have hb4h : st3.heap.insert nc (Function.update row1 2 (st3.reg (rA3 M))) = st.heap.insert nc newRow := by
        simp [st3, hnewRowEq]
      rw [hb4h] at b4
      let st4 : Store (Regs M) 10 := ⟨st2.reg, st.heap.insert nc newRow⟩
      -- Step 5: link prevCell or head via `ifEq_nil_snoc_runs`
      have hiffPrev : seg.getLast?.map Prod.fst = none ↔ segHead = none := by
        rw [hd.head_eq]; cases seg <;> simp
      have hprevInS : ∀ pa, seg.getLast?.map Prod.fst = some pa → pa ∈ segH := by
        intro pa hpa
        cases hsg : seg with
        | nil => simp [hsg] at hpa
        | cons _ _ =>
          have hne : seg ≠ [] := by simp [hsg]
          rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.map_some, Option.some.injEq] at hpa
          exact Finmap.mem_keys.mp (hd.keys_eq.1 ▸ List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨seg.getLast hne, List.getLast_mem hne, hpa⟩))
      have b5 := ifEq_nil_snoc_runs (s := st4) (rPrev := rA3 M) (rNew := rA7 M) (rHead := rA2 M)
        (a := nc) (optPrev := seg.getLast?.map Prod.fst) (optHead := segHead)
        (by simp [st4, st2, st1, Store.put, h3]) (by simp [st4, st2])
        (by simp [st4, st2, st1, Store.put, h2]) (by simp [st4, st2, st1, Store.put, hN])
        hiffPrev (fun pa hpa => Finmap.mem_insert.mpr (.inr (hh ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (hprevInS pa hpa)))))))
      let segH1 := (updField segH (seg.getLast?.map Prod.fst) 1 (.ptr nc)).insert nc newRow
      have hdisS1B : segH1.Disjoint bR := fun k hk hb =>
        (Finmap.mem_insert.mp hk).elim (fun eq => hncNotB (eq ▸ hb))
          (fun m => dSB k (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m)) hb)
      have hdisS1F : segH1.Disjoint bigFr := fun k hk hf =>
        (Finmap.mem_insert.mp hk).elim (fun eq => hncNotBig (eq ▸ hf))
          (fun m => dSF k (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m)) hf)
      have hb5h : updField st4.heap (seg.getLast?.map Prod.fst) 1 (.ptr nc) = segH1 ∪ bR ∪ bigFr := by
        change updField (st.heap.insert nc newRow) _ 1 (.ptr nc) = _
        have hst4 : st.heap.insert nc newRow = (segH.insert nc newRow) ∪ bR ∪ bigFr := by
          rw [hh, rows_insert_union hncNotBig, rows_insert_union hncNotB]
        rw [hst4]
        have hd1 : ((segH.insert nc newRow) ∪ bR).Disjoint bigFr :=
          rows_disjoint_union_left.mpr ⟨fun k hk hf => (Finmap.mem_insert.mp hk).elim (fun eq => hncNotBig (eq ▸ hf)) (fun m => dSF k m hf), dBF⟩
        have hd2 : (segH.insert nc newRow).Disjoint bR := fun k hk hb =>
          (Finmap.mem_insert.mp hk).elim (fun eq => hncNotB (eq ▸ hb)) (fun m => dSB k m hb)
        rw [updField_union_left 1 (.ptr nc) hd1 (fun pa hpa => Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (hprevInS pa hpa))))),
          updField_union_left 1 (.ptr nc) hd2 (fun pa hpa => Finmap.mem_insert.mpr (.inr (hprevInS pa hpa)))]
        congr 2
        cases hgp : seg.getLast?.map Prod.fst with
        | none => simp [segH1, hgp]
        | some pa =>
          have hpaS : pa ∈ segH := hprevInS pa hgp
          have hnePN : pa ≠ nc := fun eq => hncNotS (eq ▸ hpaS)
          obtain ⟨rp, hlp⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hpaS)
          have hlk' : (segH.insert nc newRow).lookup pa = some rp := by rw [Finmap.lookup_insert_of_ne _ hnePN, hlp]
          simp only [segH1, hgp, updField, hlk', hlp]
          apply Finmap.ext_lookup; intro k
          by_cases ek : k = nc
          · subst ek; rw [Finmap.lookup_insert_of_ne _ hnePN.symm, Finmap.lookup_insert, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ ek]
            by_cases ep : k = pa
            · subst ep; simp
            · rw [Finmap.lookup_insert_of_ne _ ep, Finmap.lookup_insert_of_ne _ ek, Finmap.lookup_insert_of_ne _ ep]
      rw [hb5h] at b5
      let st5 : Store (Regs M) 10 := ⟨Function.update st4.reg (rA2 M) (optPtr (segHead.or (some nc))), segH1 ∪ bR ∪ bigFr⟩
      -- Step 6: rCopy rA7 rA3
      have b6 := rCopy_runs st5 (rA7 M) (rA3 M)
      let st6 := st5.put (rA3 M) (.ptr nc)
      have hb6 : st5.put (rA3 M) (st5.reg (rA7 M)) = st6 := by simp [st6, st5, st4, st2, Store.put]
      rw [hb6] at b6
      -- Steps 7 & 8: write b[6] := xNode, b[7] := nc
      have hbNotS1 : e.1 ∉ segH1 := fun m => hdisS1B e.1 m hbInB
      have hlkB6 : st6.heap.lookup e.1 = some bRow := by
        change (segH1 ∪ bR ∪ bigFr).lookup e.1 = some bRow
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)), Finmap.lookup_union_right hbNotS1, hlkB]
      have b7 := rWrite_runs st6 (rA6 M) 6 (rA1 M) (by simp [st6, st5, st4, st2, st1, Store.put]) hlkB6
      let bRow1 := Function.update bRow 6 (.ptr xNode)
      let bRow2 := Function.update bRow1 7 (.ptr nc)
      have hb7h : st6.heap.insert e.1 (Function.update bRow 6 (st6.reg (rA1 M))) = segH1 ∪ bR.insert e.1 bRow1 ∪ bigFr := by
        have hr1 : st6.reg (rA1 M) = .ptr xNode := by simp [st6, st5, st4, st2, st1, Store.put, h1]
        change (segH1 ∪ bR ∪ bigFr).insert e.1 _ = _
        rw [hr1, rows_insert_union hbNotBig]
        congr 1; exact rows_insert_union_right hbNotS1
      rw [hb7h] at b7
      let st7 : Store (Regs M) 10 := ⟨st6.reg, segH1 ∪ bR.insert e.1 bRow1 ∪ bigFr⟩
      have hlkB7 : st7.heap.lookup e.1 = some bRow1 := by
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
          Finmap.lookup_union_right hbNotS1, Finmap.lookup_insert]
      have b8 := rWrite_runs st7 (rA6 M) 7 (rA7 M) (by simp [st7, st6, st5, st4, st2, st1, Store.put]) hlkB7
      let bR1 := bR.insert e.1 bRow2
      have hb8h : st7.heap.insert e.1 (Function.update bRow1 7 (st7.reg (rA7 M))) = segH1 ∪ bR1 ∪ bigFr := by
        have hr7 : st7.reg (rA7 M) = .ptr nc := by simp [st7, st6, st5, st4, st2, Store.put]
        change (segH1 ∪ bR.insert e.1 bRow1 ∪ bigFr).insert e.1 _ = _
        rw [hr7, rows_insert_union hbNotBig, rows_insert_union_right hbNotS1, rows_insert_insert]
      rw [hb8h] at b8
      let st8 : Store (Regs M) 10 := ⟨st6.reg, segH1 ∪ bR1 ∪ bigFr⟩
      -- Steps 9 & 10: cnt += 1, cur := cur[1]
      have b9 := rArith_runs st8 .add (rA4 M) (rA5 M) (rA4 M) (vx := (seg.length : ℝ)) (vy := 1)
        (by simp [st8, st6, st5, st4, st2, st1, Store.put, h4])
        (by simp [st8, st6, st5, st4, st2, st1, Store.put, h5])
      let st9 := st8.put (rA4 M) (.scalar ((seg.length + 1 : ℕ) : ℝ))
      have hb9 : st8.put (rA4 M) (.scalar (Arithmetic.add.eval (seg.length : ℝ) 1)) = st9 := by
        simp [st9, Arithmetic.eval]
      rw [hb9] at b9
      have hkeysB1 : bR1.keys = bR.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
      have hdBF1 : bR1.Disjoint bigFr := by rw [rows_disjoint_iff_keys, hkeysB1, ← rows_disjoint_iff_keys]; exact dBF
      have hdSB1 : segH1.Disjoint bR1 := by rw [rows_disjoint_iff_keys, hkeysB1, ← rows_disjoint_iff_keys]; exact hdisS1B
      have hlkC9 : st9.heap.lookup c = some cRow := by
        change (segH1 ∪ bR1 ∪ bigFr).lookup c = some cRow
        have hcNotSB1 : c ∉ segH1 ∪ bR1 := fun m => (Finmap.mem_union.mp m).elim (fun m1 => hdisS1F c m1 hcInBig) (fun m2 => hdBF1 c m2 hcInBig)
        rw [Finmap.lookup_union_right hcNotSB1, Finmap.lookup_union_right hcNotX, hlkCF]
      have b10 := rRead_runs st9 (rA0 M) 1 (rA0 M) (by simp [st9, st8, st6, st5, st4, st2, st1, Store.put, h0, optPtr]) hlkC9
      let st10 := st9.put (rA0 M) (optPtr (rest.head?.map Prod.fst))
      have hb10 : st9.put (rA0 M) (cRow 1) = st10 := by simp [st10, hc1']
      rw [hb10] at b10
      -- Sizes!
      have hsz2 : st2.size = st.size + 1 := by
        simp only [Store.size, st2, st1, Store.put]; rw [keys_insert_card_of_notMem _ hncFresh]
      have hsz3 : st3.size = st.size + 1 := by
        simp only [Store.size, st3]; rw [keys_insert_card_of_notMem _ hncFresh]
      have hsz4 : st4.size = st.size + 1 := by
        simp only [Store.size, st4]; rw [keys_insert_card_of_notMem _ hncFresh]
      have hsz5 : st5.size = st.size + 1 := by
        simp only [Store.size, st5, ← hb5h, updField_keys]; exact hsz4
      have hsz7 : st7.size = st.size + 1 := by
        simp only [Store.size, st7]
        have hd1 : (segH1 ∪ bR.insert e.1 bRow1).Disjoint bigFr :=
          rows_disjoint_union_left.mpr ⟨hdisS1F, by rw [rows_disjoint_iff_keys, keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB), ← rows_disjoint_iff_keys]; exact dBF⟩
        have hd2 : segH1.Disjoint (bR.insert e.1 bRow1) := by
          rw [rows_disjoint_iff_keys, keys_insert_eq bR, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB), ← rows_disjoint_iff_keys]; exact hdisS1B
        have hsz5' : (segH1 ∪ bR ∪ bigFr).keys.card = st.size + 1 := hsz5
        rw [rows_union_card hd1, rows_union_card hd2, keys_insert_card_of_mem _ (Finmap.mem_keys.mpr hbInB),
          ← rows_union_card hdisS1B, ← rows_union_card (rows_disjoint_union_left.mpr ⟨hdisS1F, dBF⟩)]
        exact hsz5'
      have hsz8 : st8.size = st.size + 1 := by
        simp only [Store.size, st8]
        have hsz5' : (segH1 ∪ bR ∪ bigFr).keys.card = st.size + 1 := hsz5
        rw [rows_union_card (rows_disjoint_union_left.mpr ⟨hdisS1F, hdBF1⟩), rows_union_card hdSB1, hkeysB1,
          ← rows_union_card hdisS1B, ← rows_union_card (rows_disjoint_union_left.mpr ⟨hdisS1F, dBF⟩)]
        exact hsz5'
      -- Recursive call on `rest` with `seg ++ [(nc, e)]`
      have hdll1 : DLL (fun x n p => leafCellRow x.1 n p) segH1 none (segHead.or (some nc)) (seg ++ [(nc, e)]) := by
        have h1_ := hd.snoc (a := nc) (x := e) (fun x n n' p => by funext k; fin_cases k <;> simp [leafCellRow, mkRow]) hncNotS
        have heqRow : leafCellRow e.1 none ((seg.getLast?.map Prod.fst).or none) = newRow := by
          simp [newRow, Option.or_none]
        simpa only [heqRow] using h1_
      have hspRest : ∀ i (hi : i < rest.length), ∃ row, frame.lookup rest[i].1 = some row ∧
          row 0 = .ptr rest[i].2.1 ∧ row 1 = optPtr (rest[i + 1]?.map Prod.fst) := fun i hi =>
        hsp (i + 1) (Nat.succ_lt_succ hi)
      have hinBRest : ∀ x ∈ rest, x.2.1 ∈ bR1 := fun x hx =>
        Finmap.mem_keys.mp (hkeysB1 ▸ Finmap.mem_keys.mpr (hinB x (List.Mem.tail _ hx)))
      have hlast1 : (seg ++ [(nc, e)]).getLast?.map Prod.fst = some nc := by simp
      obtain ⟨t, segH', bR', addRest, headOut, hRest, htHeap, dSB', dSF', dBF', hAddMap, hDllOut,
          hKeysOut, hOutOut, hInOut, ht1, ht2, ht4, hpresRest⟩ :=
        ih (seg ++ [(nc, e)]) (segHead.or (some nc)) segH1 bR1 st10
          hspRest hndRest hinBRest hdll1 hdSB1 hdisS1F hdBF1 rfl
          (by simp [st10, Store.put]) (by simp [st10, st9, st8, st6, st5, st4, st2, st1, Store.put, h1])
          (by simp [st10, st9, st8, st6, st5, st4, Store.put])
          (by rw [hlast1]; simp [st10, st9, st8, st6, Store.put, optPtr])
          (by simp [st10, st9, Store.put])
          (by simp [st10, st9, st8, st6, st5, st4, st2, st1, Store.put, h5])
          (by simp [st10, st9, st8, st6, st5, st4, st2, st1, Store.put, hN])
      have hbody : loopBody.Runs st st10 20 (st.size + 1) := by
        have c := seqList_cons (rNil M) b1 (seqList_cons (rNil M) b2 (seqList_cons (rNil M) b3
          (seqList_cons (rNil M) b4 (seqList_cons (rNil M) b5 (seqList_cons (rNil M) b6
            (seqList_cons (rNil M) b7 (seqList_cons (rNil M) b8 (seqList_pair (rNil M) b9 b10))))))))
        have hszs : st1.size = st.size ∧ st6.size = st.size + 1 ∧ st9.size = st.size + 1 := ⟨rfl, hsz5, hsz8⟩
        exact c.mono (by omega) (by omega)
      have hneLoop : st.reg (rA0 M) ≠ st.reg (rNil M) := by rw [h0, hN]; simp [optPtr]
      have hfull := whileNeq_step (g := rNil M) hneLoop hbody hRest
      have hsz10 : st10.size = st.size + 1 := hsz8
      refine ⟨t, segH', bR', (nc, e) :: addRest, headOut,
        hfull.mono (by simp; omega) (by rw [hsz10]; simp; omega),
        htHeap, dSB', dSF', dBF', by simp [hAddMap], by simpa [List.append_assoc] using hDllOut,
        hKeysOut.trans hkeysB1, ?_, ?_, ht1, ht2, by simpa [Nat.add_assoc, Nat.add_comm 1] using ht4, ?_⟩
      · intro b hb
        have hne : b ≠ e.1 := fun eq => hb (eq ▸ List.Mem.head _)
        have hnr : b ∉ rest.map (fun x => x.2.1) := fun m => hb (List.Mem.tail _ m)
        rw [hOutOut b hnr, Finmap.lookup_insert_of_ne _ hne]
      · intro nc' e' hmem row hlkRow
        rcases List.mem_cons.mp hmem with hhead | htail
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
          have hrowEq : row = bRow := Option.some.inj (hlkRow.symm.trans hlkB)
          subst hrowEq
          rw [hOutOut e'.1 heNotRest, Finmap.lookup_insert]
        · have he'InR : e'.1 ∈ rest.map (fun x => x.2.1) := by
            have : e' ∈ rest.map Prod.snd := hAddMap ▸ List.mem_map_of_mem htail
            obtain ⟨x, hx, hxe⟩ := List.mem_map.mp this
            exact List.mem_map.mpr ⟨x, hx, congrArg Prod.fst hxe⟩
          have hne : e'.1 ≠ e.1 := fun eq => heNotRest (by dsimp only; rw [← eq]; exact he'InR)
          have hlk1 : bR1.lookup e'.1 = some row := by rw [Finmap.lookup_insert_of_ne _ hne, hlkRow]
          exact hInOut nc' e' htail row hlk1
      · exact ((((((((preservesEngine_put st (i := 16) (by decide) _).trans
          (preservesEngine_alloc st1 (i := 17) (by decide) nc _)).trans
          (preservesEngine_updHeap st2 _)).trans
          (preservesEngine_updHeap st3 _)).trans
          ((preservesEngine_put st4 (i := 12) (by decide) _).trans (preservesEngine_updHeap _ _))).trans
          (preservesEngine_put st5 (i := 13) (by decide) _)).trans
          ((preservesEngine_updHeap st6 _).trans (preservesEngine_updHeap st7 _))).trans
          ((preservesEngine_put st8 (i := 14) (by decide) _).trans
            (preservesEngine_put st9 (i := 10) (by decide) _))).trans hpresRest
  -- Run loop from s6
  obtain ⟨s7, newCells, baseRows', newList, newHead, pLoop, hs7Heap, hdNB, hdNF, hdBF',
      hListMap, hDllNew, hKeysB', hOutB', hInB', hs7A1, hs7A2, hs7A4, hpresLoop⟩ :=
    hloop entries [] none ∅ baseRows s6 hentSp hentNdB hentInB ⟨rfl, rfl⟩
      (fun _ h _ => (Finmap.notMem_empty h).elim) (fun _ h _ => (Finmap.notMem_empty h).elim)
      hdisBF' hs6Heap
      (by simp [s6, s5, s4, s3, Store.put]; rw [hs2Reg (rA0 M) (by simp) (by simp) (by simp)]; simp [s1, Store.put, hA0])
      (by simp [s6, s5, s4, s3, Store.put]; rw [hs2Reg (rA1 M) (by simp) (by simp) (by simp)]; simp [s1, Store.put, hA1])
      (by simp [s6, s5, s4, s3, Store.put, optPtr]) (by simp [s6, s5, s4, Store.put, optPtr])
      (by simp [s6, s5, Store.put]) (by simp [s6, Store.put])
      (by simp [s6, s5, s4, s3, Store.put, hs2Nil])
  -- Final 2 writes: xNode[1] := entries.length, xNode[2] := newHead
  have hxNotNew : xNode ∉ newCells := fun m => hdNF xNode m (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl))))
  have hxNotB' : xNode ∉ baseRows' := fun m => hdBF' xNode m (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl))))
  have hlkX7 : s7.heap.lookup xNode = some oldXRow := by
    rw [hs7Heap, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hxNotNew hxNotB'),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have p7 := rWrite_runs s7 (rA1 M) 1 (rA4 M) hs7A1 hlkX7
  let xRow1 := Function.update oldXRow 1 (.scalar (entries.length : ℝ))
  let xRow2 := Function.update xRow1 2 (optPtr newHead)
  have hxRow2Eq : xRow2 = leafNodeRow entries.length newHead := by
    funext k; fin_cases k
    · simp [xRow2, xRow1, leafNodeRow, mkRow, hx0]
    · simp [xRow2, xRow1, leafNodeRow, mkRow]
    · simp [xRow2, xRow1, leafNodeRow, mkRow]
    all_goals simp [xRow2, xRow1, leafNodeRow, mkRow, hxRest]
  have hs7A4' : s7.reg (rA4 M) = .scalar (entries.length : ℝ) := by simpa using hs7A4
  rw [hs7A4'] at p7
  let s8 : Store (Regs M) 10 := ⟨s7.reg, s7.heap.insert xNode xRow1⟩
  have p8 := rWrite_runs s8 (rA1 M) 2 (rA2 M) hs7A1 (Finmap.lookup_insert _)
  let t : Store (Regs M) 10 := ⟨s7.reg, newCells.insert xNode (leafNodeRow entries.length newHead) ∪ baseRows' ∪ frame⟩
  have htHeap : s8.heap.insert xNode (Function.update xRow1 2 (s8.reg (rA2 M))) = t.heap := by
    change (s7.heap.insert xNode xRow1).insert xNode (Function.update xRow1 2 (s7.reg (rA2 M))) = _
    rw [rows_insert_insert, hs7A2]
    change s7.heap.insert xNode xRow2 = _
    rw [hxRow2Eq, hs7Heap]
    apply Finmap.ext_lookup; intro k
    by_cases hkx : k = xNode
    · subst hkx
      rw [Finmap.lookup_insert,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hkx]
      by_cases hkn : k ∈ newCells
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkn)), Finmap.lookup_union_left hkn,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hkn)))),
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hkn)), Finmap.lookup_insert_of_ne _ hkx]
      · have hkn' : k ∉ newCells.insert xNode (leafNodeRow entries.length newHead) :=
          fun m => (Finmap.mem_insert.mp m).elim hkx hkn
        by_cases hkb : k ∈ baseRows'
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hkn,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkb)), Finmap.lookup_union_right hkn']
        · have hnotX : k ∉ xSingle := fun m => (Finmap.mem_insert.mp m).elim hkx Finmap.notMem_empty
          rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkn hkb),
            Finmap.lookup_union_right hnotX,
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkn' hkb)]
  rw [htHeap] at p8
  have hsz7 : s7.size = s.size - oldAs.length + entries.length := by
    have hcard6 : s6.size = s.size - oldAs.length := hsz2
    have hcardN : newCells.keys.card = entries.length := by
      rw [hDllNew.card_eq]
      have := congrArg List.length hListMap; simp only [List.length_map] at this; exact this
    simp only [Store.size, hs7Heap]
    have h6eq : (baseRows ∪ bigFr).keys.card = s.size - oldAs.length := by
      have : s6.heap = baseRows ∪ bigFr := by rw [hs6Heap]; simp [bigFr]
      rw [← this]; exact hcard6
    rw [rows_union_card hdisBF'] at h6eq
    rw [rows_union_card (rows_disjoint_union_left.mpr ⟨hdNF, hdBF'⟩), rows_union_card hdNB, hKeysB', hcardN]
    change _ = s.size - oldAs.length + entries.length; omega
  have hsz8 : s8.size = s7.size := keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkX7)
  have hcomb := seqList_cons (rNil M) p1 (seqList_cons (rNil M) p2 (seqList_cons (rNil M) p3
    (seqList_cons (rNil M) p4 (seqList_cons (rNil M) p5 (seqList_cons (rNil M) p6
      (seqList_cons (rNil M) pLoop (seqList_pair (rNil M) p7 p8)))))))
  have hdNB' : (newCells.insert xNode (leafNodeRow entries.length newHead)).Disjoint baseRows' := fun k hk hb =>
    (Finmap.mem_insert.mp hk).elim (fun eq => hxNotB' (eq ▸ hb)) (fun m => hdNB k m hb)
  have hdNF' : (newCells.insert xNode (leafNodeRow entries.length newHead)).Disjoint frame := fun k hk hf =>
    (Finmap.mem_insert.mp hk).elim (fun eq => hxNotF (eq ▸ hf)) (fun m => hdNF k m (Finmap.mem_union.mpr (.inr hf)))
  have hdBF'' : baseRows'.Disjoint frame := fun k hb hf => hdBF' k hb (Finmap.mem_union.mpr (.inr hf))
  have hszs : s1.size = s.size ∧ s3.size = s2.size ∧ s4.size = s2.size ∧ s5.size = s2.size ∧ s6.size = s2.size :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨t, newCells, baseRows', newList, newHead,
    hcomb.mono (by omega) (by omega), rfl, hxNotNew, hdNB', hdNF', hdBF'',
    hListMap, hDllNew, hKeysB', hOutB', hInB', ?_⟩
  exact (((((hpres2.trans (preservesEngine_put s2 (i := 12) (by decide) _)).trans
    (preservesEngine_put s3 (i := 13) (by decide) _)).trans
    (preservesEngine_put s4 (i := 14) (by decide) _)).trans
    (preservesEngine_put s5 (i := 15) (by decide) _)).trans
    hpresLoop).trans ((preservesEngine_updHeap s7 _).trans (preservesEngine_updHeap s8 _))

/-! ### Routine 5: `buildRootChainCode` -/

/-- Walks the root upper-chain spine starting at `rA0` (in `frame`, each cell has `0: intBase`,
`1: next`), allocates a fresh `RootCell` DLL (`rootCellRow (d.base q) next prev b`), sets
`b[4] := 1, b[5] := rc` on `baseRows`, and returns `rcHead` in `rA1`. Preserves `cReg M 0..9`. -/
def buildRootChainCode (M : PhysMerger) : Routine (Regs M) 10 :=
  seqList (rNil M) [
    rClear (rA1 M),
    rClear (rA2 M),
    rConst 1 (rA3 M),
    repeatWhileNeq (rA0 M) (rNil M) (rNil M) (seqList (rNil M) [
      rRead (rA0 M) 0 (rA4 M),
      rRead (rA4 M) 2 (rA5 M),
      rAlloc (rA6 M),
      rWrite (rA6 M) 0 (rA5 M),
      rWrite (rA6 M) 2 (rA2 M),
      rWrite (rA6 M) 3 (rA4 M),
      ifEq (rA2 M) (rNil M) (rCopy (rA6 M) (rA1 M)) (rWrite (rA2 M) 1 (rA6 M)),
      rCopy (rA6 M) (rA2 M),
      rWrite (rA4 M) 4 (rA3 M),
      rWrite (rA4 M) 5 (rA6 M),
      rRead (rA0 M) 1 (rA0 M)
    ])
  ]

theorem buildRootChain_runs (M : PhysMerger) {d : Directory}
    {entries : List (ℕ × Elem)} {baseRows frame : Rows 10}
    (hentSp : ∀ i (hi : i < entries.length), ∃ row, frame.lookup entries[i].1 = some row ∧
      row 0 = .ptr entries[i].2.1 ∧ row 1 = optPtr (entries[i + 1]?.map Prod.fst))
    (hentNdB : (entries.map (fun x => x.2.1)).Nodup)
    (hentBase : ∀ x ∈ entries, ∃ row, baseRows.lookup x.2.1 = some row ∧ row 2 = .ptr (d.base x.2.2))
    (hdisBF : baseRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = baseRows ∪ frame)
    (hA0 : s.reg (rA0 M) = optPtr (entries.head?.map Prod.fst))
    (hNil : s.reg (rNil M) = .nil) :
    ∃ (t : Store (Regs M) 10) (rcRows baseRows' : Rows 10) (rcList : List (ℕ × Elem)) (rcHead : Option ℕ),
      (buildRootChainCode M).Runs s t (25 * entries.length + 10) (s.size + entries.length) ∧
      t.heap = rcRows ∪ baseRows' ∪ frame ∧
      rcRows.Disjoint baseRows' ∧ rcRows.Disjoint frame ∧ baseRows'.Disjoint frame ∧
      rcList.map Prod.snd = entries.map Prod.snd ∧
      DLL (fun e n p => rootCellRow (d.base e.2) n p e.1) rcRows none rcHead rcList ∧
      baseRows'.keys = baseRows.keys ∧
      (∀ b, b ∉ entries.map (fun x => x.2.1) → baseRows'.lookup b = baseRows.lookup b) ∧
      (∀ rc e, (rc, e) ∈ rcList → ∀ row, baseRows.lookup e.1 = some row →
        baseRows'.lookup e.1 = some (Function.update (Function.update row 4 (.scalar 1)) 5 (.ptr rc))) ∧
      t.reg (rA1 M) = optPtr rcHead ∧
      PreservesEngine s t := by
  have p1 := rClear_runs s (rA1 M); let s1 := s.put (rA1 M) .nil
  have p2 := rClear_runs s1 (rA2 M); let s2 := s1.put (rA2 M) .nil
  have p3 := rConst_runs s2 1 (rA3 M); let s3 := s2.put (rA3 M) (.scalar 1)
  let loopBody : Routine (Regs M) 10 := seqList (rNil M) [
    rRead (rA0 M) 0 (rA4 M), rRead (rA4 M) 2 (rA5 M), rAlloc (rA6 M),
    rWrite (rA6 M) 0 (rA5 M), rWrite (rA6 M) 2 (rA2 M), rWrite (rA6 M) 3 (rA4 M),
    ifEq (rA2 M) (rNil M) (rCopy (rA6 M) (rA1 M)) (rWrite (rA2 M) 1 (rA6 M)),
    rCopy (rA6 M) (rA2 M), rWrite (rA4 M) 4 (rA3 M), rWrite (rA4 M) 5 (rA6 M),
    rRead (rA0 M) 1 (rA0 M)]
  let loop := repeatWhileNeq (rA0 M) (rNil M) (rNil M) loopBody
  have hloop : ∀ (rem : List (ℕ × Elem)) (seg : List (ℕ × Elem)) (segHead : Option ℕ)
      (segH bR : Rows 10) (st : Store (Regs M) 10),
      (∀ i (hi : i < rem.length), ∃ row, frame.lookup rem[i].1 = some row ∧
        row 0 = .ptr rem[i].2.1 ∧ row 1 = optPtr (rem[i + 1]?.map Prod.fst)) →
      (rem.map (fun x => x.2.1)).Nodup →
      (∀ x ∈ rem, ∃ row, bR.lookup x.2.1 = some row ∧ row 2 = .ptr (d.base x.2.2)) →
      DLL (fun e n p => rootCellRow (d.base e.2) n p e.1) segH none segHead seg →
      segH.Disjoint bR → segH.Disjoint frame → bR.Disjoint frame →
      st.heap = segH ∪ bR ∪ frame →
      st.reg (rA0 M) = optPtr (rem.head?.map Prod.fst) →
      st.reg (rA1 M) = optPtr segHead →
      st.reg (rA2 M) = optPtr (seg.getLast?.map Prod.fst) →
      st.reg (rA3 M) = .scalar 1 →
      st.reg (rNil M) = .nil →
      ∃ (t : Store (Regs M) 10) (segH' bR' : Rows 10) (addList : List (ℕ × Elem)) (headOut : Option ℕ),
        loop.Runs st t (25 * rem.length + 1) (st.size + rem.length) ∧
        t.heap = segH' ∪ bR' ∪ frame ∧
        segH'.Disjoint bR' ∧ segH'.Disjoint frame ∧ bR'.Disjoint frame ∧
        addList.map Prod.snd = rem.map Prod.snd ∧
        DLL (fun e n p => rootCellRow (d.base e.2) n p e.1) segH' none headOut (seg ++ addList) ∧
        bR'.keys = bR.keys ∧
        (∀ b, b ∉ rem.map (fun x => x.2.1) → bR'.lookup b = bR.lookup b) ∧
        (∀ rc e, (rc, e) ∈ addList → ∀ row, bR.lookup e.1 = some row →
          bR'.lookup e.1 = some (Function.update (Function.update row 4 (.scalar 1)) 5 (.ptr rc))) ∧
        t.reg (rA1 M) = optPtr headOut ∧
        PreservesEngine st t := by
    intro rem
    induction rem with
    | nil =>
      intro seg segHead segH bR st _ _ _ hd dSB dSF dBF hh h0 h1 _ _ hN
      refine ⟨st, segH, bR, [], segHead, whileNeq_done (by rw [h0, hN]; rfl),
        hh, dSB, dSF, dBF, rfl, by simpa using hd, rfl, fun _ _ => rfl,
        (fun _ _ h => by cases h), h1, PreservesEngine.refl st⟩
    | cons ce rest ih =>
      obtain ⟨c, e⟩ := ce
      intro seg segHead segH bR st hsp hndB hinB hd dSB dSF dBF hh h0 h1 h2 h3 hN
      obtain ⟨heNotRest, hndRest⟩ := List.nodup_cons.mp hndB
      obtain ⟨cRow, hlkCF, hc0, hc1⟩ := hsp 0 (Nat.zero_lt_succ _)
      simp only [List.getElem_cons_zero] at hlkCF hc0 hc1
      have hnextEq : ((c, e) :: rest)[1]?.map Prod.fst = rest.head?.map Prod.fst := by cases rest <;> rfl
      have hc1' : cRow 1 = optPtr (rest.head?.map Prod.fst) := hnextEq ▸ hc1
      have hcInF : c ∈ frame := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkCF)
      have hcNotSB : c ∉ segH ∪ bR := fun m => (Finmap.mem_union.mp m).elim (fun m1 => dSF c m1 hcInF) (fun m2 => dBF c m2 hcInF)
      have hlkC : st.heap.lookup c = some cRow := by rw [hh, Finmap.lookup_union_right hcNotSB, hlkCF]
      obtain ⟨bRow, hlkB, hb2⟩ := hinB (c, e) (List.Mem.head _)
      have hbInB : e.1 ∈ bR := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkB)
      have hbNotS : e.1 ∉ segH := fun m => dSB e.1 m hbInB
      have hbNotF : e.1 ∉ frame := fun m => dBF e.1 hbInB m
      have hlkBS : st.heap.lookup e.1 = some bRow := by
        rw [hh, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)), Finmap.lookup_union_right hbNotS, hlkB]
      -- Steps 1–6: read b, read extBase, alloc rc, fill fields 0, 2, 3
      have b1 := rRead_runs st (rA0 M) 0 (rA4 M) (by simpa [optPtr] using h0) hlkC
      let st1 := st.put (rA4 M) (.ptr e.1)
      have hb1 : st.put (rA4 M) (cRow 0) = st1 := by simp [st1, hc0]
      rw [hb1] at b1
      have b2 := rRead_runs st1 (rA4 M) 2 (rA5 M) (by simp [st1, Store.put]) hlkBS
      let st2 := st1.put (rA5 M) (.ptr (d.base e.2))
      have hb2_ : st1.put (rA5 M) (bRow 2) = st2 := by simp [st2, hb2]
      rw [hb2_] at b2
      let rc := st2.heap.keys.sup Nat.succ
      have hrcFresh : rc ∉ st.heap.keys := fresh_notMem st.heap
      have hrcNotS : rc ∉ segH := fun m => hrcFresh (by rw [hh]; simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
      have hrcNotB : rc ∉ bR := fun m => hrcFresh (by rw [hh]; simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
      have hrcNotF : rc ∉ frame := fun m => hrcFresh (by rw [hh]; simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
      have b3 := rAlloc_runs st2 (rA6 M)
      let st3 : Store (Regs M) 10 := ⟨Function.update st2.reg (rA6 M) (.ptr rc), st2.heap.insert rc (fun _ => .nil)⟩
      let r1 := Function.update (fun _ : Fin 10 => Word.nil) 0 (.ptr (d.base e.2))
      let r2 := Function.update r1 2 (optPtr (seg.getLast?.map Prod.fst))
      let newRow := rootCellRow (d.base e.2) none (seg.getLast?.map Prod.fst) e.1
      have b4 := rWrite_runs st3 (rA6 M) 0 (rA5 M) (by simp [st3]) (Finmap.lookup_insert _)
      have hb4h : st3.heap.insert rc (Function.update (fun _ => .nil) 0 (st3.reg (rA5 M))) = st.heap.insert rc r1 := by
        simp [st3, st2, st1, Store.put, r1]
      rw [hb4h] at b4
      let st4 : Store (Regs M) 10 := ⟨st3.reg, st.heap.insert rc r1⟩
      have b5 := rWrite_runs st4 (rA6 M) 2 (rA2 M) (by simp [st4, st3]) (Finmap.lookup_insert _)
      have hb5h : st4.heap.insert rc (Function.update r1 2 (st4.reg (rA2 M))) = st.heap.insert rc r2 := by
        have hr2 : st4.reg (rA2 M) = optPtr (seg.getLast?.map Prod.fst) := by simp [st4, st3, st2, st1, Store.put, h2]
        rw [hr2]; simp [st4, r2]
      rw [hb5h] at b5
      let st5 : Store (Regs M) 10 := ⟨st3.reg, st.heap.insert rc r2⟩
      have b6 := rWrite_runs st5 (rA6 M) 3 (rA4 M) (by simp [st5, st3]) (Finmap.lookup_insert _)
      have hnewRowEq : Function.update r2 3 (st5.reg (rA4 M)) = newRow := by
        have hr4 : st5.reg (rA4 M) = .ptr e.1 := by simp [st5, st3, st2, st1, Store.put]
        rw [hr4]; funext k; fin_cases k <;> simp [r2, r1, newRow, rootCellRow, mkRow, optPtr]
      have hb6h : st5.heap.insert rc (Function.update r2 3 (st5.reg (rA4 M))) = st.heap.insert rc newRow := by
        simp [st5, hnewRowEq]
      rw [hb6h] at b6
      let st6 : Store (Regs M) 10 := ⟨st3.reg, st.heap.insert rc newRow⟩
      -- Step 7: link via `ifEq_nil_snoc_runs`
      have hiffPrev : seg.getLast?.map Prod.fst = none ↔ segHead = none := by
        rw [hd.head_eq]; cases seg <;> simp
      have hprevInS : ∀ pa, seg.getLast?.map Prod.fst = some pa → pa ∈ segH := by
        intro pa hpa
        cases hsg : seg with
        | nil => simp [hsg] at hpa
        | cons _ _ =>
          have hne : seg ≠ [] := by simp [hsg]
          rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.map_some, Option.some.injEq] at hpa
          exact Finmap.mem_keys.mp (hd.keys_eq.1 ▸ List.mem_toFinset.mpr
            (List.mem_map.mpr ⟨seg.getLast hne, List.getLast_mem hne, hpa⟩))
      have b7 := ifEq_nil_snoc_runs (s := st6) (rPrev := rA2 M) (rNew := rA6 M) (rHead := rA1 M)
        (a := rc) (optPrev := seg.getLast?.map Prod.fst) (optHead := segHead)
        (by simp [st6, st3, st2, st1, Store.put, h2]) (by simp [st6, st3])
        (by simp [st6, st3, st2, st1, Store.put, h1]) (by simp [st6, st3, st2, st1, Store.put, hN])
        hiffPrev (fun pa hpa => Finmap.mem_insert.mpr (.inr (hh ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (hprevInS pa hpa)))))))
      let segH1 := (updField segH (seg.getLast?.map Prod.fst) 1 (.ptr rc)).insert rc newRow
      have hdisS1B : segH1.Disjoint bR := fun k hk hb =>
        (Finmap.mem_insert.mp hk).elim (fun eq => hrcNotB (eq ▸ hb))
          (fun m => dSB k (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m)) hb)
      have hdisS1F : segH1.Disjoint frame := fun k hk hf =>
        (Finmap.mem_insert.mp hk).elim (fun eq => hrcNotF (eq ▸ hf))
          (fun m => dSF k (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m)) hf)
      have hb7h : updField st6.heap (seg.getLast?.map Prod.fst) 1 (.ptr rc) = segH1 ∪ bR ∪ frame := by
        change updField (st.heap.insert rc newRow) _ 1 (.ptr rc) = _
        have hst6 : st.heap.insert rc newRow = (segH.insert rc newRow) ∪ bR ∪ frame := by
          rw [hh, rows_insert_union hrcNotF, rows_insert_union hrcNotB]
        rw [hst6]
        have hd1 : ((segH.insert rc newRow) ∪ bR).Disjoint frame :=
          rows_disjoint_union_left.mpr ⟨fun k hk hf => (Finmap.mem_insert.mp hk).elim (fun eq => hrcNotF (eq ▸ hf)) (fun m => dSF k m hf), dBF⟩
        have hd2 : (segH.insert rc newRow).Disjoint bR := fun k hk hb =>
          (Finmap.mem_insert.mp hk).elim (fun eq => hrcNotB (eq ▸ hb)) (fun m => dSB k m hb)
        rw [updField_union_left 1 (.ptr rc) hd1 (fun pa hpa => Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (hprevInS pa hpa))))),
          updField_union_left 1 (.ptr rc) hd2 (fun pa hpa => Finmap.mem_insert.mpr (.inr (hprevInS pa hpa)))]
        congr 2
        cases hgp : seg.getLast?.map Prod.fst with
        | none => simp [segH1, hgp]
        | some pa =>
          have hpaS : pa ∈ segH := hprevInS pa hgp
          have hnePN : pa ≠ rc := fun eq => hrcNotS (eq ▸ hpaS)
          obtain ⟨rp, hlp⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hpaS)
          have hlk' : (segH.insert rc newRow).lookup pa = some rp := by rw [Finmap.lookup_insert_of_ne _ hnePN, hlp]
          simp only [segH1, hgp, updField, hlk', hlp]
          apply Finmap.ext_lookup; intro k
          by_cases ek : k = rc
          · subst ek; rw [Finmap.lookup_insert_of_ne _ hnePN.symm, Finmap.lookup_insert, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ ek]
            by_cases ep : k = pa
            · subst ep; simp
            · rw [Finmap.lookup_insert_of_ne _ ep, Finmap.lookup_insert_of_ne _ ek, Finmap.lookup_insert_of_ne _ ep]
      rw [hb7h] at b7
      let st7 : Store (Regs M) 10 := ⟨Function.update st6.reg (rA1 M) (optPtr (segHead.or (some rc))), segH1 ∪ bR ∪ frame⟩
      -- Step 8: prev := rc
      have b8 := rCopy_runs st7 (rA6 M) (rA2 M)
      let st8 := st7.put (rA2 M) (.ptr rc)
      have hb8 : st7.put (rA2 M) (st7.reg (rA6 M)) = st8 := by simp [st8, st7, st6, st3, Store.put]
      rw [hb8] at b8
      -- Steps 9 & 10: b[4] := 1, b[5] := rc
      have hbNotS1 : e.1 ∉ segH1 := fun m => hdisS1B e.1 m hbInB
      have hlkB8 : st8.heap.lookup e.1 = some bRow := by
        change (segH1 ∪ bR ∪ frame).lookup e.1 = some bRow
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)), Finmap.lookup_union_right hbNotS1, hlkB]
      have b9 := rWrite_runs st8 (rA4 M) 4 (rA3 M) (by simp [st8, st7, st6, st3, st2, st1, Store.put]) hlkB8
      let bRow1 := Function.update bRow 4 (.scalar 1)
      let bRow2 := Function.update bRow1 5 (.ptr rc)
      have hb9h : st8.heap.insert e.1 (Function.update bRow 4 (st8.reg (rA3 M))) = segH1 ∪ bR.insert e.1 bRow1 ∪ frame := by
        have hr3 : st8.reg (rA3 M) = .scalar 1 := by simp [st8, st7, st6, st3, st2, st1, Store.put, h3]
        change (segH1 ∪ bR ∪ frame).insert e.1 _ = _
        rw [hr3, rows_insert_union hbNotF]; congr 1; exact rows_insert_union_right hbNotS1
      rw [hb9h] at b9
      let st9 : Store (Regs M) 10 := ⟨st8.reg, segH1 ∪ bR.insert e.1 bRow1 ∪ frame⟩
      have hlkB9 : st9.heap.lookup e.1 = some bRow1 := by
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
          Finmap.lookup_union_right hbNotS1, Finmap.lookup_insert]
      have b10 := rWrite_runs st9 (rA4 M) 5 (rA6 M) (by simp [st9, st8, st7, st6, st3, st2, st1, Store.put]) hlkB9
      let bR1 := bR.insert e.1 bRow2
      have hb10h : st9.heap.insert e.1 (Function.update bRow1 5 (st9.reg (rA6 M))) = segH1 ∪ bR1 ∪ frame := by
        have hr6 : st9.reg (rA6 M) = .ptr rc := by simp [st9, st8, st7, st6, st3, Store.put]
        change (segH1 ∪ bR.insert e.1 bRow1 ∪ frame).insert e.1 _ = _
        rw [hr6, rows_insert_union hbNotF, rows_insert_union_right hbNotS1, rows_insert_insert]
      rw [hb10h] at b10
      let st10 : Store (Regs M) 10 := ⟨st8.reg, segH1 ∪ bR1 ∪ frame⟩
      -- Step 11: cur := cur[1]
      have hkeysB1 : bR1.keys = bR.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
      have hdBF1 : bR1.Disjoint frame := by rw [rows_disjoint_iff_keys, hkeysB1, ← rows_disjoint_iff_keys]; exact dBF
      have hdSB1 : segH1.Disjoint bR1 := by rw [rows_disjoint_iff_keys, hkeysB1, ← rows_disjoint_iff_keys]; exact hdisS1B
      have hlkC10 : st10.heap.lookup c = some cRow := by
        change (segH1 ∪ bR1 ∪ frame).lookup c = some cRow
        have hcNotSB1 : c ∉ segH1 ∪ bR1 := fun m => (Finmap.mem_union.mp m).elim (fun m1 => hdisS1F c m1 hcInF) (fun m2 => hdBF1 c m2 hcInF)
        rw [Finmap.lookup_union_right hcNotSB1, hlkCF]
      have b11 := rRead_runs st10 (rA0 M) 1 (rA0 M) (by simp [st10, st8, st7, st6, st3, st2, st1, Store.put, h0, optPtr]) hlkC10
      let st11 := st10.put (rA0 M) (optPtr (rest.head?.map Prod.fst))
      have hb11 : st10.put (rA0 M) (cRow 1) = st11 := by simp [st11, hc1']
      rw [hb11] at b11
      -- Sizes
      have hsz3 : st3.size = st.size + 1 := by
        simp only [Store.size, st3, st2, st1, Store.put]; rw [keys_insert_card_of_notMem _ hrcFresh]
      have hsz4 : st4.size = st.size + 1 := by
        simp only [Store.size, st4]; rw [keys_insert_card_of_notMem _ hrcFresh]
      have hsz5 : st5.size = st.size + 1 := by
        simp only [Store.size, st5]; rw [keys_insert_card_of_notMem _ hrcFresh]
      have hsz6 : st6.size = st.size + 1 := by
        simp only [Store.size, st6]; rw [keys_insert_card_of_notMem _ hrcFresh]
      have hsz7 : st7.size = st.size + 1 := by
        simp only [Store.size, st7, ← hb7h, updField_keys]; exact hsz6
      have hsz9 : st9.size = st.size + 1 := by
        simp only [Store.size, st9]
        have hd1 : (segH1 ∪ bR.insert e.1 bRow1).Disjoint frame :=
          rows_disjoint_union_left.mpr ⟨hdisS1F, by rw [rows_disjoint_iff_keys, keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB), ← rows_disjoint_iff_keys]; exact dBF⟩
        have hd2 : segH1.Disjoint (bR.insert e.1 bRow1) := by
          rw [rows_disjoint_iff_keys, keys_insert_eq bR, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB), ← rows_disjoint_iff_keys]; exact hdisS1B
        have hsz7' : (segH1 ∪ bR ∪ frame).keys.card = st.size + 1 := hsz7
        rw [rows_union_card hd1, rows_union_card hd2, keys_insert_card_of_mem _ (Finmap.mem_keys.mpr hbInB),
          ← rows_union_card hdisS1B, ← rows_union_card (rows_disjoint_union_left.mpr ⟨hdisS1F, dBF⟩)]
        exact hsz7'
      have hsz10 : st10.size = st.size + 1 := by
        simp only [Store.size, st10]
        have hsz7' : (segH1 ∪ bR ∪ frame).keys.card = st.size + 1 := hsz7
        rw [rows_union_card (rows_disjoint_union_left.mpr ⟨hdisS1F, hdBF1⟩), rows_union_card hdSB1, hkeysB1,
          ← rows_union_card hdisS1B, ← rows_union_card (rows_disjoint_union_left.mpr ⟨hdisS1F, dBF⟩)]
        exact hsz7'
      -- Recursive call
      have hdll1 : DLL (fun x n p => rootCellRow (d.base x.2) n p x.1) segH1 none (segHead.or (some rc)) (seg ++ [(rc, e)]) := by
        have h1_ := hd.snoc (a := rc) (x := e) (fun x n n' p => by funext k; fin_cases k <;> simp [rootCellRow, mkRow]) hrcNotS
        have heqRow : rootCellRow (d.base e.2) none ((seg.getLast?.map Prod.fst).or none) e.1 = newRow := by
          simp [newRow, Option.or_none]
        simpa only [heqRow] using h1_
      have hspRest : ∀ i (hi : i < rest.length), ∃ row, frame.lookup rest[i].1 = some row ∧
          row 0 = .ptr rest[i].2.1 ∧ row 1 = optPtr (rest[i + 1]?.map Prod.fst) := fun i hi =>
        hsp (i + 1) (Nat.succ_lt_succ hi)
      have hinBRest : ∀ x ∈ rest, ∃ row, bR1.lookup x.2.1 = some row ∧ row 2 = .ptr (d.base x.2.2) := by
        intro x hx
        have hne : x.2.1 ≠ e.1 := fun eq => heNotRest (List.mem_map.mpr ⟨x, hx, eq⟩)
        obtain ⟨row, lk, r2_⟩ := hinB x (List.Mem.tail _ hx)
        exact ⟨row, by rw [Finmap.lookup_insert_of_ne _ hne, lk], r2_⟩
      have hlast1 : (seg ++ [(rc, e)]).getLast?.map Prod.fst = some rc := by simp
      obtain ⟨t, segH', bR', addRest, headOut, hRest, htHeap, dSB', dSF', dBF', hAddMap, hDllOut,
          hKeysOut, hOutOut, hInOut, ht1, hpresRest⟩ :=
        ih (seg ++ [(rc, e)]) (segHead.or (some rc)) segH1 bR1 st11
          hspRest hndRest hinBRest hdll1 hdSB1 hdisS1F hdBF1 rfl
          (by simp [st11, Store.put]) (by simp [st11, st10, st8, st7, Store.put])
          (by rw [hlast1]; simp [st11, st10, st8, Store.put, optPtr])
          (by simp [st11, st10, st8, st7, st6, st3, st2, st1, Store.put, h3])
          (by simp [st11, st10, st8, st7, st6, st3, st2, st1, Store.put, hN])
      have hbody : loopBody.Runs st st11 22 (st.size + 1) := by
        have c := seqList_cons (rNil M) b1 (seqList_cons (rNil M) b2 (seqList_cons (rNil M) b3
          (seqList_cons (rNil M) b4 (seqList_cons (rNil M) b5 (seqList_cons (rNil M) b6
            (seqList_cons (rNil M) b7 (seqList_cons (rNil M) b8 (seqList_cons (rNil M) b9
              (seqList_pair (rNil M) b10 b11)))))))))
        have hszs : st1.size = st.size ∧ st2.size = st.size ∧ st8.size = st.size + 1 := ⟨rfl, rfl, hsz7⟩
        exact c.mono (by omega) (by omega)
      have hneLoop : st.reg (rA0 M) ≠ st.reg (rNil M) := by rw [h0, hN]; simp [optPtr]
      have hfull := whileNeq_step (g := rNil M) hneLoop hbody hRest
      have hsz11 : st11.size = st.size + 1 := hsz10
      refine ⟨t, segH', bR', (rc, e) :: addRest, headOut,
        hfull.mono (by simp; omega) (by rw [hsz11]; simp; omega),
        htHeap, dSB', dSF', dBF', by simp [hAddMap], by simpa [List.append_assoc] using hDllOut,
        hKeysOut.trans hkeysB1, ?_, ?_, ht1, ?_⟩
      · intro b hb
        have hne : b ≠ e.1 := fun eq => hb (eq ▸ List.Mem.head _)
        have hnr : b ∉ rest.map (fun x => x.2.1) := fun m => hb (List.Mem.tail _ m)
        rw [hOutOut b hnr, Finmap.lookup_insert_of_ne _ hne]
      · intro rc' e' hmem row hlkRow
        rcases List.mem_cons.mp hmem with hhead | htail
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
          have hrowEq : row = bRow := Option.some.inj (hlkRow.symm.trans hlkB)
          subst hrowEq
          rw [hOutOut e'.1 heNotRest, Finmap.lookup_insert]
        · have he'InR : e'.1 ∈ rest.map (fun x => x.2.1) := by
            have : e' ∈ rest.map Prod.snd := hAddMap ▸ List.mem_map_of_mem htail
            obtain ⟨x, hx, hxe⟩ := List.mem_map.mp this
            exact List.mem_map.mpr ⟨x, hx, congrArg Prod.fst hxe⟩
          have hne : e'.1 ≠ e.1 := fun eq => heNotRest (by dsimp only; rw [← eq]; exact he'InR)
          have hlk1 : bR1.lookup e'.1 = some row := by rw [Finmap.lookup_insert_of_ne _ hne, hlkRow]
          exact hInOut rc' e' htail row hlk1
      · exact (((((((((preservesEngine_put st (i := 14) (by decide) _).trans
          (preservesEngine_put st1 (i := 15) (by decide) _)).trans
          (preservesEngine_alloc st2 (i := 16) (by decide) rc _)).trans
          (preservesEngine_updHeap st3 _)).trans
          (preservesEngine_updHeap st4 _)).trans
          (preservesEngine_updHeap st5 _)).trans
          ((preservesEngine_put st6 (i := 11) (by decide) _).trans (preservesEngine_updHeap _ _))).trans
          ((preservesEngine_put st7 (i := 12) (by decide) _).trans
            ((preservesEngine_updHeap st8 _).trans (preservesEngine_updHeap st9 _)))).trans
          (preservesEngine_put st10 (i := 10) (by decide) _)).trans hpresRest
  -- Combine init + loop
  have hs3Heap : s3.heap = ∅ ∪ baseRows ∪ frame := by change s.heap = _; rw [hheap]; ext k; simp
  obtain ⟨t, rcRows, baseRows', rcList, rcHead, pLoop, htHeap, hdRB, hdRF, hdBF',
      hListMap, hDllOut, hKeysB', hOutB', hInB', ht1, hpresLoop⟩ :=
    hloop entries [] none ∅ baseRows s3 hentSp hentNdB hentBase ⟨rfl, rfl⟩
      (fun _ h _ => (Finmap.notMem_empty h).elim) (fun _ h _ => (Finmap.notMem_empty h).elim)
      hdisBF hs3Heap (by simp [s3, s2, s1, Store.put, hA0]) (by simp [s3, s2, s1, Store.put, optPtr])
      (by simp [s3, s2, Store.put, optPtr]) (by simp [s3, Store.put]) (by simp [s3, s2, s1, Store.put, hNil])
  have hcomb := seqList_cons (rNil M) p1 (seqList_cons (rNil M) p2 (seqList_pair (rNil M) p3 pLoop))
  have hszs : s1.size = s.size ∧ s2.size = s.size ∧ s3.size = s.size := ⟨rfl, rfl, rfl⟩
  refine ⟨t, rcRows, baseRows', rcList, rcHead, hcomb.mono (by omega) (by omega),
    htHeap, hdRB, hdRF, hdBF', hListMap, hDllOut, hKeysB', hOutB', hInB', ht1,
    (((preservesEngine_put s (i := 11) (by decide) _).trans
      (preservesEngine_put s1 (i := 12) (by decide) _)).trans
      (preservesEngine_put s2 (i := 13) (by decide) _)).trans hpresLoop⟩

/-! ### Common Helper for DLL Segment Splicing (`spliceDllEndCode`) -/

/-- Splices a fresh DLL segment `(rSegHead, rSegLast)` between `(rPrev, rNext)` inside
`rNode`'s DLL rooted at `rNode[fHead]`. Zero allocations and preserves ALL registers! -/
def spliceDllEndCode (M : PhysMerger) (fHead : Fin 10)
    (rNode rPrev rNext rSegHead rSegLast : Fin (Regs M)) : Routine (Regs M) 10 :=
  ifEq rSegHead (rNil M) (.skip (Regs M) 10) (seqList (rNil M) [
    ifEq rPrev (rNil M) (rWrite rNode fHead rSegHead) (rWrite rPrev 1 rSegHead),
    ifEq rNext (rNil M) (.skip (Regs M) 10) (seqList (rNil M) [
      rWrite rSegLast 1 rNext,
      rWrite rNext 2 rSegLast
    ])
  ])

theorem spliceDllEnd_runs (M : PhysMerger) {α : Type}
    {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    (hupd1 : ∀ x n n' p, Function.update (mkRowFn x n p) 1 (optPtr n') = mkRowFn x n' p)
    (hupd2 : ∀ x n p p', Function.update (mkRowFn x n p) 2 (optPtr p') = mkRowFn x n p')
    {fHead : Fin 10} {rNode rPrev rNext rSegHead rSegLast : Fin (Regs M)}
    {nodeAddr : ℕ} {nodeRow : Fin 10 → Word}
    {A S B : List (ℕ × α)} {headAB segHead : Option ℕ}
    {dllRows segRows frame : Rows 10}
    (hdAB : DLL mkRowFn dllRows none headAB (A ++ B))
    (hdS : DLL mkRowFn segRows (A.getLast?.map Prod.fst) segHead S)
    (hnodeNotD : nodeAddr ∉ dllRows) (hnodeNotS : nodeAddr ∉ segRows)
    (hnodeHead : nodeRow fHead = optPtr headAB)
    (hdisDS : dllRows.Disjoint segRows)
    (hdisDF : (dllRows.insert nodeAddr nodeRow).Disjoint frame)
    (hdisSF : segRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = dllRows.insert nodeAddr nodeRow ∪ segRows ∪ frame)
    (hNode : s.reg rNode = .ptr nodeAddr)
    (hPrev : s.reg rPrev = optPtr (A.getLast?.map Prod.fst))
    (hNext : s.reg rNext = optPtr (B.head?.map Prod.fst))
    (hSH : s.reg rSegHead = optPtr segHead)
    (hSL : s.reg rSegLast = optPtr (S.getLast?.map Prod.fst))
    (hNil : s.reg (rNil M) = .nil) :
    ∃ t dllRows',
      let head' := (A ++ S ++ B).head?.map Prod.fst
      let nodeRow' := Function.update nodeRow fHead (optPtr head')
      (spliceDllEndCode M fHead rNode rPrev rNext rSegHead rSegLast).Runs s t 10 s.size ∧
      t.reg = s.reg ∧
      t.heap = dllRows'.insert nodeAddr nodeRow' ∪ frame ∧
      nodeAddr ∉ dllRows' ∧
      (dllRows'.insert nodeAddr nodeRow').Disjoint frame ∧
      DLL mkRowFn dllRows' none head' (A ++ S ++ B) := by
  let cPrev := A.getLast?.map Prod.fst
  let cNext := B.head?.map Prod.fst
  let segLast := S.getLast?.map Prod.fst
  let head' := (A ++ S ++ B).head?.map Prod.fst
  let nodeRow' := Function.update nodeRow fHead (optPtr head')
  have hnotF_N : nodeAddr ∉ frame := fun m => hdisDF nodeAddr (Finmap.mem_insert.mpr (.inl rfl)) m
  have hdisD1S : (dllRows.insert nodeAddr nodeRow).Disjoint segRows := fun k hk hs =>
    (Finmap.mem_insert.mp hk).elim (fun eq => hnodeNotS (eq ▸ hs)) (fun m => hdisDS k m hs)
  have hdisD1SF : (dllRows.insert nodeAddr nodeRow ∪ segRows).Disjoint frame :=
    rows_disjoint_union_left.mpr ⟨hdisDF, hdisSF⟩
  cases hsh : segHead with
  | none =>
    have hSnil : S = [] := by
      have hh := hdS.head_eq; rw [hsh] at hh; cases S with | nil => rfl | cons _ _ => simp at hh
    subst hSnil
    obtain ⟨_, rfl⟩ := hdS
    have hheq : head' = headAB := by rw [hdAB.head_eq]; simp [head']
    have hnrEq : nodeRow' = nodeRow := by
      funext k; by_cases hk : k = fHead
      · subst hk; simp [nodeRow', hheq, hnodeHead]
      · simp [nodeRow', Function.update_of_ne hk]
    have hheq' : s.heap = dllRows.insert nodeAddr nodeRow' ∪ frame := by
      rw [hheap, hnrEq]; simp
    have hEqNil : s.reg rSegHead = s.reg (rNil M) := by rw [hSH, hsh, hNil]; rfl
    have p := ifEq_true (Q := seqList (rNil M) [
      ifEq rPrev (rNil M) (rWrite rNode fHead rSegHead) (rWrite rPrev 1 rSegHead),
      ifEq rNext (rNil M) (.skip (Regs M) 10) (seqList (rNil M) [rWrite rSegLast 1 rNext, rWrite rNext 2 rSegLast])])
      hEqNil (Routine.skip_runs s)
    refine ⟨s, dllRows, p.mono (by omega) (by simp), rfl, hheq', hnodeNotD,
      by change (dllRows.insert nodeAddr nodeRow').Disjoint frame; rwa [hnrEq],
      by change DLL mkRowFn dllRows none head' (A ++ [] ++ B); rw [List.append_nil, hheq]; exact hdAB⟩
  | some sh =>
    have hSne : S ≠ [] := by intro e; subst e; obtain ⟨h0, _⟩ := hdS; rw [hsh] at h0; cases h0
    have hslSome : segLast = some (S.getLast hSne).1 := by
      simp [segLast, List.getLast?_eq_getLast_of_ne_nil hSne]
    let sl := (S.getLast hSne).1
    have hslInS : sl ∈ segRows :=
      Finmap.mem_keys.mp (hdS.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map.mpr ⟨S.getLast hSne, List.getLast_mem hSne, rfl⟩))
    have hcPrevIn : ∀ pa, cPrev = some pa → pa ∈ dllRows := by
      intro pa hpa
      by_cases hA : A = []
      · simp [cPrev, hA] at hpa
      · dsimp only [cPrev] at hpa
        rw [List.getLast?_eq_getLast_of_ne_nil hA, Option.map_some, Option.some.injEq] at hpa
        exact Finmap.mem_keys.mp (hdAB.keys_eq.1 ▸ List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨A.getLast hA, List.mem_append_left _ (List.getLast_mem hA), hpa⟩))
    have hcNextIn : ∀ na, cNext = some na → na ∈ dllRows := by
      intro na hna
      cases hB : B with
      | nil => simp [cNext, hB] at hna
      | cons b0 bs =>
        simp only [cNext, hB, List.head?_cons, Option.map_some, Option.some.injEq] at hna
        exact Finmap.mem_keys.mp (hdAB.keys_eq.1 ▸ List.mem_toFinset.mpr
          (List.mem_map.mpr ⟨b0, List.mem_append_right _ (by rw [hB]; exact List.Mem.head _), hna⟩))
    have hlkN : s.heap.lookup nodeAddr = some nodeRow := by
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    -- Step 1: link cPrev or nodeRow[fHead] to sh
    have p1 := ifEq_nil_link_runs (s := s) (rNode := rNode) (rPrev := rPrev) (rVal := rSegHead)
      (fHead := fHead) (fNext := 1) (nodeAddr := nodeAddr) (nodeRow := nodeRow) (optPrev := cPrev)
      hNode hPrev hNil hlkN (fun pa hpa =>
        hheap ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (hcPrevIn pa hpa)))))))
    let hA := updField dllRows cPrev 1 (.ptr sh)
    have hnr1 : cPrev.elim (Function.update nodeRow fHead (.ptr sh)) (fun _ => nodeRow) = nodeRow' := by
      by_cases hA_ : A = []
      · have hcp : cPrev = none := by simp [cPrev, hA_]
        have hhe : head' = some sh := by
          have := hdS.head_eq; rw [hsh] at this
          simp only [head', hA_, List.nil_append, List.head?_append_of_ne_nil _ hSne]; exact this.symm
        simp [hcp, hhe, nodeRow', optPtr]
      · have hcp : cPrev = some (A.getLast hA_).1 := by simp [cPrev, List.getLast?_eq_getLast_of_ne_nil hA_]
        have hhe : head' = headAB := by
          rw [hdAB.head_eq]; simp only [head']
          rw [List.append_assoc, List.head?_append_of_ne_nil _ hA_, List.head?_append_of_ne_nil _ hA_]
        simp only [hcp, Option.elim_some, nodeRow', hhe]
        funext k; by_cases hk : k = fHead
        · subst hk; simp [hnodeHead]
        · simp [Function.update_of_ne hk]
    have hs1Heap : cPrev.elim (s.heap.insert nodeAddr (Function.update nodeRow fHead (s.reg rSegHead)))
        (fun pa => updField s.heap (some pa) 1 (s.reg rSegHead)) =
        hA.insert nodeAddr nodeRow' ∪ segRows ∪ frame := by
      have hrSH : s.reg rSegHead = .ptr sh := by rw [hSH, hsh]; rfl
      rw [hrSH, hheap]
      cases hc : cPrev with
      | none =>
        have hnr : Function.update nodeRow fHead (.ptr sh) = nodeRow' := by simpa [hc] using hnr1
        rw [Option.elim_none, rows_insert_union hnotF_N, rows_insert_union hnodeNotS, rows_insert_insert, hnr]
        simp [hA, hc]
      | some pa =>
        have hpaD : pa ∈ dllRows := hcPrevIn pa hc
        have hnePN : pa ≠ nodeAddr := fun e => hnodeNotD (e ▸ hpaD)
        have hnr : nodeRow = nodeRow' := by simpa [hc] using hnr1
        rw [Option.elim_some,
          updField_union_left 1 (.ptr sh) hdisD1SF (fun _ h => Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Option.some.inj h ▸ hpaD))))),
          updField_union_left 1 (.ptr sh) hdisD1S (fun _ h => Finmap.mem_insert.mpr (.inr (Option.some.inj h ▸ hpaD)))]
        congr 2
        obtain ⟨rp, hlp⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hpaD)
        have hlk' : (dllRows.insert nodeAddr nodeRow).lookup pa = some rp := by rw [Finmap.lookup_insert_of_ne _ hnePN, hlp]
        simp only [hA, hc, updField, hlk', hlp]; rw [hnr]
        apply Finmap.ext_lookup; intro k
        by_cases ek : k = nodeAddr
        · subst ek; rw [Finmap.lookup_insert_of_ne _ hnePN.symm, Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ ek]
          by_cases ep : k = pa
          · subst ep; simp
          · rw [Finmap.lookup_insert_of_ne _ ep, Finmap.lookup_insert_of_ne _ ek, Finmap.lookup_insert_of_ne _ ep]
    rw [hs1Heap] at p1
    let s1 : Store (Regs M) 10 := ⟨s.reg, hA.insert nodeAddr nodeRow' ∪ segRows ∪ frame⟩
    have hnodeNotA : nodeAddr ∉ hA := fun m => hnodeNotD (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m))
    have hdisAS : hA.Disjoint segRows := by rw [rows_disjoint_iff_keys, updField_keys, ← rows_disjoint_iff_keys]; exact hdisDS
    have hdisA1S : (hA.insert nodeAddr nodeRow').Disjoint segRows := fun k hk hs =>
      (Finmap.mem_insert.mp hk).elim (fun eq => hnodeNotS (eq ▸ hs)) (fun m => hdisAS k m hs)
    have hdisA1F : (hA.insert nodeAddr nodeRow').Disjoint frame := by
      rw [rows_disjoint_iff_keys, keys_insert_eq, updField_keys, ← keys_insert_eq, ← rows_disjoint_iff_keys]; exact hdisDF
    have hdisA1SF : (hA.insert nodeAddr nodeRow' ∪ segRows).Disjoint frame := rows_disjoint_union_left.mpr ⟨hdisA1F, hdisSF⟩
    have hsz1 : s1.size = s.size := by
      simp only [Store.size, s1, hheap]
      rw [rows_union_card hdisA1SF, rows_union_card hdisA1S, rows_union_card hdisD1SF, rows_union_card hdisD1S,
        keys_insert_card_of_notMem _ (fun m => hnodeNotA (Finmap.mem_keys.mp m)),
        keys_insert_card_of_notMem _ (fun m => hnodeNotD (Finmap.mem_keys.mp m)), updField_keys]
    -- Step 2: if cNext ≠ nil, write segLast[1] := cNext and cNext[2] := segLast
    let hS := cNext.elim segRows (fun na => updField segRows segLast 1 (.ptr na))
    let hAB := updField hA cNext 2 (.ptr sl)
    let dllRows' := hAB ∪ hS
    have hnodeNotAB : nodeAddr ∉ hAB := fun m => hnodeNotA (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m))
    have hnodeNotS' : nodeAddr ∉ hS := by
      dsimp only [hS]; cases cNext with
      | none => exact hnodeNotS
      | some na => exact fun m => hnodeNotS (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m))
    have hnodeNotOut : nodeAddr ∉ dllRows' := fun m => (Finmap.mem_union.mp m).elim hnodeNotAB hnodeNotS'
    have hdisABS : hAB.Disjoint hS := by
      rw [rows_disjoint_iff_keys, updField_keys]
      dsimp only [hS]; cases cNext <;> simp [rows_disjoint_iff_keys.mp hdisAS]
    have hdisOutF : (dllRows'.insert nodeAddr nodeRow').Disjoint frame := by
      intro k hk hf
      rcases Finmap.mem_insert.mp hk with rfl | hm
      · exact hnotF_N hf
      · rcases Finmap.mem_union.mp hm with h1 | h2
        · exact hdisA1F k (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr h1)))) hf
        · have hkS : k ∈ segRows := by
            dsimp only [hS] at h2; cases hc : cNext with
            | none => simpa [hc] using h2
            | some na => simp only [hc, Option.elim_some] at h2; exact Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr h2)
          exact hdisSF k hkS hf
    have p2 : (ifEq rNext (rNil M) (.skip (Regs M) 10)
        (seqList (rNil M) [rWrite rSegLast 1 rNext, rWrite rNext 2 rSegLast])).Runs s1
        ⟨s.reg, dllRows'.insert nodeAddr nodeRow' ∪ frame⟩ 5 s.size := by
      cases hcN : cNext with
      | none =>
        have hEqN : s1.reg rNext = s1.reg (rNil M) := by
          change s.reg rNext = s.reg (rNil M); rw [hNext, show B.head?.map Prod.fst = cNext from rfl, hcN, hNil]; rfl
        have hEqH : s1.heap = dllRows'.insert nodeAddr nodeRow' ∪ frame := by
          have hABe : hAB = hA := by simp [hAB, hcN]
          have hSe : hS = segRows := by simp [hS, hcN]
          simp only [s1, dllRows', hABe, hSe]
          rw [rows_insert_union hnodeNotS]
        have r := ifEq_true (Q := seqList (rNil M) [rWrite rSegLast 1 rNext, rWrite rNext 2 rSegLast]) hEqN (Routine.skip_runs s1)
        have r' : (ifEq rNext (rNil M) (.skip (Regs M) 10)
            (seqList (rNil M) [rWrite rSegLast 1 rNext, rWrite rNext 2 rSegLast])).Runs s1
            ⟨s.reg, dllRows'.insert nodeAddr nodeRow' ∪ frame⟩ (0 + 1) (max s1.size s1.size) := by
          have hs1Eq : (⟨s.reg, dllRows'.insert nodeAddr nodeRow' ∪ frame⟩ : Store (Regs M) 10) = s1 :=
            congrArg (Store.mk s.reg) hEqH.symm
          rwa [hs1Eq]
        exact r'.mono (by omega) (by rw [hsz1]; simp)
      | some na =>
        have hNeN : s1.reg rNext ≠ s1.reg (rNil M) := by
          change s.reg rNext ≠ s.reg (rNil M); rw [hNext, show B.head?.map Prod.fst = cNext from rfl, hcN, hNil]; simp [optPtr]
        have hnaA : na ∈ hA := Finmap.mem_keys.mp ((updField_keys ..).symm ▸ Finmap.mem_keys.mpr (hcNextIn na hcN))
        have hneNaN : na ≠ nodeAddr := fun e => hnodeNotA (e ▸ hnaA)
        obtain ⟨rsl, hlkSl⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hslInS)
        obtain ⟨rna, hlkNa⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hnaA)
        have hslNotA1 : sl ∉ hA.insert nodeAddr nodeRow' := fun m => hdisA1S sl m hslInS
        have hlkSl1 : s1.heap.lookup sl = some rsl := by
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hslInS)), Finmap.lookup_union_right hslNotA1, hlkSl]
        have q1 := rWrite_runs s1 rSegLast 1 rNext
          (by change s.reg rSegLast = .ptr sl; rw [hSL, show S.getLast?.map Prod.fst = segLast from rfl, hslSome]; rfl) hlkSl1
        have hq1h : s1.heap.insert sl (Function.update rsl 1 (s1.reg rNext)) = hA.insert nodeAddr nodeRow' ∪ hS ∪ frame := by
          have hrN : s1.reg rNext = .ptr na := by
            change s.reg rNext = .ptr na; rw [hNext, show B.head?.map Prod.fst = cNext from rfl, hcN]; rfl
          have hSe : hS = segRows.insert sl (Function.update rsl 1 (.ptr na)) := by
            simp [hS, hcN, segLast, hslSome, updField, hlkSl, sl]
          have hslNotF : sl ∉ frame := fun m => hdisSF sl hslInS m
          change (hA.insert nodeAddr nodeRow' ∪ segRows ∪ frame).insert sl _ = _
          rw [hrN, hSe, rows_insert_union hslNotF, rows_insert_union_right hslNotA1]
        rw [hq1h] at q1
        let s2 : Store (Regs M) 10 := ⟨s.reg, hA.insert nodeAddr nodeRow' ∪ hS ∪ frame⟩
        have hlkNa2 : s2.heap.lookup na = some rna := by
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hnaA)))),
            Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hnaA)), Finmap.lookup_insert_of_ne _ hneNaN, hlkNa]
        have q2 := rWrite_runs s2 rNext 2 rSegLast
          (by change s.reg rNext = .ptr na; rw [hNext, show B.head?.map Prod.fst = cNext from rfl, hcN]; rfl) hlkNa2
        have hq2h : s2.heap.insert na (Function.update rna 2 (s2.reg rSegLast)) = dllRows'.insert nodeAddr nodeRow' ∪ frame := by
          have hrSL : s2.reg rSegLast = .ptr sl := by
            change s.reg rSegLast = .ptr sl; rw [hSL, show S.getLast?.map Prod.fst = segLast from rfl, hslSome]; rfl
          have hABe : hAB = hA.insert na (Function.update rna 2 (.ptr sl)) := by simp [hAB, hcN, updField, hlkNa]
          have hnaNotF : na ∉ frame := fun m => hdisA1F na (Finmap.mem_insert.mpr (.inr hnaA)) m
          have hnaNotS' : na ∉ hS := fun m => hdisABS na (Finmap.mem_keys.mp ((updField_keys ..).symm ▸ Finmap.mem_keys.mpr hnaA)) m
          change (hA.insert nodeAddr nodeRow' ∪ hS ∪ frame).insert na _ = _
          rw [hrSL, rows_insert_union hnaNotF, rows_insert_union hnaNotS']
          congr 1
          rw [rows_insert_union hnodeNotS', hABe]
          congr 1
          apply Finmap.ext_lookup; intro k
          by_cases ek : k = nodeAddr
          · subst ek; rw [Finmap.lookup_insert_of_ne _ hneNaN.symm, Finmap.lookup_insert, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ ek]
            by_cases en : k = na
            · subst en; simp
            · rw [Finmap.lookup_insert_of_ne _ en, Finmap.lookup_insert_of_ne _ ek, Finmap.lookup_insert_of_ne _ en]
        rw [hq2h] at q2
        have hsz2 : s2.size = s.size := by
          have h1 : s2.heap.keys.card = s1.heap.keys.card := by
            simp only [s2]; rw [← hq1h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkSl1)
          exact h1.trans hsz1
        have q := seqList_pair (rNil M) q1 q2
        exact (ifEq_false (P := .skip (Regs M) 10) hNeN q).mono (by omega) (by rw [hsz1, hsz2]; simp)
    have hneSH : s.reg rSegHead ≠ s.reg (rNil M) := by rw [hSH, hsh, hNil]; simp [optPtr]
    have hbody := seqList_pair (rNil M) p1 p2
    have hfull := ifEq_false (P := .skip (Regs M) 10) hneSH hbody
    have hDllOut : DLL mkRowFn dllRows' none head' (A ++ S ++ B) := by
      have hs := hdAB.splice_between hupd1 hupd2 hdS hdisDS
      simpa only [dllRows', hAB, hS, hA, hsh, hslSome, Option.elim_some, cPrev, cNext, segLast, sl, head'] using hs
    exact ⟨⟨s.reg, dllRows'.insert nodeAddr nodeRow' ∪ frame⟩, dllRows',
      hfull.mono (by omega) (by simp), rfl, rfl, hnodeNotOut, hdisOutF, hDllOut⟩

/-! ### Routine 6: `spliceRootReportCode` -/

/-- Unlinks & releases `oldRc` (`rA1`) from root header `rA0` (`root[0]`), walks the report
packet `rA2` rewriting each cell's field `0` from `intBase` to `extBase` (`d.base q`) in-place,
allocates a fresh `RootCell` DLL segment for the reported points, sets `b[4] := 1, b[5] := nc`,
and splices the segment into `root[0]`. Preserves `cReg M 0..9` and `rA2`. -/
def spliceRootReportCode (M : PhysMerger) : Routine (Regs M) 10 :=
  seqList (rNil M) [
    rRead (rA1 M) 2 (rA3 M),
    rRead (rA1 M) 1 (rA4 M),
    ifEq (rA3 M) (rNil M) (rWrite (rA0 M) 0 (rA4 M)) (rWrite (rA3 M) 1 (rA4 M)),
    ifEq (rA4 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA4 M) 2 (rA3 M)),
    rFree (rA1 M),
    rCopy (rA2 M) (rA5 M),
    rClear (rA6 M),
    rClear (rA7 M),
    rCopy (rA3 M) (rA8 M),
    rConst 1 (rA9 M),
    repeatWhileNeq (rA5 M) (rNil M) (rNil M) (seqList (rNil M) [
      rRead (rA5 M) 0 (rA10 M),
      rRead (rA10 M) 2 (rA11 M),
      rWrite (rA5 M) 0 (rA11 M),
      rAlloc (rA12 M),
      rWrite (rA12 M) 0 (rA11 M),
      rWrite (rA12 M) 2 (rA8 M),
      rWrite (rA12 M) 3 (rA10 M),
      ifEq (rA7 M) (rNil M) (rCopy (rA12 M) (rA6 M)) (rWrite (rA7 M) 1 (rA12 M)),
      rCopy (rA12 M) (rA7 M),
      rCopy (rA12 M) (rA8 M),
      rWrite (rA10 M) 4 (rA9 M),
      rWrite (rA10 M) 5 (rA12 M),
      rRead (rA5 M) 1 (rA5 M)
    ]),
    spliceDllEndCode M 0 (rA0 M) (rA3 M) (rA4 M) (rA6 M) (rA7 M)
  ]

theorem spliceRootReport_runs (M : PhysMerger) {d : Directory}
    {root oldRc : ℕ} {delE : Elem} {A B : List (ℕ × Elem)} {rcHead : Option ℕ}
    {rootRow : Fin 10 → Word} {rcRows baseRows outRows frame : Rows 10}
    {outAddrs : List ℕ} {repElems : List Elem}
    (hd : DLL (fun e n p => rootCellRow (d.base e.2) n p e.1) rcRows none rcHead (A ++ (oldRc, delE) :: B))
    (hrootNotR : root ∉ rcRows)
    (hroot0 : rootRow 0 = optPtr rcHead)
    (houtLen : outAddrs.length = repElems.length)
    (houtNd : outAddrs.Nodup)
    (houtSp : ∀ i (hi : i < outAddrs.length), ∃ row, outRows.lookup outAddrs[i] = some row ∧
      row 0 = .ptr (repElems[i]'(houtLen ▸ hi)).1 ∧ row 1 = optPtr outAddrs[i + 1]?)
    (hrepNdB : (repElems.map Prod.fst).Nodup)
    (hrepBase : ∀ e ∈ repElems, ∃ row, baseRows.lookup e.1 = some row ∧ row 2 = .ptr (d.base e.2))
    (hdisRB : (rcRows.insert root rootRow).Disjoint baseRows)
    (hdisRO : (rcRows.insert root rootRow).Disjoint outRows)
    (hdisRF : (rcRows.insert root rootRow).Disjoint frame)
    (hdisBO : baseRows.Disjoint outRows)
    (hdisBF : baseRows.Disjoint frame)
    (hdisOF : outRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = rcRows.insert root rootRow ∪ baseRows ∪ outRows ∪ frame)
    (hA0 : s.reg (rA0 M) = .ptr root)
    (hA1 : s.reg (rA1 M) = .ptr oldRc)
    (hA2 : s.reg (rA2 M) = optPtr outAddrs.head?)
    (hNil : s.reg (rNil M) = .nil) :
    ∃ (t : Store (Regs M) 10) (rcRows' baseRows' outRows' : Rows 10) (segList : List (ℕ × Elem)),
      let head' := (A ++ segList ++ B).head?.map Prod.fst
      let rootRow' := Function.update rootRow 0 (optPtr head')
      (spliceRootReportCode M).Runs s t (30 * repElems.length + 35) (s.size + repElems.length) ∧
      t.heap = rcRows'.insert root rootRow' ∪ baseRows' ∪ outRows' ∪ frame ∧
      root ∉ rcRows' ∧
      (rcRows'.insert root rootRow').Disjoint baseRows' ∧
      (rcRows'.insert root rootRow').Disjoint outRows' ∧
      (rcRows'.insert root rootRow').Disjoint frame ∧
      baseRows'.Disjoint outRows' ∧ baseRows'.Disjoint frame ∧ outRows'.Disjoint frame ∧
      segList.map Prod.snd = repElems ∧
      DLL (fun e n p => rootCellRow (d.base e.2) n p e.1) rcRows' none head' (A ++ segList ++ B) ∧
      baseRows'.keys = baseRows.keys ∧
      (∀ b, b ∉ repElems.map Prod.fst → baseRows'.lookup b = baseRows.lookup b) ∧
      (∀ rc e, (rc, e) ∈ segList → ∀ row, baseRows.lookup e.1 = some row →
        baseRows'.lookup e.1 = some (Function.update (Function.update row 4 (.scalar 1)) 5 (.ptr rc))) ∧
      outRows'.keys = outRows.keys ∧
      Packet10 d outRows' (optPtr outAddrs.head?) (repElems.map Prod.snd) outAddrs ∧
      t.reg (rA2 M) = optPtr outAddrs.head? ∧
      PreservesEngine s t := by
  let mkR : Elem → Option ℕ → Option ℕ → Fin 10 → Word := fun e n p => rootCellRow (d.base e.2) n p e.1
  have hupd1 : ∀ e n n' p, Function.update (mkR e n p) 1 (optPtr n') = mkR e n' p := fun e n n' p => by
    funext k; fin_cases k <;> simp [mkR, rootCellRow, mkRow]
  have hupd2 : ∀ e n p p', Function.update (mkR e n p) 2 (optPtr p') = mkR e n p' := fun e n p p' => by
    funext k; fin_cases k <;> simp [mkR, rootCellRow, mkRow]
  let cPrev := A.getLast?.map Prod.fst
  let cNext := B.head?.map Prod.fst
  let headAB := (A ++ B).head?.map Prod.fst
  let fr0 := baseRows ∪ outRows ∪ frame
  have hdisRFr0 : (rcRows.insert root rootRow).Disjoint fr0 :=
    rows_disjoint_comm (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_comm hdisRB, rows_disjoint_comm hdisRO⟩, rows_disjoint_comm hdisRF⟩)
  have hheap0 : s.heap = rcRows.insert root rootRow ∪ fr0 := by
    rw [hheap]; apply Finmap.ext_lookup; intro k
    by_cases h1 : k ∈ rcRows.insert root rootRow
    · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
        Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases h2 : k ∈ baseRows
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2]
      · by_cases h3 : k ∈ outRows
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)), Finmap.lookup_union_right h2]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1 h2) h3),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h2 h3)]
  -- Step 1: unlink & free oldRc
  have hlenPos : A.length < (A ++ (oldRc, delE) :: B).length := by rw [List.length_append, List.length_cons]; omega
  have haAt := hd.lookup_at hlenPos
  have hgetA : (A ++ (oldRc, delE) :: B)[A.length] = (oldRc, delE) := by rw [List.getElem_append_right (le_refl _)]; simp
  have hnxtA : (A ++ (oldRc, delE) :: B)[A.length + 1]?.map Prod.fst = cNext := by
    rw [List.getElem?_append_right (by omega), show A.length + 1 - A.length = 1 by omega]; cases B <;> rfl
  have hprvA : (if _h0 : A.length = 0 then (none : Option ℕ) else some (A ++ (oldRc, delE) :: B)[A.length - 1].1) = cPrev := by
    by_cases hA : A = []
    · simp [hA, cPrev]
    · have hpos : A.length ≠ 0 := by have := List.length_pos_of_ne_nil hA; omega
      simp only [hpos, ↓reduceDIte, cPrev, List.getLast?_eq_getLast_of_ne_nil hA, Option.map_some, Option.some.injEq]
      rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
  rw [hgetA, hnxtA, hprvA] at haAt
  have haInR : oldRc ∈ rcRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some haAt)
  have hneAR : oldRc ≠ root := fun e => hrootNotR (e ▸ haInR)
  have hnotFr0_N : root ∉ fr0 := fun m => hdisRFr0 root (Finmap.mem_insert.mpr (.inl rfl)) m
  have hnotFr0_R : ∀ k ∈ rcRows, k ∉ fr0 := fun k hk hf => hdisRFr0 k (Finmap.mem_insert.mpr (.inr hk)) hf
  have hlkA : s.heap.lookup oldRc = some (mkR delE cNext cPrev) := by
    rw [hheap0, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr haInR)), Finmap.lookup_insert_of_ne _ hneAR, haAt]
  have hlkN : s.heap.lookup root = some rootRow := by
    rw [hheap0, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have p1 := rRead_runs s (rA1 M) 2 (rA3 M) hA1 hlkA
  let s1 := s.put (rA3 M) (optPtr cPrev)
  have hs1 : s.put (rA3 M) (mkR delE cNext cPrev 2) = s1 := by simp [s1, mkR, rootCellRow, mkRow]
  rw [hs1] at p1
  have p2 := rRead_runs s1 (rA1 M) 1 (rA4 M) (by simp [s1, Store.put, hA1]) hlkA
  let s2 := s1.put (rA4 M) (optPtr cNext)
  have hs2 : s1.put (rA4 M) (mkR delE cNext cPrev 1) = s2 := by simp [s2, mkR, rootCellRow, mkRow]
  rw [hs2] at p2
  have hcPrevIn : ∀ pa, cPrev = some pa → pa ∈ rcRows := by
    intro pa hpa
    by_cases hA : A = []
    · simp [cPrev, hA] at hpa
    · dsimp only [cPrev] at hpa
      rw [List.getLast?_eq_getLast_of_ne_nil hA, Option.map_some, Option.some.injEq] at hpa
      exact Finmap.mem_keys.mp (hd.keys_eq.1 ▸ List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨A.getLast hA, List.mem_append_left _ (List.getLast_mem hA), hpa⟩))
  have hcNextIn : ∀ na, cNext = some na → na ∈ rcRows := by
    intro na hna
    cases hB : B with
    | nil => simp [cNext, hB] at hna
    | cons b0 bs =>
      simp only [cNext, hB, List.head?_cons, Option.map_some, Option.some.injEq] at hna
      exact Finmap.mem_keys.mp (hd.keys_eq.1 ▸ List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨b0, List.mem_append_right _ (List.Mem.tail _ (by rw [hB]; exact List.Mem.head _)), hna⟩))
  have p3 := ifEq_nil_link_runs (s := s2) (rNode := rA0 M) (rPrev := rA3 M) (rVal := rA4 M)
    (fHead := 0) (fNext := 1) (nodeAddr := root) (nodeRow := rootRow) (optPrev := cPrev)
    (by simp [s2, s1, Store.put, hA0]) (by simp [s2, s1, Store.put]) (by simp [s2, s1, Store.put, hNil]) hlkN
    (fun pa hpa => by change pa ∈ s.heap; rw [hheap0]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (hcPrevIn pa hpa)))))
  let h1R := updField rcRows cPrev 1 (optPtr cNext)
  let rootRow1 := Function.update rootRow 0 (optPtr headAB)
  have hhead1 : cPrev.elim (Function.update rootRow 0 (optPtr cNext)) (fun _ => rootRow) = rootRow1 := by
    by_cases hA : A = []
    · have hcp : cPrev = none := by simp [cPrev, hA]
      have hhe : headAB = cNext := by simp [headAB, cNext, hA]
      simp [hcp, hhe, rootRow1]
    · have hcp : cPrev = some (A.getLast hA).1 := by simp [cPrev, List.getLast?_eq_getLast_of_ne_nil hA]
      have hhe : headAB = rcHead := by
        rw [hd.head_eq]; simp only [headAB]
        rw [List.head?_append_of_ne_nil _ hA, List.head?_append_of_ne_nil _ hA]
      simp only [hcp, Option.elim_some, rootRow1, hhe]
      funext k; by_cases hk : k = 0
      · subst hk; simp [hroot0]
      · simp [Function.update_of_ne hk]
  have hs3Heap : cPrev.elim (s2.heap.insert root (Function.update rootRow 0 (s2.reg (rA4 M))))
      (fun pa => updField s2.heap (some pa) 1 (s2.reg (rA4 M))) = h1R.insert root rootRow1 ∪ fr0 := by
    have hr4 : s2.reg (rA4 M) = optPtr cNext := by simp [s2, Store.put]
    have hh2 : s2.heap = rcRows.insert root rootRow ∪ fr0 := hheap0
    rw [hr4, hh2]
    cases hc : cPrev with
    | none =>
      have hnr : Function.update rootRow 0 (optPtr cNext) = rootRow1 := by simpa [hc] using hhead1
      rw [Option.elim_none, rows_insert_union hnotFr0_N, rows_insert_insert, hnr]; simp [h1R, hc]
    | some pa =>
      have hpaR : pa ∈ rcRows := hcPrevIn pa hc
      have hnePN : pa ≠ root := fun e => hrootNotR (e ▸ hpaR)
      have hnr : rootRow = rootRow1 := by simpa [hc] using hhead1
      rw [Option.elim_some, updField_union_left 1 (optPtr cNext) hdisRFr0 (fun _ h => Finmap.mem_insert.mpr (.inr (Option.some.inj h ▸ hpaR)))]
      congr 1
      obtain ⟨rp, hlp⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hpaR)
      have hlk' : (rcRows.insert root rootRow).lookup pa = some rp := by rw [Finmap.lookup_insert_of_ne _ hnePN, hlp]
      simp only [h1R, hc, updField, hlk', hlp]; rw [hnr]
      apply Finmap.ext_lookup; intro k
      by_cases ek : k = root
      · subst ek; rw [Finmap.lookup_insert_of_ne _ hnePN.symm, Finmap.lookup_insert, Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ ek]
        by_cases ep : k = pa
        · subst ep; simp
        · rw [Finmap.lookup_insert_of_ne _ ep, Finmap.lookup_insert_of_ne _ ek, Finmap.lookup_insert_of_ne _ ep]
  rw [hs3Heap] at p3
  let s3 : Store (Regs M) 10 := ⟨s2.reg, h1R.insert root rootRow1 ∪ fr0⟩
  have h1NotR : root ∉ h1R := fun m => hrootNotR (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m))
  have h1Dis : (h1R.insert root rootRow1).Disjoint fr0 := by
    rw [rows_disjoint_iff_keys, keys_insert_eq, updField_keys, ← keys_insert_eq, ← rows_disjoint_iff_keys]; exact hdisRFr0
  have hcNextIn1 : ∀ na, cNext = some na → na ∈ h1R := fun na hna =>
    Finmap.mem_keys.mp ((updField_keys ..).symm ▸ Finmap.mem_keys.mpr (hcNextIn na hna))
  have p4 := ifEq_nil_write_runs (s := s3) (rPtr := rA4 M) (rVal := rA3 M) (f := 2) (optA := cNext)
    (by simp [s3, s2, Store.put]) (by simp [s3, s2, s1, Store.put, hNil])
    (fun na hna => Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (hcNextIn1 na hna)))))
  let h2R := updField h1R cNext 2 (optPtr cPrev)
  have hs4Heap : updField s3.heap cNext 2 (s3.reg (rA3 M)) = h2R.insert root rootRow1 ∪ fr0 := by
    have hr3 : s3.reg (rA3 M) = optPtr cPrev := by simp [s3, s2, s1, Store.put]
    rw [hr3]
    change updField (h1R.insert root rootRow1 ∪ fr0) cNext 2 (optPtr cPrev) = _
    rw [updField_union_left 2 (optPtr cPrev) h1Dis (fun na hna => Finmap.mem_insert.mpr (.inr (hcNextIn1 na hna)))]
    congr 1
    cases hc : cNext with
    | none => simp [h2R, hc]
    | some na =>
      have hna1 : na ∈ h1R := hcNextIn1 na hc
      have hneNN : na ≠ root := fun e => h1NotR (e ▸ hna1)
      obtain ⟨rn, hln⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hna1)
      have hlk' : (h1R.insert root rootRow1).lookup na = some rn := by rw [Finmap.lookup_insert_of_ne _ hneNN, hln]
      simp only [h2R, hc, updField, hlk', hln]
      apply Finmap.ext_lookup; intro k
      by_cases ek : k = root
      · subst ek; rw [Finmap.lookup_insert_of_ne _ hneNN.symm, Finmap.lookup_insert, Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ ek]
        by_cases en : k = na
        · subst en; simp
        · rw [Finmap.lookup_insert_of_ne _ en, Finmap.lookup_insert_of_ne _ ek, Finmap.lookup_insert_of_ne _ en]
  rw [hs4Heap] at p4
  let s4 : Store (Regs M) 10 := ⟨s2.reg, h2R.insert root rootRow1 ∪ fr0⟩
  have haIn2 : oldRc ∈ h2R := Finmap.mem_keys.mp ((updField_keys ..).symm ▸ (updField_keys ..).symm ▸ Finmap.mem_keys.mpr haInR)
  have p5 := rFree_runs s4 (rA1 M) (by simp [s4, s2, s1, Store.put, hA1])
    (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr haIn2))))
  let rcAB := h2R.erase oldRc
  have hABNotR : root ∉ rcAB := fun m => h1NotR (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr (Finmap.mem_erase.mp m).2))
  have hABDisFr0 : (rcAB.insert root rootRow1).Disjoint fr0 := by
    intro k hk hf
    rcases Finmap.mem_insert.mp hk with rfl | hkd
    · exact hnotFr0_N hf
    · exact hnotFr0_R k (Finmap.mem_keys.mp (updField_keys .. ▸ updField_keys .. ▸ Finmap.mem_keys.mpr (Finmap.mem_erase.mp hkd).2)) hf
  have hs5Heap : s4.heap.erase oldRc = rcAB.insert root rootRow1 ∪ fr0 := by
    change (h2R.insert root rootRow1 ∪ fr0).erase oldRc = _
    rw [rows_erase_union (hnotFr0_R oldRc haInR)]; congr 1
    apply Finmap.ext_lookup; intro k
    by_cases ek : k = oldRc
    · subst ek; rw [Finmap.lookup_erase, Finmap.lookup_insert_of_ne _ hneAR, Finmap.lookup_erase]
    · rw [Finmap.lookup_erase_ne ek]
      by_cases en : k = root
      · subst en; simp
      · rw [Finmap.lookup_insert_of_ne _ en, Finmap.lookup_insert_of_ne _ en, Finmap.lookup_erase_ne ek]
  rw [hs5Heap] at p5
  let s5 : Store (Regs M) 10 := ⟨s2.reg, rcAB.insert root rootRow1 ∪ fr0⟩
  have hDllAB : DLL mkR rcAB none headAB (A ++ B) := hd.unlink_mid hupd1 hupd2
  have hsz3 : s3.size = s.size := by
    simp only [Store.size, s3, hheap0]
    rw [rows_union_card h1Dis, rows_union_card hdisRFr0,
      keys_insert_card_of_notMem _ (fun m => h1NotR (Finmap.mem_keys.mp m)),
      keys_insert_card_of_notMem _ (fun m => hrootNotR (Finmap.mem_keys.mp m)), updField_keys]
  have h2NotR : root ∉ h2R := fun m => h1NotR (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m))
  have h2Dis : (h2R.insert root rootRow1).Disjoint fr0 := by
    rw [rows_disjoint_iff_keys, keys_insert_eq, updField_keys, ← keys_insert_eq, ← rows_disjoint_iff_keys]; exact h1Dis
  have hsz4 : s4.size = s.size := by
    simp only [Store.size, s4, hheap0]
    rw [rows_union_card h2Dis, rows_union_card hdisRFr0,
      keys_insert_card_of_notMem _ (fun m => h2NotR (Finmap.mem_keys.mp m)),
      keys_insert_card_of_notMem _ (fun m => hrootNotR (Finmap.mem_keys.mp m)), updField_keys, updField_keys]
  have hsz5 : s5.size ≤ s.size := by
    have : s5.heap.keys.card ≤ s4.heap.keys.card := by simp only [s5]; rw [← hs5Heap]; exact keys_erase_card_le _ _
    exact this.trans_eq hsz4
  -- Step 2: init loop registers
  have p6 := rCopy_runs s5 (rA2 M) (rA5 M); let s6 := s5.put (rA5 M) (optPtr outAddrs.head?)
  have hp6 : s5.put (rA5 M) (s5.reg (rA2 M)) = s6 := by simp [s6, s5, s2, s1, Store.put, hA2]
  rw [hp6] at p6
  have p7 := rClear_runs s6 (rA6 M); let s7 := s6.put (rA6 M) .nil
  have p8 := rClear_runs s7 (rA7 M); let s8 := s7.put (rA7 M) .nil
  have p9 := rCopy_runs s8 (rA3 M) (rA8 M); let s9 := s8.put (rA8 M) (optPtr cPrev)
  have hp9 : s8.put (rA8 M) (s8.reg (rA3 M)) = s9 := by simp [s9, s8, s7, s6, s5, s2, s1, Store.put]
  rw [hp9] at p9
  have p10 := rConst_runs s9 1 (rA9 M); let s10 := s9.put (rA9 M) (.scalar 1)
  -- Loop induction
  let loopBody : Routine (Regs M) 10 := seqList (rNil M) [
    rRead (rA5 M) 0 (rA10 M), rRead (rA10 M) 2 (rA11 M), rWrite (rA5 M) 0 (rA11 M),
    rAlloc (rA12 M), rWrite (rA12 M) 0 (rA11 M), rWrite (rA12 M) 2 (rA8 M), rWrite (rA12 M) 3 (rA10 M),
    ifEq (rA7 M) (rNil M) (rCopy (rA12 M) (rA6 M)) (rWrite (rA7 M) 1 (rA12 M)),
    rCopy (rA12 M) (rA7 M), rCopy (rA12 M) (rA8 M),
    rWrite (rA10 M) 4 (rA9 M), rWrite (rA10 M) 5 (rA12 M), rRead (rA5 M) 1 (rA5 M)]
  let loop := repeatWhileNeq (rA5 M) (rNil M) (rNil M) loopBody
  let bigFr := rcAB.insert root rootRow1 ∪ frame
  have hdisB_Big : baseRows.Disjoint bigFr :=
    rows_disjoint_comm (rows_disjoint_union_left.mpr ⟨fun k hk hb => hABDisFr0 k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hb)))), rows_disjoint_comm hdisBF⟩)
  have hdisO_Big : outRows.Disjoint bigFr :=
    rows_disjoint_comm (rows_disjoint_union_left.mpr ⟨fun k hk ho => hABDisFr0 k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr ho)))), rows_disjoint_comm hdisOF⟩)
  have hloop : ∀ (remO : List ℕ) (remE : List Elem) (seg : List (ℕ × Elem)) (segHead : Option ℕ)
      (segH bR oR : Rows 10) (st : Store (Regs M) 10),
      ∀ (hlen : remO.length = remE.length), remO.Nodup →
      (∀ i (hi : i < remO.length), ∃ row, oR.lookup remO[i] = some row ∧
        row 0 = .ptr (remE[i]'(hlen ▸ hi)).1 ∧ row 1 = optPtr remO[i + 1]?) →
      (remE.map Prod.fst).Nodup →
      (∀ e ∈ remE, ∃ row, bR.lookup e.1 = some row ∧ row 2 = .ptr (d.base e.2)) →
      DLL mkR segH cPrev segHead seg →
      segH.Disjoint bR → segH.Disjoint oR → segH.Disjoint bigFr →
      bR.Disjoint oR → bR.Disjoint bigFr → oR.Disjoint bigFr →
      st.heap = segH ∪ bR ∪ oR ∪ bigFr →
      st.reg (rA5 M) = optPtr remO.head? →
      st.reg (rA6 M) = optPtr segHead →
      st.reg (rA7 M) = optPtr (seg.getLast?.map Prod.fst) →
      st.reg (rA8 M) = optPtr ((seg.getLast?.map Prod.fst).or cPrev) →
      st.reg (rA9 M) = .scalar 1 →
      st.reg (rNil M) = .nil →
      ∃ (t : Store (Regs M) 10) (segH' bR' oR' : Rows 10) (addList : List (ℕ × Elem)) (headOut : Option ℕ),
        loop.Runs st t (30 * remE.length + 1) (st.size + remE.length) ∧
        t.heap = segH' ∪ bR' ∪ oR' ∪ bigFr ∧
        segH'.Disjoint bR' ∧ segH'.Disjoint oR' ∧ segH'.Disjoint bigFr ∧
        bR'.Disjoint oR' ∧ bR'.Disjoint bigFr ∧ oR'.Disjoint bigFr ∧
        addList.map Prod.snd = remE ∧
        DLL mkR segH' cPrev headOut (seg ++ addList) ∧
        bR'.keys = bR.keys ∧
        (∀ b, b ∉ remE.map Prod.fst → bR'.lookup b = bR.lookup b) ∧
        (∀ rc e, (rc, e) ∈ addList → ∀ row, bR.lookup e.1 = some row →
          bR'.lookup e.1 = some (Function.update (Function.update row 4 (.scalar 1)) 5 (.ptr rc))) ∧
        oR'.keys = oR.keys ∧
        (∀ a, a ∉ remO → oR'.lookup a = oR.lookup a) ∧
        Packet10 d oR' (optPtr remO.head?) (remE.map Prod.snd) remO ∧
        t.reg (rA0 M) = st.reg (rA0 M) ∧ t.reg (rA2 M) = st.reg (rA2 M) ∧
        t.reg (rA3 M) = st.reg (rA3 M) ∧ t.reg (rA4 M) = st.reg (rA4 M) ∧
        t.reg (rA6 M) = optPtr headOut ∧
        t.reg (rA7 M) = optPtr ((seg ++ addList).getLast?.map Prod.fst) ∧
        PreservesEngine st t := by
    intro remO
    induction remO with
    | nil =>
      intro remE seg segHead segH bR oR st hlen _ _ _ _ hd dSB dSO dSF dBO dBF dOF hh h5 h6 h7 _ _ hN
      cases remE with
      | cons _ _ => simp at hlen
      | nil =>
        exact ⟨st, segH, bR, oR, [], segHead, whileNeq_done (by rw [h5, hN]; rfl),
          hh, dSB, dSO, dSF, dBO, dBF, dOF, rfl, by simpa using hd, rfl,
          fun _ _ => rfl, (fun _ _ h => by cases h), rfl, fun _ _ => rfl, rfl,
          rfl, rfl, rfl, rfl, h6, by simpa using h7, PreservesEngine.refl st⟩
    | cons oa orest ih =>
      intro remE seg segHead segH bR oR st hlen hndO hspO hndB hinB hd dSB dSO dSF dBO dBF dOF hh h5 h6 h7 h8 h9 hN
      cases remE with
      | nil => simp at hlen
      | cons e erest =>
        have hlenRest : orest.length = erest.length := by simpa using hlen
        obtain ⟨hoaNotR, hndOrest⟩ := List.nodup_cons.mp hndO
        obtain ⟨heNotR, hndBrest⟩ := List.nodup_cons.mp hndB
        obtain ⟨oRow, hlkO, ho0, ho1⟩ := hspO 0 (Nat.zero_lt_succ _)
        simp only [List.getElem_cons_zero] at hlkO ho0 ho1
        have ho1' : oRow 1 = optPtr orest.head? := by cases orest <;> simpa using ho1
        have hoaInO : oa ∈ oR := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkO)
        have hoaNotS : oa ∉ segH := fun m => dSO oa m hoaInO
        have hoaNotB : oa ∉ bR := fun m => dBO oa m hoaInO
        have hoaNotF : oa ∉ bigFr := fun m => dOF oa hoaInO m
        have hlkOS : st.heap.lookup oa = some oRow := by
          rw [hh, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hoaInO)),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hoaNotS hoaNotB), hlkO]
        obtain ⟨bRow, hlkB, hb2⟩ := hinB e (List.Mem.head _)
        have hbInB : e.1 ∈ bR := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkB)
        have hbNotS : e.1 ∉ segH := fun m => dSB e.1 m hbInB
        have hbNotO : e.1 ∉ oR := fun m => dBO e.1 hbInB m
        have hbNotF : e.1 ∉ bigFr := fun m => dBF e.1 hbInB m
        have hlkBS : st.heap.lookup e.1 = some bRow := by
          rw [hh, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hbInB)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)), Finmap.lookup_union_right hbNotS, hlkB]
        -- Steps 1–3: read b, read extBase, rewrite o[0] := extBase
        have b1 := rRead_runs st (rA5 M) 0 (rA10 M) (by simpa [optPtr] using h5) hlkOS
        let st1 := st.put (rA10 M) (.ptr e.1)
        have hb1 : st.put (rA10 M) (oRow 0) = st1 := by simp [st1, ho0]
        rw [hb1] at b1
        have b2 := rRead_runs st1 (rA10 M) 2 (rA11 M) (by simp [st1, Store.put]) hlkBS
        let st2 := st1.put (rA11 M) (.ptr (d.base e.2))
        have hb2_ : st1.put (rA11 M) (bRow 2) = st2 := by simp [st2, hb2]
        rw [hb2_] at b2
        let oRow' := Function.update oRow 0 (.ptr (d.base e.2))
        let oR1 := oR.insert oa oRow'
        have hkeysO1 : oR1.keys = oR.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hoaInO)]
        have b3 := rWrite_runs st2 (rA5 M) 0 (rA11 M) (by simp [st2, st1, Store.put, h5, optPtr]) hlkOS
        have hb3h : st2.heap.insert oa (Function.update oRow 0 (st2.reg (rA11 M))) = segH ∪ bR ∪ oR1 ∪ bigFr := by
          have hr11 : st2.reg (rA11 M) = .ptr (d.base e.2) := by simp [st2, Store.put]
          change st.heap.insert oa _ = _
          rw [hr11, hh, rows_insert_union hoaNotF, rows_insert_union_right (fun m => (Finmap.mem_union.mp m).elim hoaNotS hoaNotB)]
        rw [hb3h] at b3
        let st3 : Store (Regs M) 10 := ⟨st2.reg, segH ∪ bR ∪ oR1 ∪ bigFr⟩
        have hsz3_ : st3.size = st.size := by
          simp only [Store.size, st3]; rw [← hb3h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkOS)
        -- Steps 4–7: alloc rc, fill fields 0, 2, 3
        let rc := st3.heap.keys.sup Nat.succ
        have hrcFresh : rc ∉ st3.heap.keys := fresh_notMem st3.heap
        have hrcNotS : rc ∉ segH := fun m => hrcFresh (by simp [st3, Finmap.keys_union, Finmap.mem_keys.mpr m])
        have hrcNotB : rc ∉ bR := fun m => hrcFresh (by simp [st3, Finmap.keys_union, Finmap.mem_keys.mpr m])
        have hrcNotO1 : rc ∉ oR1 := fun m => hrcFresh (by simp [st3, Finmap.keys_union, Finmap.mem_keys.mpr m])
        have hrcNotF : rc ∉ bigFr := fun m => hrcFresh (by simp [st3, Finmap.keys_union, Finmap.mem_keys.mpr m])
        have b4 := rAlloc_runs st3 (rA12 M)
        let st4 : Store (Regs M) 10 := ⟨Function.update st3.reg (rA12 M) (.ptr rc), st3.heap.insert rc (fun _ => .nil)⟩
        let r1 := Function.update (fun _ : Fin 10 => Word.nil) 0 (.ptr (d.base e.2))
        let r2 := Function.update r1 2 (optPtr ((seg.getLast?.map Prod.fst).or cPrev))
        let newRow := mkR e none ((seg.getLast?.map Prod.fst).or cPrev)
        have b5 := rWrite_runs st4 (rA12 M) 0 (rA11 M) (by simp [st4]) (Finmap.lookup_insert _)
        have hb5h : st4.heap.insert rc (Function.update (fun _ => .nil) 0 (st4.reg (rA11 M))) = st3.heap.insert rc r1 := by
          simp [st4, st3, st2, Store.put, r1]
        rw [hb5h] at b5
        let st5 : Store (Regs M) 10 := ⟨st4.reg, st3.heap.insert rc r1⟩
        have b6 := rWrite_runs st5 (rA12 M) 2 (rA8 M) (by simp [st5, st4]) (Finmap.lookup_insert _)
        have hb6h : st5.heap.insert rc (Function.update r1 2 (st5.reg (rA8 M))) = st3.heap.insert rc r2 := by
          have hr8 : st5.reg (rA8 M) = optPtr ((seg.getLast?.map Prod.fst).or cPrev) := by simp [st5, st4, st3, st2, st1, Store.put, h8]
          rw [hr8]; simp [st5, r2]
        rw [hb6h] at b6
        let st6 : Store (Regs M) 10 := ⟨st4.reg, st3.heap.insert rc r2⟩
        have b7 := rWrite_runs st6 (rA12 M) 3 (rA10 M) (by simp [st6, st4]) (Finmap.lookup_insert _)
        have hnewRowEq : Function.update r2 3 (st6.reg (rA10 M)) = newRow := by
          have hr10 : st6.reg (rA10 M) = .ptr e.1 := by simp [st6, st4, st3, st2, st1, Store.put]
          rw [hr10]; funext k; fin_cases k <;> simp [r2, r1, newRow, mkR, rootCellRow, mkRow, optPtr]
        have hb7h : st6.heap.insert rc (Function.update r2 3 (st6.reg (rA10 M))) = st3.heap.insert rc newRow := by
          simp [st6, hnewRowEq]
        rw [hb7h] at b7
        let st7 : Store (Regs M) 10 := ⟨st4.reg, st3.heap.insert rc newRow⟩
        -- Step 8: link onto seg via `ifEq_nil_snoc_runs`
        have hiffPrev : seg.getLast?.map Prod.fst = none ↔ segHead = none := by rw [hd.head_eq]; cases seg <;> simp
        have hprevInS : ∀ pa, seg.getLast?.map Prod.fst = some pa → pa ∈ segH := by
          intro pa hpa
          cases hsg : seg with
          | nil => simp [hsg] at hpa
          | cons _ _ =>
            have hne : seg ≠ [] := by simp [hsg]
            rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.map_some, Option.some.injEq] at hpa
            exact Finmap.mem_keys.mp (hd.keys_eq.1 ▸ List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨seg.getLast hne, List.getLast_mem hne, hpa⟩))
        have b8 := ifEq_nil_snoc_runs (s := st7) (rPrev := rA7 M) (rNew := rA12 M) (rHead := rA6 M)
          (a := rc) (optPrev := seg.getLast?.map Prod.fst) (optHead := segHead)
          (by simp [st7, st4, st3, st2, st1, Store.put, h7]) (by simp [st7, st4])
          (by simp [st7, st4, st3, st2, st1, Store.put, h6]) (by simp [st7, st4, st3, st2, st1, Store.put, hN])
          hiffPrev (fun pa hpa => Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (hprevInS pa hpa)))))))))
        let segH1 := (updField segH (seg.getLast?.map Prod.fst) 1 (.ptr rc)).insert rc newRow
        have dSO1 : segH.Disjoint oR1 := by rw [rows_disjoint_iff_keys, hkeysO1, ← rows_disjoint_iff_keys]; exact dSO
        have dBO1 : bR.Disjoint oR1 := by rw [rows_disjoint_iff_keys, hkeysO1, ← rows_disjoint_iff_keys]; exact dBO
        have dOF1 : oR1.Disjoint bigFr := by rw [rows_disjoint_iff_keys, hkeysO1, ← rows_disjoint_iff_keys]; exact dOF
        have hdisS1B : segH1.Disjoint bR := fun k hk hb =>
          (Finmap.mem_insert.mp hk).elim (fun eq => hrcNotB (eq ▸ hb))
            (fun m => dSB k (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m)) hb)
        have hdisS1O1 : segH1.Disjoint oR1 := fun k hk ho =>
          (Finmap.mem_insert.mp hk).elim (fun eq => hrcNotO1 (eq ▸ ho))
            (fun m => dSO1 k (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m)) ho)
        have hdisS1F : segH1.Disjoint bigFr := fun k hk hf =>
          (Finmap.mem_insert.mp hk).elim (fun eq => hrcNotF (eq ▸ hf))
            (fun m => dSF k (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m)) hf)
        have hb8h : updField st7.heap (seg.getLast?.map Prod.fst) 1 (.ptr rc) = segH1 ∪ bR ∪ oR1 ∪ bigFr := by
          have hst7 : st7.heap = (segH.insert rc newRow) ∪ bR ∪ oR1 ∪ bigFr := by
            change (segH ∪ bR ∪ oR1 ∪ bigFr).insert rc newRow = _
            rw [rows_insert_union hrcNotF, rows_insert_union hrcNotO1, rows_insert_union hrcNotB]
          rw [hst7]
          have hd1 : ((segH.insert rc newRow) ∪ bR ∪ oR1).Disjoint bigFr :=
            rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨fun k hk hf =>
              (Finmap.mem_insert.mp hk).elim (fun eq => hrcNotF (eq ▸ hf)) (fun m => dSF k m hf), dBF⟩, dOF1⟩
          have hd2 : ((segH.insert rc newRow) ∪ bR).Disjoint oR1 :=
            rows_disjoint_union_left.mpr ⟨fun k hk ho =>
              (Finmap.mem_insert.mp hk).elim (fun eq => hrcNotO1 (eq ▸ ho)) (fun m => dSO1 k m ho), dBO1⟩
          have hd3 : (segH.insert rc newRow).Disjoint bR := fun k hk hb =>
            (Finmap.mem_insert.mp hk).elim (fun eq => hrcNotB (eq ▸ hb)) (fun m => dSB k m hb)
          rw [updField_union_left 1 (.ptr rc) hd1 (fun pa hpa => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (hprevInS pa hpa))))))),
            updField_union_left 1 (.ptr rc) hd2 (fun pa hpa => Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (hprevInS pa hpa))))),
            updField_union_left 1 (.ptr rc) hd3 (fun pa hpa => Finmap.mem_insert.mpr (.inr (hprevInS pa hpa)))]
          congr 3
          cases hgp : seg.getLast?.map Prod.fst with
          | none => simp [segH1, hgp]
          | some pa =>
            have hpaS : pa ∈ segH := hprevInS pa hgp
            have hnePN : pa ≠ rc := fun eq => hrcNotS (eq ▸ hpaS)
            obtain ⟨rp, hlp⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hpaS)
            have hlk' : (segH.insert rc newRow).lookup pa = some rp := by rw [Finmap.lookup_insert_of_ne _ hnePN, hlp]
            simp only [segH1, hgp, updField, hlk', hlp]
            apply Finmap.ext_lookup; intro k
            by_cases ek : k = rc
            · subst ek; rw [Finmap.lookup_insert_of_ne _ hnePN.symm, Finmap.lookup_insert, Finmap.lookup_insert]
            · rw [Finmap.lookup_insert_of_ne _ ek]
              by_cases ep : k = pa
              · subst ep; simp
              · rw [Finmap.lookup_insert_of_ne _ ep, Finmap.lookup_insert_of_ne _ ek, Finmap.lookup_insert_of_ne _ ep]
        rw [hb8h] at b8
        let st8 : Store (Regs M) 10 := ⟨Function.update st7.reg (rA6 M) (optPtr (segHead.or (some rc))), segH1 ∪ bR ∪ oR1 ∪ bigFr⟩
        -- Steps 9 & 10: segLast := rc, prevCell := rc
        have b9 := rCopy_runs st8 (rA12 M) (rA7 M); let st9 := st8.put (rA7 M) (.ptr rc)
        have hb9 : st8.put (rA7 M) (st8.reg (rA12 M)) = st9 := by simp [st9, st8, st7, st4, Store.put]
        rw [hb9] at b9
        have b10 := rCopy_runs st9 (rA12 M) (rA8 M); let st10 := st9.put (rA8 M) (.ptr rc)
        have hb10 : st9.put (rA8 M) (st9.reg (rA12 M)) = st10 := by simp [st10, st9, st8, st7, st4, Store.put]
        rw [hb10] at b10
        -- Steps 11 & 12: b[4] := 1, b[5] := rc
        have hbNotS1 : e.1 ∉ segH1 := fun m => hdisS1B e.1 m hbInB
        have hbNotO1 : e.1 ∉ oR1 := fun m => dBO1 e.1 hbInB m
        have hlkB10 : st10.heap.lookup e.1 = some bRow := by
          change (segH1 ∪ bR ∪ oR1 ∪ bigFr).lookup e.1 = some bRow
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hbInB)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)), Finmap.lookup_union_right hbNotS1, hlkB]
        have b11 := rWrite_runs st10 (rA10 M) 4 (rA9 M) (by simp [st10, st9, st8, st7, st4, st3, st2, st1, Store.put]) hlkB10
        let bRow1 := Function.update bRow 4 (.scalar 1)
        let bRow2 := Function.update bRow1 5 (.ptr rc)
        have hb11h : st10.heap.insert e.1 (Function.update bRow 4 (st10.reg (rA9 M))) = segH1 ∪ bR.insert e.1 bRow1 ∪ oR1 ∪ bigFr := by
          have hr9 : st10.reg (rA9 M) = .scalar 1 := by simp [st10, st9, st8, st7, st4, st3, st2, st1, Store.put, h9]
          change (segH1 ∪ bR ∪ oR1 ∪ bigFr).insert e.1 _ = _
          rw [hr9, rows_insert_union hbNotF, rows_insert_union hbNotO1]; congr 2; exact rows_insert_union_right hbNotS1
        rw [hb11h] at b11
        let st11 : Store (Regs M) 10 := ⟨st10.reg, segH1 ∪ bR.insert e.1 bRow1 ∪ oR1 ∪ bigFr⟩
        have hlkB11 : st11.heap.lookup e.1 = some bRow1 := by
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
            Finmap.lookup_union_right hbNotS1, Finmap.lookup_insert]
        have b12 := rWrite_runs st11 (rA10 M) 5 (rA12 M) (by simp [st11, st10, st9, st8, st7, st4, st3, st2, st1, Store.put]) hlkB11
        let bR1 := bR.insert e.1 bRow2
        have hb12h : st11.heap.insert e.1 (Function.update bRow1 5 (st11.reg (rA12 M))) = segH1 ∪ bR1 ∪ oR1 ∪ bigFr := by
          have hr12 : st11.reg (rA12 M) = .ptr rc := by simp [st11, st10, st9, st8, st7, st4, Store.put]
          change (segH1 ∪ bR.insert e.1 bRow1 ∪ oR1 ∪ bigFr).insert e.1 _ = _
          rw [hr12, rows_insert_union hbNotF, rows_insert_union hbNotO1, rows_insert_union_right hbNotS1, rows_insert_insert]
        rw [hb12h] at b12
        let st12 : Store (Regs M) 10 := ⟨st10.reg, segH1 ∪ bR1 ∪ oR1 ∪ bigFr⟩
        -- Step 13: cur := cur[1]
        have hkeysB1 : bR1.keys = bR.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB)]
        have hdSB1 : segH1.Disjoint bR1 := by rw [rows_disjoint_iff_keys, hkeysB1, ← rows_disjoint_iff_keys]; exact hdisS1B
        have hdBO1' : bR1.Disjoint oR1 := by rw [rows_disjoint_iff_keys, hkeysB1, ← rows_disjoint_iff_keys]; exact dBO1
        have hdBF1 : bR1.Disjoint bigFr := by rw [rows_disjoint_iff_keys, hkeysB1, ← rows_disjoint_iff_keys]; exact dBF
        have hoaInO1 : oa ∈ oR1 := Finmap.mem_insert.mpr (.inl rfl)
        have hlkO12 : st12.heap.lookup oa = some oRow' := by
          have hoaNotSB1 : oa ∉ segH1 ∪ bR1 := fun m => (Finmap.mem_union.mp m).elim (fun m1 => hdisS1O1 oa m1 hoaInO1) (fun m2 => hdBO1' oa m2 hoaInO1)
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hoaInO1)), Finmap.lookup_union_right hoaNotSB1, Finmap.lookup_insert]
        have b13 := rRead_runs st12 (rA5 M) 1 (rA5 M) (by simp [st12, st10, st9, st8, st7, st4, st3, st2, st1, Store.put, h5, optPtr]) hlkO12
        let st13 := st12.put (rA5 M) (optPtr orest.head?)
        have hb13 : st12.put (rA5 M) (oRow' 1) = st13 := by simp [st13, oRow', ho1']
        rw [hb13] at b13
        -- Sizes
        have hsz4_ : st4.size = st.size + 1 := by
          simp only [Store.size, st4]; rw [keys_insert_card_of_notMem _ hrcFresh]; exact congrArg (· + 1) hsz3_
        have hsz5_ : st5.size = st.size + 1 := by
          simp only [Store.size, st5]; rw [keys_insert_card_of_notMem _ hrcFresh]; exact congrArg (· + 1) hsz3_
        have hsz6_ : st6.size = st.size + 1 := by
          simp only [Store.size, st6]; rw [keys_insert_card_of_notMem _ hrcFresh]; exact congrArg (· + 1) hsz3_
        have hsz7_ : st7.size = st.size + 1 := by
          simp only [Store.size, st7]; rw [keys_insert_card_of_notMem _ hrcFresh]; exact congrArg (· + 1) hsz3_
        have hsz8_ : st8.size = st.size + 1 := by
          simp only [Store.size, st8, ← hb8h, updField_keys]; exact hsz7_
        have hsz11_ : st11.size = st.size + 1 := by
          have : st11.heap.keys.card = st10.heap.keys.card := by simp only [st11]; rw [← hb11h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkB10)
          exact this.trans hsz8_
        have hsz12_ : st12.size = st.size + 1 := by
          have : st12.heap.keys.card = st11.heap.keys.card := by simp only [st12]; rw [← hb12h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkB11)
          exact this.trans hsz11_
        -- Recursive call
        have hdll1 : DLL mkR segH1 cPrev (segHead.or (some rc)) (seg ++ [(rc, e)]) :=
          hd.snoc hupd1 hrcNotS
        have hspOrest : ∀ i (hi : i < orest.length), ∃ row, oR1.lookup orest[i] = some row ∧
            row 0 = .ptr (erest[i]'(hlenRest ▸ hi)).1 ∧ row 1 = optPtr orest[i + 1]? := by
          intro i hi
          have hne : orest[i] ≠ oa := fun eq => hoaNotR (eq ▸ List.getElem_mem hi)
          obtain ⟨row, lk, r0, r1_⟩ := hspO (i + 1) (Nat.succ_lt_succ hi)
          exact ⟨row, by rw [Finmap.lookup_insert_of_ne _ hne]; exact lk, r0, r1_⟩
        have hinBrest : ∀ x ∈ erest, ∃ row, bR1.lookup x.1 = some row ∧ row 2 = .ptr (d.base x.2) := by
          intro x hx
          have hne : x.1 ≠ e.1 := fun eq => heNotR (List.mem_map.mpr ⟨x, hx, eq⟩)
          obtain ⟨row, lk, r2_⟩ := hinB x (List.Mem.tail _ hx)
          exact ⟨row, by rw [Finmap.lookup_insert_of_ne _ hne, lk], r2_⟩
        have hlast1 : (seg ++ [(rc, e)]).getLast?.map Prod.fst = some rc := by simp
        obtain ⟨t, segH', bR', oR', addRest, headOut, hRest, htHeap, dSB', dSO', dSF', dBO', dBF', dOF',
            hAddMap, hDllOut, hKeysB', hOutB', hInB', hKeysO', hOutO', hPktRest, ht0, ht2, ht3, ht4, ht6, ht7, hpresRest⟩ :=
          ih erest (seg ++ [(rc, e)]) (segHead.or (some rc)) segH1 bR1 oR1 st13
            hlenRest hndOrest hspOrest hndBrest hinBrest hdll1 hdSB1 hdisS1O1 hdisS1F hdBO1' hdBF1 dOF1 rfl
            (by simp [st13, Store.put]) (by simp [st13, st12, st10, st9, st8, Store.put])
            (by rw [hlast1]; simp [st13, st12, st10, st9, Store.put, optPtr])
            (by rw [hlast1]; simp [st13, st12, st10, Store.put, optPtr])
            (by simp [st13, st12, st10, st9, st8, st7, st4, st3, st2, st1, Store.put, h9])
            (by simp [st13, st12, st10, st9, st8, st7, st4, st3, st2, st1, Store.put, hN])
        have hbody : loopBody.Runs st st13 26 (st.size + 1) := by
          have c : loopBody.Runs st st13 _ (st.size + 1) :=
            seqList_cons_le (rNil M) (b1.mono le_rfl (by omega))
            (seqList_cons_le (rNil M) (b2.mono le_rfl (by change st.size ≤ _; omega))
            (seqList_cons_le (rNil M) (b3.mono le_rfl (by change st.size ≤ _; omega))
            (seqList_cons_le (rNil M) (b4.mono le_rfl (by rw [hsz3_]))
            (seqList_cons_le (rNil M) (b5.mono le_rfl (by rw [hsz4_]))
            (seqList_cons_le (rNil M) (b6.mono le_rfl (by rw [hsz5_]))
            (seqList_cons_le (rNil M) (b7.mono le_rfl (by rw [hsz6_]))
            (seqList_cons_le (rNil M) (b8.mono le_rfl (by rw [hsz7_]))
            (seqList_cons_le (rNil M) (b9.mono le_rfl (by rw [hsz8_]))
            (seqList_cons_le (rNil M) (b10.mono le_rfl (by change st8.size ≤ _; rw [hsz8_]))
            (seqList_cons_le (rNil M) (b11.mono le_rfl (by change st8.size ≤ _; rw [hsz8_]))
            (seqList_pair_le (rNil M) (b12.mono le_rfl (by rw [hsz11_]))
              (b13.mono le_rfl (by rw [hsz12_])))))))))))))
          exact c.mono (by omega) le_rfl
        have hneLoop : st.reg (rA5 M) ≠ st.reg (rNil M) := by rw [h5, hN]; simp [optPtr]
        have hfull := whileNeq_step (g := rNil M) hneLoop hbody hRest
        have hsz13 : st13.size = st.size + 1 := hsz12_
        have hPktOut : Packet10 d oR' (optPtr (oa :: orest).head?) ((e :: erest).map Prod.snd) (oa :: orest) := by
          refine ⟨rfl, oRow', (hOutO' oa hoaNotR).trans (Finmap.lookup_insert _), by simp [oRow'], ?_⟩
          have ho1'' : oRow' 1 = optPtr orest.head? := by simp [oRow', ho1']
          rw [ho1'']; exact hPktRest
        refine ⟨t, segH', bR', oR', (rc, e) :: addRest, headOut,
          hfull.mono (by simp; omega) (by rw [hsz13]; simp; omega),
          htHeap, dSB', dSO', dSF', dBO', dBF', dOF',
          by simp [hAddMap], by simpa [List.append_assoc] using hDllOut,
          hKeysB'.trans hkeysB1, ?_, ?_, hKeysO'.trans hkeysO1, ?_, hPktOut,
          by simpa [st13, st12, st10, st9, st8, st7, st4, st3, st2, st1, Store.put] using ht0,
          by simpa [st13, st12, st10, st9, st8, st7, st4, st3, st2, st1, Store.put] using ht2,
          by simpa [st13, st12, st10, st9, st8, st7, st4, st3, st2, st1, Store.put] using ht3,
          by simpa [st13, st12, st10, st9, st8, st7, st4, st3, st2, st1, Store.put] using ht4,
          ht6, by simpa [List.append_assoc] using ht7, ?_⟩
        · intro b hb
          have hne : b ≠ e.1 := fun eq => hb (eq ▸ List.Mem.head _)
          have hnr : b ∉ erest.map Prod.fst := fun m => hb (List.Mem.tail _ m)
          rw [hOutB' b hnr, Finmap.lookup_insert_of_ne _ hne]
        · intro rc' e' hmem row hlkRow
          rcases List.mem_cons.mp hmem with hhead | htail
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
            have hrowEq : row = bRow := Option.some.inj (hlkRow.symm.trans hlkB)
            subst hrowEq
            rw [hOutB' e'.1 heNotR, Finmap.lookup_insert]
          · have he'InR : e'.1 ∈ erest.map Prod.fst :=
              List.mem_map.mpr ⟨e', hAddMap ▸ List.mem_map_of_mem htail, rfl⟩
            have hne : e'.1 ≠ e.1 := fun eq => heNotR (by rw [← eq]; exact he'InR)
            exact hInB' rc' e' htail row (by rw [Finmap.lookup_insert_of_ne _ hne, hlkRow])
        · intro a ha
          have hne : a ≠ oa := fun eq => ha (eq ▸ List.Mem.head _)
          have hnr : a ∉ orest := fun m => ha (List.Mem.tail _ m)
          rw [hOutO' a hnr, Finmap.lookup_insert_of_ne _ hne]
        · exact ((((((((((preservesEngine_put st (i := 20) (by decide) _).trans
            (preservesEngine_put st1 (i := 21) (by decide) _)).trans
            (preservesEngine_updHeap st2 _)).trans
            (preservesEngine_alloc st3 (i := 22) (by decide) rc _)).trans
            (preservesEngine_updHeap st4 _)).trans
            (preservesEngine_updHeap st5 _)).trans
            (preservesEngine_updHeap st6 _)).trans
            ((preservesEngine_put st7 (i := 16) (by decide) _).trans (preservesEngine_updHeap _ _))).trans
            (((preservesEngine_put st8 (i := 17) (by decide) _).trans
              (preservesEngine_put st9 (i := 18) (by decide) _)).trans
              ((preservesEngine_updHeap st10 _).trans (preservesEngine_updHeap st11 _)))).trans
            (preservesEngine_put st12 (i := 15) (by decide) _)).trans hpresRest
  -- Rearrange s10.heap for loop
  have hs10Heap : s10.heap = ∅ ∪ baseRows ∪ outRows ∪ bigFr := by
    change rcAB.insert root rootRow1 ∪ fr0 = _
    apply Finmap.ext_lookup; intro k
    by_cases hkB : k ∈ baseRows
    · have hnR : k ∉ rcAB.insert root rootRow1 := fun m => hABDisFr0 k m (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkB))))
      rw [Finmap.lookup_union_right hnR, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkB)), Finmap.lookup_union_left hkB,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkB)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkB)), Finmap.lookup_union_right Finmap.notMem_empty]
    · by_cases hkO : k ∈ outRows
      · have hnR : k ∉ rcAB.insert root rootRow1 := fun m => hABDisFr0 k m (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkO))))
        rw [Finmap.lookup_union_right hnR, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkO)), Finmap.lookup_union_right hkB,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkO)), Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim Finmap.notMem_empty hkB)]
      · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim Finmap.notMem_empty hkB) hkO)]
        by_cases hkR : k ∈ rcAB.insert root rootRow1
        · rw [Finmap.lookup_union_left hkR, Finmap.lookup_union_left hkR]
        · rw [Finmap.lookup_union_right hkR, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkB hkO), Finmap.lookup_union_right hkR]
  obtain ⟨s11, segRows, baseRows', outRows', segList, segHead, pLoop, hs11Heap, hdSB, hdSO, hdSBig, hdBO', hdBBig, hdOBig,
      hSegMap, hDllSeg, hKeysB', hOutB', hInB', hKeysO', _, hPktOut, hs11A0, hs11A2, hs11A3, hs11A4, hs11A6, hs11A7, hpresLoop⟩ :=
    hloop outAddrs repElems [] none ∅ baseRows outRows s10 houtLen houtNd houtSp hrepNdB hrepBase ⟨rfl, rfl⟩
      (fun _ h _ => (Finmap.notMem_empty h).elim) (fun _ h _ => (Finmap.notMem_empty h).elim)
      (fun _ h _ => (Finmap.notMem_empty h).elim) hdisBO hdisB_Big hdisO_Big hs10Heap
      (by simp [s10, s9, s8, s7, s6, Store.put]) (by simp [s10, s9, s8, s7, Store.put, optPtr])
      (by simp [s10, s9, s8, Store.put, optPtr]) (by simp [s10, s9, Store.put])
      (by simp [s10, Store.put]) (by simp [s10, s9, s8, s7, s6, s5, s2, s1, Store.put, hNil])
  -- Step 3: spliceDllEndCode
  let frSplice := baseRows' ∪ outRows' ∪ frame
  have hrootNotS : root ∉ segRows := fun m => hdSBig root m (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl))))
  have hdisRS : rcAB.Disjoint segRows := fun k hk hs => hdSBig k hs (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hk))))
  have hdisR1Fr : (rcAB.insert root rootRow1).Disjoint frSplice := by
    intro k hk hf
    rcases Finmap.mem_union.mp hf with hbo | hfr
    · rcases Finmap.mem_union.mp hbo with hb | ho
      · exact hdBBig k hb (Finmap.mem_union.mpr (.inl hk))
      · exact hdOBig k ho (Finmap.mem_union.mpr (.inl hk))
    · exact hABDisFr0 k hk (Finmap.mem_union.mpr (.inr hfr))
  have hdisSFr : segRows.Disjoint frSplice := by
    intro k hk hf
    rcases Finmap.mem_union.mp hf with hbo | hfr
    · rcases Finmap.mem_union.mp hbo with hb | ho
      · exact hdSB k hk hb
      · exact hdSO k hk ho
    · exact hdSBig k hk (Finmap.mem_union.mpr (.inr hfr))
  have hs11Splice : s11.heap = rcAB.insert root rootRow1 ∪ segRows ∪ frSplice := by
    rw [hs11Heap]; apply Finmap.ext_lookup; intro k
    by_cases hkR : k ∈ rcAB.insert root rootRow1
    · have hnS : k ∉ segRows := fun m => hdSBig k m (Finmap.mem_union.mpr (.inl hkR))
      have hnB : k ∉ baseRows' := fun m => hdBBig k m (Finmap.mem_union.mpr (.inl hkR))
      have hnO : k ∉ outRows' := fun m => hdOBig k m (Finmap.mem_union.mpr (.inl hkR))
      rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hnS hnB) hnO),
        Finmap.lookup_union_left hkR, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkR)), Finmap.lookup_union_left hkR]
    · by_cases hkS : k ∈ segRows
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkS)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkS)), Finmap.lookup_union_left hkS,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkS)), Finmap.lookup_union_right hkR]
      · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkR hkS)]
        by_cases hkB : k ∈ baseRows'
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkB)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkB)), Finmap.lookup_union_right hkS,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkB)), Finmap.lookup_union_left hkB]
        · by_cases hkO : k ∈ outRows'
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkO)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkS hkB),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkO)), Finmap.lookup_union_right hkB]
          · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hkS hkB) hkO),
              Finmap.lookup_union_right hkR, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkB hkO)]
  have hPresS11Nil : s11.reg (rNil M) = .nil := by
    change s11.reg (cReg M ⟨8, by omega⟩) = .nil
    rw [hpresLoop ⟨8, by decide⟩]; simp [s10, s9, s8, s7, s6, s5, s2, s1, Store.put, hNil]
  obtain ⟨t, rcRows', pSplice, htReg, htHeap0, hrootNotOut, hdisOutFr, hDllOut⟩ :=
    spliceDllEnd_runs M (fHead := 0) hupd1 hupd2 hDllAB (by simpa using hDllSeg) hABNotR hrootNotS
      (by simp [rootRow1]) hdisRS hdisR1Fr hdisSFr hs11Splice
      (by rw [hs11A0]; simp [s10, s9, s8, s7, s6, s5, s2, s1, Store.put, hA0])
      (by rw [hs11A3]; simp [s10, s9, s8, s7, s6, s5, s2, s1, Store.put, cPrev])
      (by rw [hs11A4]; simp [s10, s9, s8, s7, s6, s5, s2, s1, Store.put, cNext])
      hs11A6 (by simpa using hs11A7) hPresS11Nil
  have hrootRowEq : Function.update rootRow1 0 (optPtr ((A ++ segList ++ B).head?.map Prod.fst)) =
      Function.update rootRow 0 (optPtr ((A ++ segList ++ B).head?.map Prod.fst)) := by
    funext k; by_cases hk : k = 0 <;> simp [rootRow1, hk]
  have hdOutB : (rcRows'.insert root (Function.update rootRow 0 (optPtr ((A ++ segList ++ B).head?.map Prod.fst)))).Disjoint baseRows' :=
    fun k hk hb => hdisOutFr k (hrootRowEq.symm ▸ hk) (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hb))))
  have hdOutO : (rcRows'.insert root (Function.update rootRow 0 (optPtr ((A ++ segList ++ B).head?.map Prod.fst)))).Disjoint outRows' :=
    fun k hk ho => hdisOutFr k (hrootRowEq.symm ▸ hk) (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr ho))))
  have hdOutF : (rcRows'.insert root (Function.update rootRow 0 (optPtr ((A ++ segList ++ B).head?.map Prod.fst)))).Disjoint frame :=
    fun k hk hf => hdisOutFr k (hrootRowEq.symm ▸ hk) (Finmap.mem_union.mpr (.inr hf))
  have hdB'F : baseRows'.Disjoint frame := fun k hb hf => hdBBig k hb (Finmap.mem_union.mpr (.inr hf))
  have hdO'F : outRows'.Disjoint frame := fun k ho hf => hdOBig k ho (Finmap.mem_union.mpr (.inr hf))
  have htHeap : t.heap = rcRows'.insert root (Function.update rootRow 0 (optPtr ((A ++ segList ++ B).head?.map Prod.fst))) ∪ baseRows' ∪ outRows' ∪ frame := by
    rw [htHeap0, hrootRowEq]
    apply Finmap.ext_lookup; intro k
    by_cases h1 : k ∈ rcRows'.insert root (Function.update rootRow 0 (optPtr ((A ++ segList ++ B).head?.map Prod.fst)))
    · rw [Finmap.lookup_union_left h1,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases h2 : k ∈ baseRows'
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1]
      · by_cases h3 : k ∈ outRows'
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)), Finmap.lookup_union_right h2,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)), Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2)]
        · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h2 h3),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1 h2) h3)]
  have hsz11 : s11.size ≤ s.size + repElems.length := by
    have hcardSeg : segRows.keys.card = repElems.length := by
      rw [hDllSeg.card_eq]; simpa using congrArg List.length hSegMap
    have hcard10 : s10.size ≤ s.size := hsz5
    have hs10eq : (baseRows ∪ outRows ∪ bigFr).keys.card = s10.size := by
      change (baseRows ∪ outRows ∪ bigFr).keys.card = s10.heap.keys.card; rw [hs10Heap]; simp
    have hd1 : (baseRows ∪ outRows).Disjoint bigFr := rows_disjoint_union_left.mpr ⟨hdisB_Big, hdisO_Big⟩
    have hd2 : (segRows ∪ baseRows' ∪ outRows').Disjoint bigFr :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdSBig, hdBBig⟩, hdOBig⟩
    have hd3 : (segRows ∪ baseRows').Disjoint outRows' := rows_disjoint_union_left.mpr ⟨hdSO, hdBO'⟩
    simp only [Store.size, hs11Heap]
    rw [rows_union_card hd2, rows_union_card hd3, rows_union_card hdSB, hKeysB', hKeysO', hcardSeg]
    rw [rows_union_card hd1, rows_union_card hdisBO] at hs10eq
    change _ ≤ s.size + repElems.length
    omega
  have hcomb : (spliceRootReportCode M).Runs s t (30 * repElems.length + 35) (s.size + repElems.length) := by
    have c : (spliceRootReportCode M).Runs s t _ (s.size + repElems.length) :=
      seqList_cons_le (rNil M) (p1.mono le_rfl (by omega))
      (seqList_cons_le (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (p3.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (p4.mono le_rfl (by rw [hsz3]; omega))
      (seqList_cons_le (rNil M) (p5.mono le_rfl (by rw [hsz4]; omega))
      (seqList_cons_le (rNil M) (p6.mono le_rfl (by omega))
      (seqList_cons_le (rNil M) (p7.mono le_rfl (by change s5.size ≤ _; omega))
      (seqList_cons_le (rNil M) (p8.mono le_rfl (by change s5.size ≤ _; omega))
      (seqList_cons_le (rNil M) (p9.mono le_rfl (by change s5.size ≤ _; omega))
      (seqList_cons_le (rNil M) (p10.mono le_rfl (by change s5.size ≤ _; omega))
      (seqList_pair_le (rNil M) (pLoop.mono le_rfl (by change s5.size + repElems.length ≤ _; omega))
        (pSplice.mono le_rfl hsz11)))))))))))
    exact c.mono (by omega) le_rfl
  have hpres : PreservesEngine s t := by
    have h1 : PreservesEngine s s10 :=
      ((((((preservesEngine_put s (i := 13) (by decide) _).trans
        (preservesEngine_put s1 (i := 14) (by decide) _)).trans
        (preservesEngine_updHeap s2 _)).trans
        (preservesEngine_updHeap s3 _)).trans
        (preservesEngine_updHeap s4 _)).trans
        ((((preservesEngine_put s5 (i := 15) (by decide) _).trans
          (preservesEngine_put s6 (i := 16) (by decide) _)).trans
          (preservesEngine_put s7 (i := 17) (by decide) _)).trans
          ((preservesEngine_put s8 (i := 18) (by decide) _).trans
            (preservesEngine_put s9 (i := 19) (by decide) _))))
    exact (h1.trans hpresLoop).trans (fun j => by rw [htReg])
  refine ⟨t, rcRows', baseRows', outRows', segList, hcomb,
    htHeap, hrootNotOut, hdOutB, hdOutO, hdOutF, hdBO', hdB'F, hdO'F,
    hSegMap, hDllOut, hKeysB', hOutB', hInB', hKeysO', hPktOut,
    by rw [htReg, hs11A2]; simp [s10, s9, s8, s7, s6, s5, s2, s1, Store.put, hA2], hpres⟩

/-! ### Routine 7: `classifySideCode` & `spliceReportCode` -/

/-- Classifies whether `rA11` (`intBase`) comes from the left child (`rA5 = lNode`) or
right child of a fork, writing `0` (left) or `1` (right) into `rA13[5]`.
Uses `rA9` as scratch; preserves every other register and heap row! -/
def classifySideCode (M : PhysMerger) : Routine (Regs M) 10 :=
  seqList (rNil M) [
    rConst 1 (rA9 M),
    rWrite (rA13 M) 5 (rA9 M),
    rRead (rA11 M) 6 (rA9 M),
    ifEq (rA9 M) (rA5 M) (seqList (rNil M) [rConst 0 (rA9 M), rWrite (rA13 M) 5 (rA9 M)]) (.skip (Regs M) 10),
    ifEq (rA12 M) (rNil M) (.skip (Regs M) 10) (seqList (rNil M) [
      rRead (rA12 M) 4 (rA9 M),
      ifEq (rA9 M) (rA5 M) (seqList (rNil M) [rConst 0 (rA9 M), rWrite (rA13 M) 5 (rA9 M)]) (.skip (Regs M) 10)
    ])
  ]

theorem classifySide_runs (M : PhysMerger) {s : Store (Regs M) 10}
    {lNode b eNew : ℕ} {belowOpt : Option ℕ} {bRow curRow : Fin 10 → Word} {side : Bool}
    (hA5 : s.reg (rA5 M) = .ptr lNode)
    (hA11 : s.reg (rA11 M) = .ptr b)
    (hA12 : s.reg (rA12 M) = optPtr belowOpt)
    (hA13 : s.reg (rA13 M) = .ptr eNew)
    (hNil : s.reg (rNil M) = .nil)
    (hneBE : b ≠ eNew)
    (hneBelE : ∀ e, belowOpt = some e → e ≠ eNew)
    (hlkB : s.heap.lookup b = some bRow)
    (hlkE : s.heap.lookup eNew = some curRow)
    (hlkBel : ∀ e, belowOpt = some e → ∃ eRow, s.heap.lookup e = some eRow)
    (hside : if side = false then
      (bRow 6 = .ptr lNode ∨ ∃ e eRow, belowOpt = some e ∧ s.heap.lookup e = some eRow ∧ eRow 4 = .ptr lNode)
      else (bRow 6 ≠ .ptr lNode ∧ ∀ e eRow, belowOpt = some e → s.heap.lookup e = some eRow → eRow 4 ≠ .ptr lNode)) :
    ∃ w9 : Word,
      (classifySideCode M).Runs s
        ⟨Function.update s.reg (rA9 M) w9,
          s.heap.insert eNew (Function.update curRow 5 (.scalar (if side then 1 else 0)))⟩ 20 s.size := by
  have heIn : eNew ∈ s.heap.keys := Finmap.mem_of_lookup_eq_some hlkE
  -- Step 1 & 2: default eNew[5] := 1
  have p1 := rConst_runs s 1 (rA9 M)
  let s1 := s.put (rA9 M) (.scalar 1)
  have p2 := rWrite_runs s1 (rA13 M) 5 (rA9 M) (by simp [s1, Store.put, hA13]) hlkE
  let row1 := Function.update curRow 5 (.scalar 1)
  let row0 := Function.update curRow 5 (.scalar 0)
  have hrow0 : Function.update row1 5 (.scalar 0) = row0 := by
    funext k; by_cases hk : k = 5 <;> simp [row1, row0, hk]
  have hrow0_0 : Function.update row0 5 (.scalar 0) = row0 := by
    funext k; by_cases hk : k = 5 <;> simp [row0, hk]
  have hp2h : s1.heap.insert eNew (Function.update curRow 5 (s1.reg (rA9 M))) = s.heap.insert eNew row1 := by
    simp [s1, Store.put, row1]
  rw [hp2h] at p2
  let s2 : Store (Regs M) 10 := ⟨s1.reg, s.heap.insert eNew row1⟩
  have hsz2 : s2.size = s.size := keys_insert_card_of_mem _ heIn
  -- Step 3: read b[6] into rA9
  have hlkB2 : s2.heap.lookup b = some bRow := by simp [s2, Finmap.lookup_insert_of_ne _ hneBE, hlkB]
  have p3 := rRead_runs s2 (rA11 M) 6 (rA9 M) (by simp [s2, s1, Store.put, hA11]) hlkB2
  let s3 : Store (Regs M) 10 := ⟨Function.update s.reg (rA9 M) (bRow 6), s.heap.insert eNew row1⟩
  have hs3 : s2.put (rA9 M) (bRow 6) = s3 := by
    simp only [Store.put, s2, s1, s3, Function.update_idem]
  rw [hs3] at p3
  -- Step 4: if bRow 6 == lNode then eNew[5] := 0 else skip
  let bTest1 : Bool := decide (bRow 6 = .ptr lNode)
  let rowAfter1 := if bTest1 then row0 else row1
  let w9_4 : Word := if bTest1 then .scalar 0 else bRow 6
  let s4 : Store (Regs M) 10 := ⟨Function.update s.reg (rA9 M) w9_4, s.heap.insert eNew rowAfter1⟩
  have p4 : (ifEq (rA9 M) (rA5 M) (seqList (rNil M) [rConst 0 (rA9 M), rWrite (rA13 M) 5 (rA9 M)]) (.skip (Regs M) 10)).Runs s3 s4 4 s.size := by
    by_cases h1 : bRow 6 = .ptr lNode
    · have hbt : bTest1 = true := decide_eq_true h1
      have heq : s3.reg (rA9 M) = s3.reg (rA5 M) := by simp [s3, h1, hA5]
      have q1 := rConst_runs s3 0 (rA9 M)
      let st1 : Store (Regs M) 10 := ⟨Function.update s.reg (rA9 M) (.scalar 0), s.heap.insert eNew row1⟩
      have hq1 : s3.put (rA9 M) (.scalar 0) = st1 := by simp [Store.put, s3, st1]
      rw [hq1] at q1
      have q2 := rWrite_runs st1 (rA13 M) 5 (rA9 M) (by simp [st1, hA13]) (Finmap.lookup_insert _)
      have hq2h : st1.heap.insert eNew (Function.update row1 5 (st1.reg (rA9 M))) = s4.heap := by
        simp [st1, s4, rowAfter1, hbt, hrow0]
      have hq2s : (⟨st1.reg, st1.heap.insert eNew (Function.update row1 5 (st1.reg (rA9 M)))⟩ : Store (Regs M) 10) = s4 := by
        rw [hq2h]; simp [st1, s4, w9_4, hbt]
      rw [hq2s] at q2
      have hszSt1 : st1.size = s.size := hsz2
      have qc := seqList_pair_le (rNil M) (q1.mono le_rfl (by change s2.size ≤ _; rw [hsz2])) (q2.mono le_rfl (by rw [hszSt1]))
      exact (ifEq_true (Q := .skip (Regs M) 10) heq qc).mono (by omega) (by change max s2.size s.size ≤ _; rw [hsz2]; simp)
    · have hbt : bTest1 = false := decide_eq_false h1
      have hne : s3.reg (rA9 M) ≠ s3.reg (rA5 M) := by simp [s3, h1, hA5]
      have hs4Eq : s4 = s3 := by simp [s4, s3, w9_4, rowAfter1, hbt]
      rw [hs4Eq]
      exact (ifEq_false (P := seqList (rNil M) [rConst 0 (rA9 M), rWrite (rA13 M) 5 (rA9 M)]) hne (Routine.skip_runs s3)).mono
        (by omega) (by change max s2.size s2.size ≤ _; rw [hsz2]; simp)
  -- Step 5: if below ≠ nil then read below[4], if == lNode then eNew[5] := 0
  have hsz4 : s4.size = s.size := keys_insert_card_of_mem _ heIn
  let targetRow := Function.update curRow 5 (.scalar (if side then 1 else 0))
  have p5 : ∃ w9, (ifEq (rA12 M) (rNil M) (.skip (Regs M) 10) (seqList (rNil M) [
      rRead (rA12 M) 4 (rA9 M),
      ifEq (rA9 M) (rA5 M) (seqList (rNil M) [rConst 0 (rA9 M), rWrite (rA13 M) 5 (rA9 M)]) (.skip (Regs M) 10)
    ])).Runs s4 ⟨Function.update s.reg (rA9 M) w9, s.heap.insert eNew targetRow⟩ 8 s.size := by
    cases hbel : belowOpt with
    | none =>
      have heqN : s4.reg (rA12 M) = s4.reg (rNil M) := by simp [s4, hA12, hbel, hNil, optPtr]
      have hrowMatch : rowAfter1 = targetRow := by
        cases side with
        | false =>
          simp only [↓reduceIte, hbel] at hside
          rcases hside with h1 | ⟨_, _, he, _⟩
          · simp [rowAfter1, bTest1, h1, targetRow, row0]
          · cases he
        | true =>
          simp only [Bool.true_eq_false, ↓reduceIte] at hside
          simp [rowAfter1, bTest1, hside.1, targetRow, row1]
      refine ⟨w9_4, ?_⟩
      have hsEq : (⟨Function.update s.reg (rA9 M) w9_4, s.heap.insert eNew targetRow⟩ : Store (Regs M) 10) = s4 := by
        simp [s4, hrowMatch]
      rw [hsEq]
      exact (ifEq_true heqN (Routine.skip_runs s4)).mono (by omega) (by rw [hsz4]; simp)
    | some e =>
      have hneN : s4.reg (rA12 M) ≠ s4.reg (rNil M) := by simp [s4, hA12, hbel, hNil, optPtr]
      obtain ⟨eRow, hlkBelE⟩ := hlkBel e hbel
      have hlkBel4 : s4.heap.lookup e = some eRow := by
        simp [s4, Finmap.lookup_insert_of_ne _ (hneBelE e hbel), hlkBelE]
      have r1 := rRead_runs s4 (rA12 M) 4 (rA9 M) (by simp [s4, hA12, hbel, optPtr]) hlkBel4
      let s5 : Store (Regs M) 10 := ⟨Function.update s.reg (rA9 M) (eRow 4), s.heap.insert eNew rowAfter1⟩
      have hs5 : s4.put (rA9 M) (eRow 4) = s5 := by simp only [Store.put, s4, s5, Function.update_idem]
      rw [hs5] at r1
      have hsz5 : s5.size = s.size := hsz4
      by_cases h2 : eRow 4 = .ptr lNode
      · have hsideF : side = false := by
          cases side with
          | false => rfl
          | true =>
            simp only [Bool.true_eq_false, ↓reduceIte] at hside
            exact absurd h2 (hside.2 e eRow hbel hlkBelE)
        have htgt : targetRow = row0 := by simp [targetRow, hsideF, row0]
        have heq2 : s5.reg (rA9 M) = s5.reg (rA5 M) := by simp [s5, h2, hA5]
        have q1 := rConst_runs s5 0 (rA9 M)
        let st1 : Store (Regs M) 10 := ⟨Function.update s.reg (rA9 M) (.scalar 0), s.heap.insert eNew rowAfter1⟩
        have hq1 : s5.put (rA9 M) (.scalar 0) = st1 := by simp [Store.put, s5, st1]
        rw [hq1] at q1
        have q2 := rWrite_runs st1 (rA13 M) 5 (rA9 M) (by simp [st1, hA13]) (Finmap.lookup_insert _)
        have hupd : Function.update rowAfter1 5 (st1.reg (rA9 M)) = targetRow := by
          simp only [st1, Function.update_self, htgt, rowAfter1]
          split_ifs
          · exact hrow0_0
          · exact hrow0
        have hq2h : st1.heap.insert eNew (Function.update rowAfter1 5 (st1.reg (rA9 M))) = s.heap.insert eNew targetRow := by
          rw [hupd]; simp [st1]
        rw [hq2h] at q2
        have hszSt1 : st1.size = s.size := hsz4
        have qc := seqList_pair_le (rNil M) (q1.mono le_rfl (by rw [hsz5])) (q2.mono le_rfl (by rw [hszSt1]))
        have r2 : (ifEq (rA9 M) (rA5 M) (seqList (rNil M) [rConst 0 (rA9 M), rWrite (rA13 M) 5 (rA9 M)])
            (.skip (Regs M) 10)).Runs s5 ⟨st1.reg, s.heap.insert eNew targetRow⟩ (1 + 1 + 1 + 1) s.size :=
          (ifEq_true (Q := .skip (Regs M) 10) heq2 qc).mono le_rfl (by rw [hsz5]; simp)
        have rb := seqList_pair_le (rNil M) (r1.mono le_rfl (by rw [hsz4])) r2
        exact ⟨.scalar 0, (ifEq_false (P := .skip (Regs M) 10) hneN rb).mono (by omega) (by rw [hsz4]; simp)⟩
      · have hrowMatch : rowAfter1 = targetRow := by
          cases side with
          | false =>
            simp only [↓reduceIte] at hside
            rcases hside with h1 | ⟨e', eRow', he', hl', he4⟩
            · simp [rowAfter1, bTest1, h1, targetRow, row0]
            · rw [hbel] at he'; obtain rfl := Option.some.inj he'
              rw [hlkBelE] at hl'; obtain rfl := Option.some.inj hl'
              exact (h2 he4).elim
          | true =>
            simp only [Bool.true_eq_false, ↓reduceIte] at hside
            simp [rowAfter1, bTest1, hside.1, targetRow, row1]
        have hne2 : s5.reg (rA9 M) ≠ s5.reg (rA5 M) := by simp [s5, h2, hA5]
        have r2 : (ifEq (rA9 M) (rA5 M) (seqList (rNil M) [rConst 0 (rA9 M), rWrite (rA13 M) 5 (rA9 M)])
            (.skip (Regs M) 10)).Runs s5 s5 (0 + 1) s.size :=
          (ifEq_false (P := seqList (rNil M) [rConst 0 (rA9 M), rWrite (rA13 M) 5 (rA9 M)]) hne2 (Routine.skip_runs s5)).mono
            le_rfl (by rw [hsz5]; simp)
        have rb := seqList_pair_le (rNil M) (r1.mono le_rfl (by rw [hsz4])) r2
        refine ⟨eRow 4, ?_⟩
        have hsEq : (⟨Function.update s.reg (rA9 M) (eRow 4), s.heap.insert eNew targetRow⟩ : Store (Regs M) 10) = s5 := by
          simp [s5, hrowMatch]
        rw [hsEq]
        exact (ifEq_false (P := .skip (Regs M) 10) hneN rb).mono (by omega) (by rw [hsz4]; simp)
  obtain ⟨w9, p5'⟩ := p5
  have c : (classifySideCode M).Runs s ⟨Function.update s.reg (rA9 M) w9, s.heap.insert eNew targetRow⟩ _ s.size :=
    seqList_cons_le (rNil M) p1
    (seqList_cons_le (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
    (seqList_cons_le (rNil M) (p3.mono le_rfl (by rw [hsz2]))
    (seqList_pair_le (rNil M) p4 p5')))
  exact ⟨w9, c.mono (by omega) le_rfl⟩

/-- Links the last cell of a `ReportPacket10` (`rawRows`) onto an existing `Packet10` spine
(`tailRows`) by updating only `rawAddrs.getLast?` field `1` to `tailWord`! -/
theorem reportPacket10_link_tail {d : Directory} {loc : LocatorTable}
    {rawRows tailRows : Rows 10} {R tailPts : List Point} {rawAddrs tailAddrs : List ℕ} {tailWord : Word}
    (hrep : ReportPacket10 d rawRows loc (optPtr rawAddrs.head?) R rawAddrs)
    (hrawNd : rawAddrs.Nodup)
    (htail : Packet10 d tailRows tailWord tailPts tailAddrs)
    (hdis : rawRows.Disjoint tailRows) :
    let rawRows' := updField rawRows rawAddrs.getLast? 1 tailWord
    let newHead := if rawAddrs = [] then tailWord else optPtr rawAddrs.head?
    Packet10 d (rawRows' ∪ tailRows) newHead (R ++ tailPts) (rawAddrs ++ tailAddrs) := by
  dsimp only
  induction rawAddrs generalizing R rawRows with
  | nil =>
    cases R with
    | cons _ _ => exact hrep.elim
    | nil =>
      simp only [List.getLast?_nil, updField_none, ↓reduceIte, List.nil_append]
      have lift : ∀ {ps : List Point} {as_ : List ℕ} {w : Word},
          Packet10 d tailRows w ps as_ → (∀ a ∈ as_, a ∉ rawRows) →
          Packet10 d (rawRows ∪ tailRows) w ps as_ := by
        intro ps
        induction ps with
        | nil => intro as_ w hp _; cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
        | cons q qs ihp =>
          intro as_ w hp hn
          cases as_ with
          | nil => exact hp.elim
          | cons a rest =>
            obtain ⟨rfl, row, lk, r0, tl⟩ := hp
            exact ⟨rfl, row, (Finmap.lookup_union_right (hn a (.head _))).trans lk, r0,
              ihp tl (fun b hb => hn b (.tail _ hb))⟩
      exact lift htail (fun a ha m => hdis a m (Finmap.mem_keys.mp (packet10_to_spine htail |>.mem_keys a ha)))
  | cons a rest ih =>
    cases R with
    | nil => exact hrep.elim
    | cons q qs =>
      obtain ⟨_, row, lk, r0, _, tl⟩ := hrep
      obtain ⟨haNotR, hndR⟩ := List.nodup_cons.mp hrawNd
      have haInRaw : a ∈ rawRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lk)
      cases rest with
      | nil =>
        cases qs with
        | cons _ _ => exact tl.elim
        | nil =>
          simp only [List.getLast?_singleton, List.cons_ne_self, ↓reduceIte, List.head?_cons,
            List.cons_append, List.nil_append, optPtr]
          have haInUpd : a ∈ updField rawRows (some a) 1 tailWord :=
            Finmap.mem_keys.mp ((updField_keys ..).symm ▸ Finmap.mem_keys.mpr haInRaw)
          refine ⟨rfl, Function.update row 1 tailWord,
            (Finmap.lookup_union_left haInUpd).trans (updField_lookup_self 1 tailWord lk),
            by simp [r0], ?_⟩
          simp only [Function.update_self]
          have hdis' : (updField rawRows (some a) 1 tailWord).Disjoint tailRows := by
            rw [rows_disjoint_iff_keys, updField_keys, ← rows_disjoint_iff_keys]; exact hdis
          have lift : ∀ {ps : List Point} {as_ : List ℕ} {w : Word},
              Packet10 d tailRows w ps as_ → (∀ x ∈ as_, x ∉ updField rawRows (some a) 1 tailWord) →
              Packet10 d (updField rawRows (some a) 1 tailWord ∪ tailRows) w ps as_ := by
            intro ps
            induction ps with
            | nil => intro as_ w hp _; cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
            | cons p ps' ihp =>
              intro as_ w hp hn
              cases as_ with
              | nil => exact hp.elim
              | cons b bs =>
                obtain ⟨rfl, r_, l_, r0_, t_⟩ := hp
                exact ⟨rfl, r_, (Finmap.lookup_union_right (hn b (.head _))).trans l_, r0_,
                  ihp t_ (fun c hc => hn c (.tail _ hc))⟩
          exact lift htail (fun b hb m => hdis' b m (Finmap.mem_keys.mp (packet10_to_spine htail |>.mem_keys b hb)))
      | cons b bs =>
        cases qs with
        | nil => exact tl.elim
        | cons q2 qs2 =>
          have hgl : (a :: b :: bs).getLast? = (b :: bs).getLast? := by simp
          have hneGl : (b :: bs).getLast? ≠ some a := by
            rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil _ _)]
            intro eq; exact haNotR (Option.some.inj eq ▸ List.getLast_mem (List.cons_ne_nil _ _))
          have haInUpd : a ∈ updField rawRows (a :: b :: bs).getLast? 1 tailWord :=
            Finmap.mem_keys.mp ((updField_keys ..).symm ▸ Finmap.mem_keys.mpr haInRaw)
          have hlkA : (updField rawRows (a :: b :: bs).getLast? 1 tailWord ∪ tailRows).lookup a = some row := by
            rw [Finmap.lookup_union_left haInUpd, hgl, updField_lookup_ne 1 tailWord hneGl, lk]
          have hr1 : row 1 = optPtr (b :: bs).head? := tl.1
          have htail' := ih (by rwa [← hr1]) hndR hdis
          simp only [List.cons_ne_nil, ↓reduceIte] at htail'
          rw [hgl]
          refine ⟨rfl, row, hlkA, r0, ?_⟩
          rw [hr1]; exact htail'

/-- Splices a `ReportPacket10` (`rA1`) into fork `rA0`'s `LocEntry` DLL between `(rA2, rA3)`,
classifying left/right child side, pushing each new `LocEntry` onto `b[8]`, updating child
`above` pointers (`below[7] := eNew`), incrementing `rA0[1]`, and linking `lastRaw[1] := rA4`
(returning `newPend` in `rA4`). Preserves `cReg M 0..9`! -/
def spliceReportCode (M : PhysMerger) : Routine (Regs M) 10 :=
  seqList (rNil M) [
    rRead (rA0 M) 3 (rA5 M),
    rCopy (rA1 M) (rA6 M),
    rClear (rA7 M),
    rClear (rA8 M),
    rClear (rA10 M),
    repeatWhileNeq (rA6 M) (rNil M) (rNil M) (seqList (rNil M) [
      rRead (rA6 M) 0 (rA11 M),
      rRead (rA11 M) 8 (rA12 M),
      rAlloc (rA13 M),
      rWrite (rA13 M) 0 (rA11 M),
      ifEq (rA8 M) (rNil M) (rWrite (rA13 M) 2 (rA2 M)) (rWrite (rA13 M) 2 (rA8 M)),
      rRead (rA6 M) 3 (rA9 M),
      rWrite (rA13 M) 3 (rA9 M),
      rWrite (rA13 M) 4 (rA0 M),
      classifySideCode M,
      rWrite (rA13 M) 6 (rA12 M),
      ifEq (rA12 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA12 M) 7 (rA13 M)),
      rWrite (rA11 M) 8 (rA13 M),
      ifEq (rA8 M) (rNil M) (rCopy (rA13 M) (rA7 M)) (rWrite (rA8 M) 1 (rA13 M)),
      rCopy (rA13 M) (rA8 M),
      rRead (rA0 M) 1 (rA9 M),
      rConst 1 (rA12 M),
      rArith .add (rA9 M) (rA12 M) (rA9 M),
      rWrite (rA0 M) 1 (rA9 M),
      rCopy (rA6 M) (rA10 M),
      rRead (rA6 M) 1 (rA6 M)
    ]),
    spliceDllEndCode M 2 (rA0 M) (rA2 M) (rA3 M) (rA7 M) (rA8 M),
    ifEq (rA10 M) (rNil M) (.skip (Regs M) 10) (seqList (rNil M) [
      rWrite (rA10 M) 1 (rA4 M),
      rCopy (rA1 M) (rA4 M)
    ])
  ]

theorem spliceReport_runs (M : PhysMerger) {fl fr : Form} {l r : TNode M}
    {lNode rNode forkNode : ℕ}
    {abL abR topL topR above : ℕ → Option ℕ} {leafL leafR : ℕ → Option (ℕ × ℕ)}
    {headL headR headAB : Option ℕ}
    {lh rh entryRows baseRows rawRows frame : Rows 10}
    {forkRow : Fin 10 → Word} {loc : LocatorTable}
    {A B : List (ℕ × Point)} {R : List Point} {rawAddrs : List ℕ} {tailWord : Word}
    (hvL : l.Valid M) (hvR : r.Valid M)
    (hdisA : Disjoint l.addrs r.addrs) (hdisV : Disjoint (vertexFinset l.pts) (vertexFinset r.pts))
    (hL : TreeRep M fl l lNode abL topL leafL headL lh)
    (hR : TreeRep M fr r rNode abR topR leafR headR rh)
    (hsubR : ∀ q ∈ R, q ∈ UpperChain (l.pts ∪ r.pts))
    (hR_nd : R.Nodup)
    (hAbR : ∀ q ∈ R, above ((TNode.forkDir l r).base q) = none)
    (hBaseR : ∀ q ∈ R,
      let b := (TNode.forkDir l r).base q
      let leafB := if b ∈ l.addrs then leafL b else leafR b
      let topB := if b ∈ l.addrs then topL b else topR b
      ∃ row, baseRows.lookup b = some row ∧
        row 6 = optPtr (leafB.map Prod.fst) ∧
        row 8 = optPtr topB)
    (hDllAB : DLL (fun q n p =>
        let b := (TNode.forkDir l r).base q
        let side := decide (q ∈ vertexFinset r.pts)
        let below := if side then topR b else topL b
        locEntryRow b n p (loc.locate q) forkNode side below (above b))
      entryRows none headAB (A ++ B))
    (hfNotE : forkNode ∉ entryRows)
    (hf1 : forkRow 1 = .scalar ((A ++ B).length : ℝ))
    (hf2 : forkRow 2 = optPtr headAB)
    (hf3 : forkRow 3 = .ptr lNode)
    (hraw : ReportPacket10 (TNode.forkDir l r) rawRows loc (optPtr rawAddrs.head?) R rawAddrs)
    (hdisLR : lh.Disjoint rh)
    (hdisEL : (entryRows.insert forkNode forkRow).Disjoint lh)
    (hdisER : (entryRows.insert forkNode forkRow).Disjoint rh)
    (hdisEB : (entryRows.insert forkNode forkRow).Disjoint baseRows)
    (hdisEO : (entryRows.insert forkNode forkRow).Disjoint rawRows)
    (hdisEF : (entryRows.insert forkNode forkRow).Disjoint frame)
    (hdisLB : lh.Disjoint baseRows) (hdisLO : lh.Disjoint rawRows) (hdisLF : lh.Disjoint frame)
    (hdisRB : rh.Disjoint baseRows) (hdisRO : rh.Disjoint rawRows) (hdisRF : rh.Disjoint frame)
    (hdisBO : baseRows.Disjoint rawRows) (hdisBF : baseRows.Disjoint frame) (hdisOF : rawRows.Disjoint frame)
    {s : Store (Regs M) 10}
    (hheap : s.heap = entryRows.insert forkNode forkRow ∪ (lh ∪ rh) ∪ baseRows ∪ rawRows ∪ frame)
    (hA0 : s.reg (rA0 M) = .ptr forkNode)
    (hA1 : s.reg (rA1 M) = optPtr rawAddrs.head?)
    (hA2 : s.reg (rA2 M) = optPtr (A.getLast?.map Prod.fst))
    (hA3 : s.reg (rA3 M) = optPtr (B.head?.map Prod.fst))
    (hA4 : s.reg (rA4 M) = tailWord)
    (hNil : s.reg (rNil M) = .nil) :
    ∃ (t : Store (Regs M) 10) (entryRows' lh' rh' baseRows' : Rows 10) (segList : List (ℕ × Point))
        (abL' abR' : ℕ → Option ℕ),
      let head' := (A ++ segList ++ B).head?.map Prod.fst
      let forkRow' := Function.update (Function.update forkRow 1 (.scalar ((A ++ segList ++ B).length : ℝ))) 2 (optPtr head')
      let rawRows' := updField rawRows rawAddrs.getLast? 1 tailWord
      (spliceReportCode M).Runs s t (65 * R.length + 35) (s.size + R.length) ∧
      t.heap = entryRows'.insert forkNode forkRow' ∪ (lh' ∪ rh') ∪ baseRows' ∪ rawRows' ∪ frame ∧
      forkNode ∉ entryRows' ∧
      lh'.keys = lh.keys ∧ rh'.keys = rh.keys ∧ baseRows'.keys = baseRows.keys ∧
      (entryRows'.insert forkNode forkRow').Disjoint lh' ∧
      (entryRows'.insert forkNode forkRow').Disjoint rh' ∧
      (entryRows'.insert forkNode forkRow').Disjoint baseRows' ∧
      (entryRows'.insert forkNode forkRow').Disjoint rawRows' ∧
      (entryRows'.insert forkNode forkRow').Disjoint frame ∧
      segList.map Prod.snd = R ∧
      DLL (fun q n p =>
          let b := (TNode.forkDir l r).base q
          let side := decide (q ∈ vertexFinset r.pts)
          let below := if side then topR b else topL b
          locEntryRow b n p (loc.locate q) forkNode side below (above b))
        entryRows' none head' (A ++ segList ++ B) ∧
      TreeRep M fl l lNode abL' topL leafL headL lh' ∧
      TreeRep M fr r rNode abR' topR leafR headR rh' ∧
      (∀ b, abL' b = match segList.find? (fun eq_ => (TNode.forkDir l r).base eq_.2 == b) with
        | some eq_ => if b ∈ l.addrs then some eq_.1 else abL b
        | none => abL b) ∧
      (∀ b, abR' b = match segList.find? (fun eq_ => (TNode.forkDir l r).base eq_.2 == b) with
        | some eq_ => if b ∈ r.addrs then some eq_.1 else abR b
        | none => abR b) ∧
      (∀ b, b ∉ R.map (TNode.forkDir l r).base → baseRows'.lookup b = baseRows.lookup b) ∧
      (∀ e q, (e, q) ∈ segList → ∀ row, baseRows.lookup ((TNode.forkDir l r).base q) = some row →
        baseRows'.lookup ((TNode.forkDir l r).base q) = some (Function.update row 8 (.ptr e))) ∧
      t.reg (rA4 M) = (if rawAddrs = [] then tailWord else optPtr rawAddrs.head?) ∧
      PreservesEngine s t := by
  let fd := TNode.forkDir l r
  let mkE : Point → Option ℕ → Option ℕ → Fin 10 → Word := fun q n p =>
    let b := fd.base q
    let side := decide (q ∈ vertexFinset r.pts)
    let below := if side then topR b else topL b
    locEntryRow b n p (loc.locate q) forkNode side below (above b)
  have hupd1 : ∀ q n n' p, Function.update (mkE q n p) 1 (optPtr n') = mkE q n' p := fun q n n' p => by
    funext k; fin_cases k <;> simp [mkE, locEntryRow, mkRow]
  have hupd2 : ∀ q n p p', Function.update (mkE q n p) 2 (optPtr p') = mkE q n p' := fun q n p p' => by
    funext k; fin_cases k <;> simp [mkE, locEntryRow, mkRow]
  let cPrev := A.getLast?.map Prod.fst
  let cNext := B.head?.map Prod.fst
  have hlkF : s.heap.lookup forkNode = some forkRow := by
    rw [hheap,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))),
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
      Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  -- Steps 1–5: init loop registers
  have p1 := rRead_runs s (rA0 M) 3 (rA5 M) hA0 hlkF
  let s1 := s.put (rA5 M) (.ptr lNode)
  have hp1 : s.put (rA5 M) (forkRow 3) = s1 := by simp [s1, hf3]
  rw [hp1] at p1
  have p2 := rCopy_runs s1 (rA1 M) (rA6 M); let s2 := s1.put (rA6 M) (optPtr rawAddrs.head?)
  have hp2 : s1.put (rA6 M) (s1.reg (rA1 M)) = s2 := by simp [s2, s1, Store.put, hA1]
  rw [hp2] at p2
  have p3 := rClear_runs s2 (rA7 M); let s3 := s2.put (rA7 M) .nil
  have p4 := rClear_runs s3 (rA8 M); let s4 := s3.put (rA8 M) .nil
  have p5 := rClear_runs s4 (rA10 M); let s5 := s4.put (rA10 M) .nil
  -- Loop body & bigFr
  let loopBody : Routine (Regs M) 10 := seqList (rNil M) [
    rRead (rA6 M) 0 (rA11 M), rRead (rA11 M) 8 (rA12 M), rAlloc (rA13 M),
    rWrite (rA13 M) 0 (rA11 M),
    ifEq (rA8 M) (rNil M) (rWrite (rA13 M) 2 (rA2 M)) (rWrite (rA13 M) 2 (rA8 M)),
    rRead (rA6 M) 3 (rA9 M), rWrite (rA13 M) 3 (rA9 M), rWrite (rA13 M) 4 (rA0 M),
    classifySideCode M,
    rWrite (rA13 M) 6 (rA12 M),
    ifEq (rA12 M) (rNil M) (.skip (Regs M) 10) (rWrite (rA12 M) 7 (rA13 M)),
    rWrite (rA11 M) 8 (rA13 M),
    ifEq (rA8 M) (rNil M) (rCopy (rA13 M) (rA7 M)) (rWrite (rA8 M) 1 (rA13 M)),
    rCopy (rA13 M) (rA8 M),
    rRead (rA0 M) 1 (rA9 M), rConst 1 (rA12 M),
    rArith .add (rA9 M) (rA12 M) (rA9 M), rWrite (rA0 M) 1 (rA9 M),
    rCopy (rA6 M) (rA10 M), rRead (rA6 M) 1 (rA6 M)]
  let loop := repeatWhileNeq (rA6 M) (rNil M) (rNil M) loopBody
  let bigFr : Rows 10 := entryRows ∪ rawRows ∪ frame
  have hfNotBig : forkNode ∉ bigFr := fun m => (Finmap.mem_union.mp m).elim
    (fun m2 => (Finmap.mem_union.mp m2).elim hfNotE (fun mo => hdisEO forkNode (Finmap.mem_insert.mpr (.inl rfl)) mo))
    (fun mf => hdisEF forkNode (Finmap.mem_insert.mpr (.inl rfl)) mf)
  have hfNotLR : forkNode ∉ lh ∪ rh := fun m => (Finmap.mem_union.mp m).elim
    (fun ml => hdisEL forkNode (Finmap.mem_insert.mpr (.inl rfl)) ml)
    (fun mr => hdisER forkNode (Finmap.mem_insert.mpr (.inl rfl)) mr)
  have hfNotB : forkNode ∉ baseRows := fun m => hdisEB forkNode (Finmap.mem_insert.mpr (.inl rfl)) m
  have hdisLBig : lh.Disjoint bigFr := fun k hk m => (Finmap.mem_union.mp m).elim
    (fun m2 => (Finmap.mem_union.mp m2).elim (fun me => hdisEL k (Finmap.mem_insert.mpr (.inr me)) hk) (fun mo => hdisLO k hk mo))
    (fun mf => hdisLF k hk mf)
  have hdisRBig : rh.Disjoint bigFr := fun k hk m => (Finmap.mem_union.mp m).elim
    (fun m2 => (Finmap.mem_union.mp m2).elim (fun me => hdisER k (Finmap.mem_insert.mpr (.inr me)) hk) (fun mo => hdisRO k hk mo))
    (fun mf => hdisRF k hk mf)
  have hdisBBig : baseRows.Disjoint bigFr := fun k hk m => (Finmap.mem_union.mp m).elim
    (fun m2 => (Finmap.mem_union.mp m2).elim (fun me => hdisEB k (Finmap.mem_insert.mpr (.inr me)) hk) (fun mo => hdisBO k hk mo))
    (fun mf => hdisBF k hk mf)
  -- Helper: injectivity of `fd.base` on `UpperChain (l.pts ∪ r.pts)`
  have hfdInj : ∀ q1 q2, q1 ∈ UpperChain (l.pts ∪ r.pts) → q2 ∈ UpperChain (l.pts ∪ r.pts) →
      fd.base q1 = fd.base q2 → q1 = q2 := by
    intro q1 q2 h1 h2 eq
    have hv1 : q1 ∈ vertexFinset l.pts ∪ vertexFinset r.pts :=
      vertices_union_subset l.pts r.pts (mem_vertexFinset.mpr (mem_upperChain.mp h1))
    have hv2 : q2 ∈ vertexFinset l.pts ∪ vertexFinset r.pts :=
      vertices_union_subset l.pts r.pts (mem_vertexFinset.mpr (mem_upperChain.mp h2))
    exact TNode.Valid.forkDir_injOn hvL hvR hdisA (Finset.mem_coe.mpr hv1) (Finset.mem_coe.mpr hv2) eq
  -- Loop induction
  have hloop : ∀ (remA : List ℕ) (remP : List Point) (seg : List (ℕ × Point))
      (segHead lastRawOpt : Option ℕ)
      (abL0 abR0 : ℕ → Option ℕ)
      (segH lh0 rh0 bR : Rows 10) (st : Store (Regs M) 10),
      ReportPacket10 fd rawRows loc (optPtr remA.head?) remP remA →
      remP.Nodup → (∀ q ∈ remP, q ∈ UpperChain (l.pts ∪ r.pts)) →
      (∀ q ∈ remP, above (fd.base q) = none) →
      (∀ q ∈ remP,
        let b := fd.base q
        let leafB := if b ∈ l.addrs then leafL b else leafR b
        let topB := if b ∈ l.addrs then topL b else topR b
        ∃ row, bR.lookup b = some row ∧ row 6 = optPtr (leafB.map Prod.fst) ∧ row 8 = optPtr topB) →
      DLL mkE segH cPrev segHead seg →
      TreeRep M fl l lNode abL0 topL leafL headL lh0 →
      TreeRep M fr r rNode abR0 topR leafR headR rh0 →
      lh0.keys = lh.keys → rh0.keys = rh.keys → bR.keys = baseRows.keys →
      forkNode ∉ segH →
      (segH.insert forkNode (Function.update forkRow 1 (.scalar (((A ++ B).length + seg.length : ℕ) : ℝ)))).Disjoint (lh0 ∪ rh0) →
      (segH.insert forkNode (Function.update forkRow 1 (.scalar (((A ++ B).length + seg.length : ℕ) : ℝ)))).Disjoint bR →
      (segH.insert forkNode (Function.update forkRow 1 (.scalar (((A ++ B).length + seg.length : ℕ) : ℝ)))).Disjoint bigFr →
      st.heap = segH.insert forkNode (Function.update forkRow 1 (.scalar (((A ++ B).length + seg.length : ℕ) : ℝ))) ∪ (lh0 ∪ rh0) ∪ bR ∪ bigFr →
      st.reg (rA0 M) = .ptr forkNode →
      st.reg (rA1 M) = optPtr rawAddrs.head? →
      st.reg (rA2 M) = optPtr cPrev →
      st.reg (rA3 M) = optPtr cNext →
      st.reg (rA4 M) = tailWord →
      st.reg (rA5 M) = .ptr lNode →
      st.reg (rA6 M) = optPtr remA.head? →
      st.reg (rA7 M) = optPtr segHead →
      st.reg (rA8 M) = optPtr (seg.getLast?.map Prod.fst) →
      st.reg (rA10 M) = optPtr lastRawOpt →
      st.reg (rNil M) = .nil →
      ∃ (t : Store (Regs M) 10) (segH' lh' rh' bR' : Rows 10) (addList : List (ℕ × Point))
          (headOut : Option ℕ) (abL' abR' : ℕ → Option ℕ),
        let finalFRow := Function.update forkRow 1 (.scalar (((A ++ B).length + (seg.length + remP.length) : ℕ) : ℝ))
        loop.Runs st t (65 * remP.length + 1) (st.size + remP.length) ∧
        t.heap = segH'.insert forkNode finalFRow ∪ (lh' ∪ rh') ∪ bR' ∪ bigFr ∧
        forkNode ∉ segH' ∧
        lh'.keys = lh.keys ∧ rh'.keys = rh.keys ∧ bR'.keys = baseRows.keys ∧
        (segH'.insert forkNode finalFRow).Disjoint (lh' ∪ rh') ∧
        (segH'.insert forkNode finalFRow).Disjoint bR' ∧
        (segH'.insert forkNode finalFRow).Disjoint bigFr ∧
        addList.map Prod.snd = remP ∧
        DLL mkE segH' cPrev headOut (seg ++ addList) ∧
        TreeRep M fl l lNode abL' topL leafL headL lh' ∧
        TreeRep M fr r rNode abR' topR leafR headR rh' ∧
        (∀ b, abL' b = match addList.find? (fun eq_ => fd.base eq_.2 == b) with
          | some eq_ => if b ∈ l.addrs then some eq_.1 else abL0 b
          | none => abL0 b) ∧
        (∀ b, abR' b = match addList.find? (fun eq_ => fd.base eq_.2 == b) with
          | some eq_ => if b ∈ r.addrs then some eq_.1 else abR0 b
          | none => abR0 b) ∧
        (∀ b, b ∉ remP.map fd.base → bR'.lookup b = bR.lookup b) ∧
        (∀ e q, (e, q) ∈ addList → ∀ row, bR.lookup (fd.base q) = some row →
          bR'.lookup (fd.base q) = some (Function.update row 8 (.ptr e))) ∧
        t.reg (rA0 M) = .ptr forkNode ∧ t.reg (rA1 M) = optPtr rawAddrs.head? ∧
        t.reg (rA2 M) = optPtr cPrev ∧ t.reg (rA3 M) = optPtr cNext ∧
        t.reg (rA4 M) = tailWord ∧
        t.reg (rA7 M) = optPtr headOut ∧
        t.reg (rA8 M) = optPtr ((seg ++ addList).getLast?.map Prod.fst) ∧
        t.reg (rA10 M) = optPtr (remA.getLast?.or lastRawOpt) ∧
        PreservesEngine st t := by
    intro remA
    induction remA with
    | nil =>
      intro remP seg segHead lastRawOpt abL0 abR0 segH lh0 rh0 bR st hrep _ _ _ _
        hd hL0 hR0 hkL hkR hkB hfS dSLR dSB dSF hh h0 h1 h2 h3 h4 _ h6 h7 h8 h10 hN
      cases remP with
      | cons _ _ => exact hrep.elim
      | nil =>
        exact ⟨st, segH, lh0, rh0, bR, [], segHead, abL0, abR0,
          whileNeq_done (by rw [h6, hN]; rfl),
          by simpa using hh, hfS, hkL, hkR, hkB, by simpa using dSLR, by simpa using dSB, by simpa using dSF,
          rfl, by simpa using hd, hL0, hR0, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
          (fun _ _ h => by cases h), h0, h1, h2, h3, h4, h7, by simpa using h8, by simpa using h10,
          PreservesEngine.refl st⟩
    | cons ra rrest ih =>
      intro remP seg segHead lastRawOpt abL0 abR0 segH lh0 rh0 bR st hrep hndP hsubP habP hbaseP
        hd hL0 hR0 hkL hkR hkB hfS dSLR dSB dSF hh h0 h1 h2 h3 h4 h5 h6 h7 h8 h10 hN
      cases remP with
      | nil => exact hrep.elim
      | cons q qrest =>
        let curFRow := Function.update forkRow 1 (.scalar (((A ++ B).length + seg.length : ℕ) : ℝ))
        obtain ⟨hqNotR, hndPrest⟩ := List.nodup_cons.mp hndP
        obtain ⟨_, rRow, hlkRaw, hr0, hr3, htailRep⟩ := hrep
        have hnextRaw : rRow 1 = optPtr rrest.head? := by
          cases qrest with
          | nil => cases rrest with | nil => exact htailRep | cons _ _ => exact htailRep.elim
          | cons _ _ => cases rrest with | nil => exact htailRep.elim | cons _ _ => exact htailRep.1
        have hdisL0R0 : lh0.Disjoint rh0 := by rw [rows_disjoint_iff_keys, hkL, hkR, ← rows_disjoint_iff_keys]; exact hdisLR
        have hdisLR0B : (lh0 ∪ rh0).Disjoint bR := by
          rw [rows_disjoint_iff_keys, Finmap.keys_union, hkL, hkR, hkB, ← Finmap.keys_union, ← rows_disjoint_iff_keys]
          exact rows_disjoint_union_left.mpr ⟨hdisLB, hdisRB⟩
        have hdisLR0Big : (lh0 ∪ rh0).Disjoint bigFr := by
          rw [rows_disjoint_iff_keys, Finmap.keys_union, hkL, hkR, ← Finmap.keys_union, ← rows_disjoint_iff_keys]
          exact rows_disjoint_union_left.mpr ⟨hdisLBig, hdisRBig⟩
        have hdisB0Big : bR.Disjoint bigFr := by rw [rows_disjoint_iff_keys, hkB, ← rows_disjoint_iff_keys]; exact hdisBBig
        -- Lookup ra in st.heap
        have hraInRaw : ra ∈ rawRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkRaw)
        have hraNotE : ra ∉ entryRows := fun m => hdisEO ra (Finmap.mem_insert.mpr (.inr m)) hraInRaw
        have hraInBig : ra ∈ bigFr := Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hraInRaw)))
        have hraNotPre : ra ∉ segH.insert forkNode curFRow ∪ (lh0 ∪ rh0) ∪ bR := fun m =>
          (Finmap.mem_union.mp m).elim
            (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => dSF ra m3 hraInBig) (fun m3 => hdisLR0Big ra m3 hraInBig))
            (fun m2 => hdisB0Big ra m2 hraInBig)
        have hlkRaS : st.heap.lookup ra = some rRow := by
          rw [hh, Finmap.lookup_union_right hraNotPre,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hraInRaw)),
            Finmap.lookup_union_right hraNotE, hlkRaw]
        -- Point `q` properties
        have hqU : q ∈ UpperChain (l.pts ∪ r.pts) := hsubP q (.head _)
        let b := fd.base q
        let side := decide (q ∈ vertexFinset r.pts)
        let belowOpt := if side then topR b else topL b
        have hqV : q ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hqU)
        have hsideEquiv : side = false ↔ q ∈ vertexFinset l.pts := by
          simp only [side, decide_eq_false_iff_not]
          exact ⟨fun hnr => (Finset.mem_union.mp (vertices_union_subset l.pts r.pts hqV)).resolve_right hnr,
            fun hl => Finset.disjoint_left.mp hdisV hl⟩
        have hbMemEq : (b ∈ l.addrs) ↔ (side = false) := by
          constructor
          · intro hbl
            by_contra hne
            have hsT : side = true := Bool.eq_true_of_not_eq_false hne
            have hqr : q ∈ vertexFinset r.pts := of_decide_eq_true hsT
            have hqlF : q ∉ vertexFinset l.pts := Finset.disjoint_right.mp hdisV hqr
            have hbEq : b = r.handleOf q := by dsimp only [b, fd, TNode.forkDir]; simp only [hqlF, ↓reduceIte]
            have hbr : b ∈ r.addrs := hbEq ▸ mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqr)))
            exact Finset.disjoint_left.mp hdisA hbl hbr
          · intro hsF
            have hql : q ∈ vertexFinset l.pts := hsideEquiv.mp hsF
            have hbEq : b = l.handleOf q := by dsimp only [b, fd, TNode.forkDir]; simp only [hql, ↓reduceIte]
            exact hbEq ▸ mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hql)))
        have htopEq : (if b ∈ l.addrs then topL b else topR b) = belowOpt := by
          dsimp only [belowOpt]; cases hs : side with
          | false => simp [hbMemEq.mpr hs]
          | true => have hnotL : b ∉ l.addrs := fun m => Bool.false_ne_true ((hbMemEq.mp m).symm.trans hs); simp [hnotL]
        obtain ⟨bRow, hlkB, hb6, hb8⟩ := hbaseP q (.head _)
        rw [htopEq] at hb8
        have hbInB : b ∈ bR := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlkB)
        have hbNotS : b ∉ segH.insert forkNode curFRow := fun m => dSB b m hbInB
        have hbNotLR : b ∉ lh0 ∪ rh0 := fun m => hdisLR0B b m hbInB
        have hbNotBig : b ∉ bigFr := fun m => hdisB0Big b hbInB m
        have hlkBS : st.heap.lookup b = some bRow := by
          rw [hh, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hbNotS hbNotLR), hlkB]
        -- Steps 1–2: read b, read below
        have st_1 := rRead_runs st (rA6 M) 0 (rA11 M) (by simpa [optPtr] using h6) hlkRaS
        let st1 := st.put (rA11 M) (.ptr b)
        have hst1 : st.put (rA11 M) (rRow 0) = st1 := by simp [st1, hr0, b]
        rw [hst1] at st_1
        have st_2 := rRead_runs st1 (rA11 M) 8 (rA12 M) (by simp [st1, Store.put]) hlkBS
        let st2 := st1.put (rA12 M) (optPtr belowOpt)
        have hst2 : st1.put (rA12 M) (bRow 8) = st2 := by simp [st2, hb8]
        rw [hst2] at st_2
        -- Step 3: alloc eNew
        let eNew := st2.heap.keys.sup Nat.succ
        have heFresh : eNew ∉ st.heap.keys := fresh_notMem st.heap
        have heNotS : eNew ∉ segH := fun m => heFresh (by rw [hh]; simp [Finmap.keys_union, keys_insert_eq, Finmap.mem_keys.mpr m])
        have heNeF : eNew ≠ forkNode := fun eq => heFresh (by rw [hh, eq]; simp [Finmap.keys_union, keys_insert_eq])
        have heNotS1 : eNew ∉ segH.insert forkNode curFRow := fun m => (Finmap.mem_insert.mp m).elim heNeF heNotS
        have heNotL : eNew ∉ lh0 := fun m => heFresh (by rw [hh]; simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
        have heNotR : eNew ∉ rh0 := fun m => heFresh (by rw [hh]; simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
        have heNotLR : eNew ∉ lh0 ∪ rh0 := fun m => (Finmap.mem_union.mp m).elim heNotL heNotR
        have heNotB : eNew ∉ bR := fun m => heFresh (by rw [hh]; simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
        have heNotBig : eNew ∉ bigFr := fun m => heFresh (by rw [hh]; simp [Finmap.keys_union, Finmap.mem_keys.mpr m])
        have st_3 := rAlloc_runs st2 (rA13 M)
        let st3 : Store (Regs M) 10 := ⟨Function.update st2.reg (rA13 M) (.ptr eNew), st2.heap.insert eNew (fun _ => .nil)⟩
        have hsz3 : st3.size = st.size + 1 := by
          simp only [Store.size, st3, st2, st1, Store.put]; rw [keys_insert_card_of_notMem _ heFresh]
        -- Steps 4–8: fill eNew[0], eNew[2], eNew[3], eNew[4]
        let prevCell := (seg.getLast?.map Prod.fst).or cPrev
        let er0 := Function.update (fun _ : Fin 10 => Word.nil) 0 (.ptr b)
        let er1 := Function.update er0 2 (optPtr prevCell)
        let er2 := Function.update er1 3 (.ptr (loc.locate q))
        let er3 := Function.update er2 4 (.ptr forkNode)
        have st_4 := rWrite_runs st3 (rA13 M) 0 (rA11 M) (by simp [st3]) (Finmap.lookup_insert _)
        have hst4h : st3.heap.insert eNew (Function.update (fun _ => .nil) 0 (st3.reg (rA11 M))) = st.heap.insert eNew er0 := by
          simp [st3, st2, st1, Store.put, er0]
        rw [hst4h] at st_4
        let st4 : Store (Regs M) 10 := ⟨st3.reg, st.heap.insert eNew er0⟩
        have hsz4 : st4.size = st.size + 1 := by simp only [Store.size, st4]; rw [keys_insert_card_of_notMem _ heFresh]
        have st_5 : (ifEq (rA8 M) (rNil M) (rWrite (rA13 M) 2 (rA2 M)) (rWrite (rA13 M) 2 (rA8 M))).Runs st4
            ⟨st3.reg, st.heap.insert eNew er1⟩ 2 (st.size + 1) := by
          cases hgl : seg.getLast?.map Prod.fst with
          | none =>
            have heqN : st4.reg (rA8 M) = st4.reg (rNil M) := by simp [st4, st3, st2, st1, Store.put, h8, hgl, hN, optPtr]
            have w := rWrite_runs st4 (rA13 M) 2 (rA2 M) (by simp [st4, st3]) (Finmap.lookup_insert _)
            have hw : st4.heap.insert eNew (Function.update er0 2 (st4.reg (rA2 M))) = st.heap.insert eNew er1 := by
              have hr2 : st4.reg (rA2 M) = optPtr cPrev := by simp [st4, st3, st2, st1, Store.put, h2]
              rw [hr2]; simp [st4, er1, prevCell, hgl]
            rw [hw] at w
            exact (ifEq_true heqN w).mono (by omega) (by rw [hsz4]; simp)
          | some sl =>
            have hneN : st4.reg (rA8 M) ≠ st4.reg (rNil M) := by simp [st4, st3, st2, st1, Store.put, h8, hgl, hN, optPtr]
            have w := rWrite_runs st4 (rA13 M) 2 (rA8 M) (by simp [st4, st3]) (Finmap.lookup_insert _)
            have hw : st4.heap.insert eNew (Function.update er0 2 (st4.reg (rA8 M))) = st.heap.insert eNew er1 := by
              have hr8 : st4.reg (rA8 M) = .ptr sl := by simp [st4, st3, st2, st1, Store.put, h8, hgl, optPtr]
              rw [hr8]; simp [st4, er1, prevCell, hgl, optPtr]
            rw [hw] at w
            exact (ifEq_false hneN w).mono (by omega) (by rw [hsz4]; simp)
        let st5 : Store (Regs M) 10 := ⟨st3.reg, st.heap.insert eNew er1⟩
        have hsz5 : st5.size = st.size + 1 := by simp only [Store.size, st5]; rw [keys_insert_card_of_notMem _ heFresh]
        have hneRaE : ra ≠ eNew := fun eq => heNotBig (eq ▸ hraInBig)
        have hlkRa5 : st5.heap.lookup ra = some rRow := by simp [st5, Finmap.lookup_insert_of_ne _ hneRaE, hlkRaS]
        have st_6 := rRead_runs st5 (rA6 M) 3 (rA9 M) (by simp [st5, st3, st2, st1, Store.put, h6, optPtr]) hlkRa5
        let st6 := st5.put (rA9 M) (.ptr (loc.locate q))
        have hst6 : st5.put (rA9 M) (rRow 3) = st6 := by simp [st6, hr3]
        rw [hst6] at st_6
        have st_7 := rWrite_runs st6 (rA13 M) 3 (rA9 M) (by simp [st6, st5, st3, Store.put]) (Finmap.lookup_insert _)
        have hst7h : st6.heap.insert eNew (Function.update er1 3 (st6.reg (rA9 M))) = st.heap.insert eNew er2 := by
          simp [st6, st5, Store.put, er2]
        rw [hst7h] at st_7
        let st7 : Store (Regs M) 10 := ⟨st6.reg, st.heap.insert eNew er2⟩
        have hsz7 : st7.size = st.size + 1 := by simp only [Store.size, st7]; rw [keys_insert_card_of_notMem _ heFresh]
        have st_8 := rWrite_runs st7 (rA13 M) 4 (rA0 M) (by simp [st7, st6, st5, st3, Store.put]) (Finmap.lookup_insert _)
        have hst8h : st7.heap.insert eNew (Function.update er2 4 (st7.reg (rA0 M))) = st.heap.insert eNew er3 := by
          have hr0_ : st7.reg (rA0 M) = .ptr forkNode := by simp [st7, st6, st5, st3, st2, st1, Store.put, h0]
          rw [hr0_]; simp [st7, er3]
        rw [hst8h] at st_8
        let st8 : Store (Regs M) 10 := ⟨st6.reg, st.heap.insert eNew er3⟩
        have hsz8 : st8.size = st.size + 1 := by simp only [Store.size, st8]; rw [keys_insert_card_of_notMem _ heFresh]
        -- Step 9: classifySideCode M
        have hbelMemLR : ∀ e, belowOpt = some e → e ∈ lh0 ∪ rh0 := by
          intro e he
          dsimp only [belowOpt] at he
          cases hs : side with
          | false =>
            simp only [hs, Bool.false_eq_true, ↓reduceIte] at he
            exact Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (hL0.topIn_mem b e he)))
          | true =>
            simp only [hs, ↓reduceIte] at he
            exact Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hR0.topIn_mem b e he)))
        have hlkBelEq : ∀ e, belowOpt = some e → st8.heap.lookup e = (lh0 ∪ rh0).lookup e := by
          intro e he
          have heLR : e ∈ lh0 ∪ rh0 := hbelMemLR e he
          have hneE : e ≠ eNew := fun eq => heNotLR (eq ▸ heLR)
          have hnS : e ∉ segH.insert forkNode curFRow := fun m => dSLR e m heLR
          simp only [st8, Finmap.lookup_insert_of_ne _ hneE, hh]
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr heLR)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr heLR)),
            Finmap.lookup_union_right hnS]
        have hsc := TreeRep.side_classify hdisA hdisL0R0 hL0 hR0 hqU
        have hsideCond : if side = false then
            (bRow 6 = .ptr lNode ∨ ∃ e eRow, belowOpt = some e ∧ st8.heap.lookup e = some eRow ∧ eRow 4 = .ptr lNode)
            else (bRow 6 ≠ .ptr lNode ∧ ∀ e eRow, belowOpt = some e → st8.heap.lookup e = some eRow → eRow 4 ≠ .ptr lNode) := by
          dsimp only at hsc
          have hfdEq : (if q ∈ vertexFinset l.pts then l.handleOf q else r.handleOf q) = b := rfl
          rw [hfdEq, htopEq] at hsc
          cases hs : side with
          | false =>
            have hql : q ∈ vertexFinset l.pts := hsideEquiv.mp hs
            simp only [hql, ↓reduceIte] at hsc ⊢
            rcases hsc with hlf | ⟨e, eRow, htop, hlk, hr4⟩
            · left
              cases hlm : (if b ∈ l.addrs then leafL b else leafR b) with
              | none => simp [hlm] at hlf
              | some pr =>
                have hpr : pr.1 = lNode := by simpa [hlm] using hlf
                change bRow 6 = .ptr lNode
                rw [hb6]; change optPtr ((if b ∈ l.addrs then leafL b else leafR b).map Prod.fst) = .ptr lNode
                rw [hlm]; simp [optPtr, hpr]
            · right; exact ⟨e, eRow, htop, (hlkBelEq e htop).trans hlk, hr4⟩
          | true =>
            have hqlF : q ∉ vertexFinset l.pts := fun m => Bool.false_ne_true ((hsideEquiv.mpr m).symm.trans hs)
            simp only [hqlF, ↓reduceIte, Bool.true_eq_false] at hsc ⊢
            refine ⟨?_, fun e eRow htop hlk => hsc.2 e eRow htop ((hlkBelEq e htop).symm.trans hlk)⟩
            rw [hb6]; change optPtr ((if b ∈ l.addrs then leafL b else leafR b).map Prod.fst) ≠ .ptr lNode
            cases hlm : (if b ∈ l.addrs then leafL b else leafR b) with
            | none => simp [optPtr]
            | some pr =>
              have hne : pr.1 ≠ lNode := by simpa [hlm] using hsc.1
              simp [optPtr, hne]
        have hneBE : b ≠ eNew := fun eq => heNotB (eq ▸ hbInB)
        have hneBelE : ∀ e, belowOpt = some e → e ≠ eNew := fun e he eq => heNotLR (eq ▸ hbelMemLR e he)
        obtain ⟨w9, st_9⟩ := classifySide_runs M (s := st8) (lNode := lNode) (b := b) (eNew := eNew)
          (belowOpt := belowOpt) (bRow := bRow) (curRow := er3) (side := side)
          (by simp [st8, st6, st5, st3, st2, st1, Store.put, h5])
          (by simp [st8, st6, st5, st3, st2, st1, Store.put])
          (by simp [st8, st6, st5, st3, st2, Store.put])
          (by simp [st8, st6, st5, st3, Store.put])
          (by simp [st8, st6, st5, st3, st2, st1, Store.put, hN])
          hneBE hneBelE (by simp [st8, Finmap.lookup_insert_of_ne _ hneBE, hlkBS])
          (Finmap.lookup_insert _)
          (fun e he => by
            obtain ⟨r_, l_⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr (hbelMemLR e he))
            exact ⟨r_, (hlkBelEq e he).trans l_⟩)
          hsideCond
        let er4 := Function.update er3 5 (.scalar (if side then 1 else 0))
        have hst9h : st8.heap.insert eNew er4 = st.heap.insert eNew er4 := by simp [st8]
        rw [hst9h] at st_9
        let st9 : Store (Regs M) 10 := ⟨Function.update st8.reg (rA9 M) w9, st.heap.insert eNew er4⟩
        have hsz9 : st9.size = st.size + 1 := by simp only [Store.size, st9]; rw [keys_insert_card_of_notMem _ heFresh]
        -- Step 10: write eNew[6] := belowOpt -> row is now exact `mkE q none prevCell`!
        let newRow := mkE q none prevCell
        have hnewRowEq : Function.update er4 6 (optPtr belowOpt) = newRow := by
          have hab0 : above b = none := habP q (.head _)
          funext k; fin_cases k <;> simp [er4, er3, er2, er1, er0, newRow, mkE, locEntryRow, mkRow, optPtr, b, side, belowOpt, hab0]
        have st_10 := rWrite_runs st9 (rA13 M) 6 (rA12 M) (by simp [st9, st8, st6, st5, st3, Store.put]) (Finmap.lookup_insert _)
        have hst10h : st9.heap.insert eNew (Function.update er4 6 (st9.reg (rA12 M))) = st.heap.insert eNew newRow := by
          have hr12 : st9.reg (rA12 M) = optPtr belowOpt := by simp [st9, st8, st6, st5, st3, st2, Store.put]
          rw [hr12, hnewRowEq]; simp [st9]
        rw [hst10h] at st_10
        let st10 : Store (Regs M) 10 := ⟨st9.reg, st.heap.insert eNew newRow⟩
        have hsz10 : st10.size = st.size + 1 := by simp only [Store.size, st10]; rw [keys_insert_card_of_notMem _ heFresh]
        -- Step 11: if belowOpt ≠ nil then below[7] := eNew (updates `lh0` or `rh0` via `TreeRep.update_above`!)
        let abL1 := if side = false then Function.update abL0 b (some eNew) else abL0
        let abR1 := if side = true then Function.update abR0 b (some eNew) else abR0
        let lh1 := if side = false then updField lh0 (topL b) 7 (.ptr eNew) else lh0
        let rh1 := if side = true then updField rh0 (topR b) 7 (.ptr eNew) else rh0
        have hLR1 : lh1.keys = lh.keys ∧ rh1.keys = rh.keys ∧
            TreeRep M fl l lNode abL1 topL leafL headL lh1 ∧
            TreeRep M fr r rNode abR1 topR leafR headR rh1 ∧
            updField (lh0 ∪ rh0) belowOpt 7 (.ptr eNew) = lh1 ∪ rh1 := by
          cases hs : side with
          | false =>
            have hql : q ∈ vertexFinset l.pts := hsideEquiv.mp hs
            have hbEq : l.handleOf q = b := by dsimp only [b, fd, TNode.forkDir]; simp only [hql, ↓reduceIte]
            obtain ⟨hk1, htr1⟩ := hL0.update_above hvL hql (some eNew)
            rw [hbEq] at hk1 htr1
            simp only [abL1, abR1, lh1, rh1, belowOpt, hs, ↓reduceIte, Bool.false_eq_true]
            refine ⟨hk1.trans hkL, hkR, htr1, hR0, ?_⟩
            exact updField_union_left 7 (.ptr eNew) hdisL0R0 (fun a ha => Finmap.mem_keys.mp (hL0.topIn_mem b a ha))
          | true =>
            have hqr : q ∈ vertexFinset r.pts := of_decide_eq_true hs
            have hqlF : q ∉ vertexFinset l.pts := Finset.disjoint_right.mp hdisV hqr
            have hbEq : r.handleOf q = b := by dsimp only [b, fd, TNode.forkDir]; simp only [hqlF, ↓reduceIte]
            obtain ⟨hk1, htr1⟩ := hR0.update_above hvR hqr (some eNew)
            rw [hbEq] at hk1 htr1
            simp only [abL1, abR1, lh1, rh1, belowOpt, hs, ↓reduceIte, Bool.true_eq_false]
            refine ⟨hkL, hk1.trans hkR, hL0, htr1, ?_⟩
            rw [rows_union_comm hdisL0R0,
              updField_union_left 7 (.ptr eNew) (rows_disjoint_comm hdisL0R0) (fun a ha => Finmap.mem_keys.mp (hR0.topIn_mem b a ha)),
              rows_union_comm (by rw [rows_disjoint_iff_keys, updField_keys, ← rows_disjoint_iff_keys]; exact rows_disjoint_comm hdisL0R0)]
        obtain ⟨hkL1, hkR1, hL1, hR1, hupdLR⟩ := hLR1
        have st_11 := ifEq_nil_write_runs (s := st10) (rPtr := rA12 M) (rVal := rA13 M) (f := 7) (optA := belowOpt)
          (by simp [st10, st9, st8, st6, st5, st3, st2, Store.put])
          (by simp [st10, st9, st8, st6, st5, st3, st2, st1, Store.put, hN])
          (fun a ha => Finmap.mem_insert.mpr (.inr (hh ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (hbelMemLR a ha)))))))))
        have hst10Split : st10.heap = (segH.insert eNew newRow).insert forkNode curFRow ∪ (lh0 ∪ rh0) ∪ bR ∪ bigFr := by
          change st.heap.insert eNew newRow = _
          rw [hh, rows_insert_union heNotBig, rows_insert_union heNotB, rows_insert_union heNotLR]
          congr 3
          apply Finmap.ext_lookup; intro k
          by_cases ek : k = eNew
          · subst ek; rw [Finmap.lookup_insert, Finmap.lookup_insert_of_ne _ heNeF, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ ek]
            by_cases ef : k = forkNode
            · subst ef; rw [Finmap.lookup_insert, Finmap.lookup_insert]
            · rw [Finmap.lookup_insert_of_ne _ ef, Finmap.lookup_insert_of_ne _ ef, Finmap.lookup_insert_of_ne _ ek]
        have hdS0LR : ((segH.insert eNew newRow).insert forkNode curFRow).Disjoint (lh0 ∪ rh0) := fun k hk m =>
          (Finmap.mem_insert.mp hk).elim (fun eq => dSLR k (Finmap.mem_insert.mpr (.inl eq)) m)
            (fun m2 => (Finmap.mem_insert.mp m2).elim (fun eq => heNotLR (eq ▸ m)) (fun m3 => dSLR k (Finmap.mem_insert.mpr (.inr m3)) m))
        have hdS0B : ((segH.insert eNew newRow).insert forkNode curFRow).Disjoint bR := fun k hk m =>
          (Finmap.mem_insert.mp hk).elim (fun eq => dSB k (Finmap.mem_insert.mpr (.inl eq)) m)
            (fun m2 => (Finmap.mem_insert.mp m2).elim (fun eq => heNotB (eq ▸ m)) (fun m3 => dSB k (Finmap.mem_insert.mpr (.inr m3)) m))
        have hdS0Big : ((segH.insert eNew newRow).insert forkNode curFRow).Disjoint bigFr := fun k hk m =>
          (Finmap.mem_insert.mp hk).elim (fun eq => dSF k (Finmap.mem_insert.mpr (.inl eq)) m)
            (fun m2 => (Finmap.mem_insert.mp m2).elim (fun eq => heNotBig (eq ▸ m)) (fun m3 => dSF k (Finmap.mem_insert.mpr (.inr m3)) m))
        have hst11h : updField st10.heap belowOpt 7 (st10.reg (rA13 M)) =
            (segH.insert eNew newRow).insert forkNode curFRow ∪ (lh1 ∪ rh1) ∪ bR ∪ bigFr := by
          have hr13 : st10.reg (rA13 M) = .ptr eNew := by simp [st10, st9, st8, st6, st5, st3, Store.put]
          rw [hr13, hst10Split,
            updField_union_left 7 (.ptr eNew) (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdS0Big, hdisLR0Big⟩, hdisB0Big⟩)
              (fun a ha => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (hbelMemLR a ha))))),
            updField_union_left 7 (.ptr eNew) (rows_disjoint_union_left.mpr ⟨hdS0B, hdisLR0B⟩)
              (fun a ha => Finmap.mem_union.mpr (.inr (hbelMemLR a ha)))]
          congr 2
          rw [rows_union_comm hdS0LR,
            updField_union_left 7 (.ptr eNew) (rows_disjoint_comm hdS0LR) hbelMemLR,
            hupdLR,
            rows_union_comm (by rw [rows_disjoint_iff_keys, Finmap.keys_union, hkL1, hkR1, ← hkL, ← hkR, ← Finmap.keys_union, ← rows_disjoint_iff_keys]; exact rows_disjoint_comm hdS0LR)]
        rw [hst11h] at st_11
        let st11 : Store (Regs M) 10 := ⟨st9.reg, (segH.insert eNew newRow).insert forkNode curFRow ∪ (lh1 ∪ rh1) ∪ bR ∪ bigFr⟩
        have hsz11 : st11.size = st.size + 1 := by
          simp only [Store.size, st11, ← hst11h, updField_keys]; exact hsz10
        -- Step 12: write b[8] := eNew
        have hbNotS0 : b ∉ (segH.insert eNew newRow).insert forkNode curFRow := fun m => hdS0B b m hbInB
        have hbNotLR1 : b ∉ lh1 ∪ rh1 := by
          intro m; apply hbNotLR; rw [← Finmap.mem_keys] at m ⊢; simp only [Finmap.keys_union, hkL1, hkR1, ← hkL, ← hkR] at m ⊢; exact m
        have hlkB11 : st11.heap.lookup b = some bRow := by
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hbInB)),
            Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hbNotS0 hbNotLR1), hlkB]
        have st_12 := rWrite_runs st11 (rA11 M) 8 (rA13 M) (by simp [st11, st9, st8, st6, st5, st3, st2, st1, Store.put]) hlkB11
        let bR1 := bR.insert b (Function.update bRow 8 (.ptr eNew))
        have hkeysB1 : bR1.keys = baseRows.keys := by rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hbInB), hkB]
        have hst12h : st11.heap.insert b (Function.update bRow 8 (st11.reg (rA13 M))) =
            (segH.insert eNew newRow).insert forkNode curFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr := by
          have hr13 : st11.reg (rA13 M) = .ptr eNew := by simp [st11, st9, st8, st6, st5, st3, Store.put]
          change ((segH.insert eNew newRow).insert forkNode curFRow ∪ (lh1 ∪ rh1) ∪ bR ∪ bigFr).insert b _ = _
          rw [hr13, rows_insert_union hbNotBig, rows_insert_union_right (fun m => (Finmap.mem_union.mp m).elim hbNotS0 hbNotLR1)]
        rw [hst12h] at st_12
        let st12 : Store (Regs M) 10 := ⟨st9.reg, (segH.insert eNew newRow).insert forkNode curFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr⟩
        have hsz12 : st12.size = st.size + 1 := by
          have : st12.heap.keys.card = st11.heap.keys.card := by simp only [st12]; rw [← hst12h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkB11)
          exact this.trans hsz11
        -- Step 13: link eNew onto seg via `ifEq_nil_snoc_runs`
        have hiffPrev : seg.getLast?.map Prod.fst = none ↔ segHead = none := by rw [hd.head_eq]; cases seg <;> simp
        have hprevInS : ∀ pa, seg.getLast?.map Prod.fst = some pa → pa ∈ segH := by
          intro pa hpa
          cases hsg : seg with
          | nil => simp [hsg] at hpa
          | cons _ _ =>
            have hne : seg ≠ [] := by simp [hsg]
            rw [List.getLast?_eq_getLast_of_ne_nil hne, Option.map_some, Option.some.injEq] at hpa
            exact Finmap.mem_keys.mp (hd.keys_eq.1 ▸ List.mem_toFinset.mpr
              (List.mem_map.mpr ⟨seg.getLast hne, List.getLast_mem hne, hpa⟩))
        have st_13 := ifEq_nil_snoc_runs (s := st12) (rPrev := rA8 M) (rNew := rA13 M) (rHead := rA7 M)
          (a := eNew) (optPrev := seg.getLast?.map Prod.fst) (optHead := segHead)
          (by simp [st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h8])
          (by simp [st12, st9, st8, st6, st5, st3, Store.put])
          (by simp [st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h7])
          (by simp [st12, st9, st8, st6, st5, st3, st2, st1, Store.put, hN])
          hiffPrev (fun pa hpa => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr (hprevInS pa hpa)))))))))))
        let segH1 := (updField segH (seg.getLast?.map Prod.fst) 1 (.ptr eNew)).insert eNew newRow
        have hkeysS1 : segH1.keys = insert eNew segH.keys := by rw [keys_insert_eq, updField_keys]
        have hfNotS1 : forkNode ∉ segH1 := fun m => (Finmap.mem_insert.mp m).elim heNeF.symm
          (fun m2 => hfS (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr m2)))
        have hdS0LR1 : ((segH.insert eNew newRow).insert forkNode curFRow).Disjoint (lh1 ∪ rh1) := by
          rw [rows_disjoint_iff_keys, Finmap.keys_union, hkL1, hkR1, ← hkL, ← hkR, ← Finmap.keys_union, ← rows_disjoint_iff_keys]; exact hdS0LR
        have hdS0B1 : ((segH.insert eNew newRow).insert forkNode curFRow).Disjoint bR1 := by
          rw [rows_disjoint_iff_keys, hkeysB1, ← hkB, ← rows_disjoint_iff_keys]; exact hdS0B
        have hdLR1B1 : (lh1 ∪ rh1).Disjoint bR1 := by
          rw [rows_disjoint_iff_keys, Finmap.keys_union, hkL1, hkR1, hkeysB1, ← hkL, ← hkR, ← hkB, ← Finmap.keys_union, ← rows_disjoint_iff_keys]; exact hdisLR0B
        have hdLR1Big : (lh1 ∪ rh1).Disjoint bigFr := by
          rw [rows_disjoint_iff_keys, Finmap.keys_union, hkL1, hkR1, ← hkL, ← hkR, ← Finmap.keys_union, ← rows_disjoint_iff_keys]; exact hdisLR0Big
        have hdB1Big : bR1.Disjoint bigFr := by rw [rows_disjoint_iff_keys, hkeysB1, ← hkB, ← rows_disjoint_iff_keys]; exact hdisB0Big
        have hst13h : updField st12.heap (seg.getLast?.map Prod.fst) 1 (.ptr eNew) =
            segH1.insert forkNode curFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr := by
          change updField ((segH.insert eNew newRow).insert forkNode curFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr) _ 1 (.ptr eNew) = _
          rw [updField_union_left 1 (.ptr eNew) (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdS0Big, hdLR1Big⟩, hdB1Big⟩)
              (fun pa hpa => Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr (hprevInS pa hpa))))))))),
            updField_union_left 1 (.ptr eNew) (rows_disjoint_union_left.mpr ⟨hdS0B1, hdLR1B1⟩)
              (fun pa hpa => Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr (hprevInS pa hpa))))))),
            updField_union_left 1 (.ptr eNew) hdS0LR1
              (fun pa hpa => Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr (hprevInS pa hpa)))))]
          congr 3
          cases hgp : seg.getLast?.map Prod.fst with
          | none => simp [segH1, hgp]
          | some pa =>
            have hpaS : pa ∈ segH := hprevInS pa hgp
            have hnePF : pa ≠ forkNode := fun eq => hfS (eq ▸ hpaS)
            have hnePE : pa ≠ eNew := fun eq => heNotS (eq ▸ hpaS)
            obtain ⟨rp, hlp⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hpaS)
            have hlk' : ((segH.insert eNew newRow).insert forkNode curFRow).lookup pa = some rp := by
              rw [Finmap.lookup_insert_of_ne _ hnePF, Finmap.lookup_insert_of_ne _ hnePE, hlp]
            simp only [segH1, hgp, updField, hlk', hlp]
            apply Finmap.ext_lookup; intro k
            by_cases ef : k = forkNode
            · subst ef; rw [Finmap.lookup_insert_of_ne _ hnePF.symm, Finmap.lookup_insert, Finmap.lookup_insert]
            · rw [Finmap.lookup_insert_of_ne _ ef]
              by_cases ee : k = eNew
              · subst ee; rw [Finmap.lookup_insert_of_ne _ hnePE.symm, Finmap.lookup_insert_of_ne _ ef, Finmap.lookup_insert, Finmap.lookup_insert]
              · rw [Finmap.lookup_insert_of_ne _ ee]
                by_cases ep : k = pa
                · subst ep; simp
                · rw [Finmap.lookup_insert_of_ne _ ep, Finmap.lookup_insert_of_ne _ ef, Finmap.lookup_insert_of_ne _ ee, Finmap.lookup_insert_of_ne _ ep]
        rw [hst13h] at st_13
        let st13 : Store (Regs M) 10 := ⟨Function.update st12.reg (rA7 M) (optPtr (segHead.or (some eNew))),
          segH1.insert forkNode curFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr⟩
        have hsz13 : st13.size = st.size + 1 := by
          simp only [Store.size, st13, ← hst13h, updField_keys]; exact hsz12
        -- Step 14: segLast := eNew
        have st_14 := rCopy_runs st13 (rA13 M) (rA8 M)
        let st14 := st13.put (rA8 M) (.ptr eNew)
        have hst14 : st13.put (rA8 M) (st13.reg (rA13 M)) = st14 := by simp [st14, st13, st12, st9, st8, st6, st5, st3, Store.put]
        rw [hst14] at st_14
        -- Steps 15–18: increment forkNode[1]
        have hlkF14 : st14.heap.lookup forkNode = some curFRow := by
          change (segH1.insert forkNode curFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr).lookup forkNode = _
          rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
            Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
        have st_15 := rRead_runs st14 (rA0 M) 1 (rA9 M) (by simp [st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h0]) hlkF14
        let st15 := st14.put (rA9 M) (.scalar (((A ++ B).length + seg.length : ℕ) : ℝ))
        have hst15 : st14.put (rA9 M) (curFRow 1) = st15 := by simp [st15, curFRow]
        rw [hst15] at st_15
        have st_16 := rConst_runs st15 1 (rA12 M); let st16 := st15.put (rA12 M) (.scalar 1)
        have st_17 := rArith_runs st16 .add (rA9 M) (rA12 M) (rA9 M)
          (vx := (((A ++ B).length + seg.length : ℕ) : ℝ)) (vy := 1)
          (by simp [st16, st15, Store.put]) (by simp [st16, Store.put])
        let nextFRow := Function.update forkRow 1 (.scalar (((A ++ B).length + (seg.length + 1) : ℕ) : ℝ))
        let st17 := st16.put (rA9 M) (.scalar (((A ++ B).length + (seg.length + 1) : ℕ) : ℝ))
        have hst17 : st16.put (rA9 M) (.scalar (Arithmetic.add.eval (((A ++ B).length + seg.length : ℕ) : ℝ) 1)) = st17 := by
          simp only [st17, Arithmetic.eval, Nat.cast_add, Nat.cast_one, add_assoc]
        rw [hst17] at st_17
        have st_18 := rWrite_runs st17 (rA0 M) 1 (rA9 M)
          (by simp [st17, st16, st15, st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h0]) hlkF14
        have hnfEq : Function.update curFRow 1 (st17.reg (rA9 M)) = nextFRow := by
          have hr9 : st17.reg (rA9 M) = .scalar (((A ++ B).length + (seg.length + 1) : ℕ) : ℝ) := by simp [st17, Store.put]
          rw [hr9]; funext k; by_cases hk : k = 1 <;> simp [curFRow, nextFRow, hk]
        have hfNotLR1 : forkNode ∉ lh1 ∪ rh1 := fun m => hdS0LR1 forkNode (Finmap.mem_insert.mpr (.inl rfl)) m
        have hfNotB1 : forkNode ∉ bR1 := fun m => hdS0B1 forkNode (Finmap.mem_insert.mpr (.inl rfl)) m
        have hst18h : st17.heap.insert forkNode (Function.update curFRow 1 (st17.reg (rA9 M))) =
            segH1.insert forkNode nextFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr := by
          change (segH1.insert forkNode curFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr).insert forkNode _ = _
          rw [hnfEq, rows_insert_union hfNotBig, rows_insert_union hfNotB1, rows_insert_union hfNotLR1, rows_insert_insert]
        rw [hst18h] at st_18
        let st18 : Store (Regs M) 10 := ⟨st17.reg, segH1.insert forkNode nextFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr⟩
        have hsz18 : st18.size = st.size + 1 := by
          have : st18.heap.keys.card = st14.heap.keys.card := by simp only [st18]; rw [← hst18h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkF14)
          exact this.trans hsz13
        -- Steps 19–20: lastRaw := cur, cur := cur[1]
        have hdS1LR1 : (segH1.insert forkNode nextFRow).Disjoint (lh1 ∪ rh1) := by
          rw [rows_disjoint_iff_keys, keys_insert_eq, hkeysS1, ← keys_insert_eq segH, ← keys_insert_eq, ← rows_disjoint_iff_keys]; exact hdS0LR1
        have hdS1B1 : (segH1.insert forkNode nextFRow).Disjoint bR1 := by
          rw [rows_disjoint_iff_keys, keys_insert_eq, hkeysS1, ← keys_insert_eq segH, ← keys_insert_eq, ← rows_disjoint_iff_keys]; exact hdS0B1
        have hdS1Big : (segH1.insert forkNode nextFRow).Disjoint bigFr := by
          rw [rows_disjoint_iff_keys, keys_insert_eq, hkeysS1, ← keys_insert_eq segH, ← keys_insert_eq, ← rows_disjoint_iff_keys]; exact hdS0Big
        have st_19 := rCopy_runs st18 (rA6 M) (rA10 M)
        let st19 := st18.put (rA10 M) (.ptr ra)
        have hst19 : st18.put (rA10 M) (st18.reg (rA6 M)) = st19 := by
          simp [st19, st18, st17, st16, st15, st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h6, optPtr]
        rw [hst19] at st_19
        have hlkRa19 : st19.heap.lookup ra = some rRow := by
          have hraNotPre1 : ra ∉ segH1.insert forkNode nextFRow ∪ (lh1 ∪ rh1) ∪ bR1 := fun m =>
            (Finmap.mem_union.mp m).elim
              (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => hdS1Big ra m3 hraInBig) (fun m3 => hdLR1Big ra m3 hraInBig))
              (fun m2 => hdB1Big ra m2 hraInBig)
          change (segH1.insert forkNode nextFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr).lookup ra = _
          rw [Finmap.lookup_union_right hraNotPre1,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hraInRaw)),
            Finmap.lookup_union_right hraNotE, hlkRaw]
        have st_20 := rRead_runs st19 (rA6 M) 1 (rA6 M)
          (by simp [st19, st18, st17, st16, st15, st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h6, optPtr]) hlkRa19
        let st20 := st19.put (rA6 M) (optPtr rrest.head?)
        have hst20 : st19.put (rA6 M) (rRow 1) = st20 := by simp [st20, hnextRaw]
        rw [hst20] at st_20
        -- Combine 20-step body cleanly via `seqList_cons_le`!
        have hbody : loopBody.Runs st st20 62 (st.size + 1) := by
          have c : loopBody.Runs st st20 _ (st.size + 1) :=
            seqList_cons_le (rNil M) (st_1.mono le_rfl (by omega))
            (seqList_cons_le (rNil M) (st_2.mono le_rfl (by change st.size ≤ _; omega))
            (seqList_cons_le (rNil M) (st_3.mono le_rfl (by change st.size + 1 ≤ _; omega))
            (seqList_cons_le (rNil M) (st_4.mono le_rfl (by rw [hsz3]))
            (seqList_cons_le (rNil M) st_5
            (seqList_cons_le (rNil M) (st_6.mono le_rfl (by rw [hsz5]))
            (seqList_cons_le (rNil M) (st_7.mono le_rfl (by change st5.size ≤ _; rw [hsz5]))
            (seqList_cons_le (rNil M) (st_8.mono le_rfl (by rw [hsz7]))
            (seqList_cons_le (rNil M) (st_9.mono le_rfl (by rw [hsz8]))
            (seqList_cons_le (rNil M) (st_10.mono le_rfl (by rw [hsz9]))
            (seqList_cons_le (rNil M) (st_11.mono le_rfl (by rw [hsz10]))
            (seqList_cons_le (rNil M) (st_12.mono le_rfl (by rw [hsz11]))
            (seqList_cons_le (rNil M) (st_13.mono le_rfl (by rw [hsz12]))
            (seqList_cons_le (rNil M) (st_14.mono le_rfl (by rw [hsz13]))
            (seqList_cons_le (rNil M) (st_15.mono le_rfl (by change st13.size ≤ _; rw [hsz13]))
            (seqList_cons_le (rNil M) (st_16.mono le_rfl (by change st13.size ≤ _; rw [hsz13]))
            (seqList_cons_le (rNil M) (st_17.mono le_rfl (by change st13.size ≤ _; rw [hsz13]))
            (seqList_cons_le (rNil M) (st_18.mono le_rfl (by change st13.size ≤ _; rw [hsz13]))
            (seqList_pair_le (rNil M) (st_19.mono le_rfl (by rw [hsz18]))
              (st_20.mono le_rfl (by change st18.size ≤ _; rw [hsz18]))))))))))))))))))))
          exact c.mono (by omega) le_rfl
        -- Recursive call on `(rrest, qrest)`
        have hdll1 : DLL mkE segH1 cPrev (segHead.or (some eNew)) (seg ++ [(eNew, q)]) :=
          hd.snoc hupd1 heNotS
        have hbaseRest : ∀ q' ∈ qrest,
            let b' := fd.base q'
            let leafB' := if b' ∈ l.addrs then leafL b' else leafR b'
            let topB' := if b' ∈ l.addrs then topL b' else topR b'
            ∃ row, bR1.lookup b' = some row ∧ row 6 = optPtr (leafB'.map Prod.fst) ∧ row 8 = optPtr topB' := by
          intro q' hq'
          have hneQ : q' ≠ q := fun eq => hqNotR (eq ▸ hq')
          have hneB' : fd.base q' ≠ b := fun eq => hneQ (hfdInj q' q (hsubP q' (.tail _ hq')) hqU eq)
          obtain ⟨row, lk, r6, r8⟩ := hbaseP q' (.tail _ hq')
          exact ⟨row, by rw [Finmap.lookup_insert_of_ne _ hneB', lk], r6, r8⟩
        have hlast1 : (seg ++ [(eNew, q)]).getLast?.map Prod.fst = some eNew := by simp
        have hlen1 : (seg ++ [(eNew, q)]).length = seg.length + 1 := by simp
        obtain ⟨t, segH', lh', rh', bR', addRest, headOut, abL', abR', hRest, htHeap, hfS',
            hkL', hkR', hkB', hdS'LR', hdS'B', hdS'Big', hAddMap, hDllOut, hL', hR',
            habLOut, habROut, hbOut, hbIn, ht0, ht1, ht2, ht3, ht4, ht7, ht8, ht10, hpresRest⟩ :=
          ih qrest (seg ++ [(eNew, q)]) (segHead.or (some eNew)) (some ra) abL1 abR1 segH1 lh1 rh1 bR1 st20
            (by rwa [← hnextRaw]) hndPrest (fun x hx => hsubP x (.tail _ hx)) (fun x hx => habP x (.tail _ hx))
            hbaseRest hdll1 hL1 hR1 hkL1 hkR1 hkeysB1 hfNotS1
            (by simpa only [hlen1] using hdS1LR1) (by simpa only [hlen1] using hdS1B1) (by simpa only [hlen1] using hdS1Big)
            (by change segH1.insert forkNode nextFRow ∪ (lh1 ∪ rh1) ∪ bR1 ∪ bigFr = _; dsimp only [nextFRow]; rw [hlen1])
            (by simp [st20, st19, st18, st17, st16, st15, st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h0])
            (by simp [st20, st19, st18, st17, st16, st15, st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h1])
            (by simp [st20, st19, st18, st17, st16, st15, st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h2])
            (by simp [st20, st19, st18, st17, st16, st15, st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h3])
            (by simp [st20, st19, st18, st17, st16, st15, st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h4])
            (by simp [st20, st19, st18, st17, st16, st15, st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, h5])
            (by simp [st20, Store.put])
            (by simp [st20, st19, st18, st17, st16, st15, st14, st13, Store.put])
            (by rw [hlast1]; simp [st20, st19, st18, st17, st16, st15, st14, Store.put, optPtr])
            (by simp [st20, st19, Store.put, optPtr])
            (by simp [st20, st19, st18, st17, st16, st15, st14, st13, st12, st9, st8, st6, st5, st3, st2, st1, Store.put, hN])
        have hneLoop : st.reg (rA6 M) ≠ st.reg (rNil M) := by rw [h6, hN]; simp [optPtr]
        have hfull := whileNeq_step (g := rNil M) hneLoop hbody hRest
        have hsz20 : st20.size = st.size + 1 := hsz18
        have hlenArith : (A ++ B).length + ((seg ++ [(eNew, q)]).length + qrest.length) =
            (A ++ B).length + (seg.length + (q :: qrest).length) := by simp; omega
        have hglRaw : (ra :: rrest).getLast?.or lastRawOpt = rrest.getLast?.or (some ra) := by
          cases rrest with
          | nil => rfl
          | cons b bs =>
            rw [List.getLast?_cons_cons, List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil b bs)]; rfl
        refine ⟨t, segH', lh', rh', bR', (eNew, q) :: addRest, headOut, abL', abR',
          hfull.mono (by simp; omega) (by rw [hsz20]; simp; omega),
          by rwa [hlenArith] at htHeap, hfS', hkL', hkR', hkB',
          by rwa [hlenArith] at hdS'LR', by rwa [hlenArith] at hdS'B', by rwa [hlenArith] at hdS'Big',
          by simp [hAddMap], by simpa [List.append_assoc] using hDllOut, hL', hR',
          ?_, ?_, ?_, ?_, ht0, ht1, ht2, ht3, ht4, ht7,
          by simpa [List.append_assoc] using ht8, by rwa [hglRaw], ?_⟩
        · -- abL' characterization
          intro x
          rw [habLOut x]
          by_cases hxb : b = x
          · subst hxb
            have hnoneRest : addRest.find? (fun eq_ => fd.base eq_.2 == b) = none := by
              apply List.find?_eq_none.mpr; intro y hy
              have hyR : y.2 ∈ qrest := hAddMap ▸ List.mem_map_of_mem hy
              have hne : fd.base y.2 ≠ b := fun eq => hqNotR (hfdInj y.2 q (hsubP y.2 (.tail _ hyR)) hqU eq ▸ hyR)
              simp [hne]
            rw [hnoneRest]; simp only [List.find?_cons, b, beq_self_eq_true, abL1]
            cases hs : side with
            | false =>
              have hbl : fd.base q ∈ l.addrs := hbMemEq.mpr hs
              simp [hbl]
            | true =>
              have hnotL : fd.base q ∉ l.addrs := fun m => Bool.false_ne_true ((hbMemEq.mp m).symm.trans hs)
              simp [hnotL]
          · have hbeqF : (fd.base q == x) = false := beq_eq_false_iff_ne.mpr hxb
            simp only [List.find?_cons, hbeqF]
            cases addRest.find? (fun eq_ => fd.base eq_.2 == x) with
            | none => dsimp only [abL1]; split_ifs <;> simp [Function.update_of_ne (Ne.symm hxb)]
            | some eq_ => dsimp only [abL1]; split_ifs <;> simp [Function.update_of_ne (Ne.symm hxb)]
        · -- abR' characterization
          intro x
          rw [habROut x]
          by_cases hxb : b = x
          · subst hxb
            have hnoneRest : addRest.find? (fun eq_ => fd.base eq_.2 == b) = none := by
              apply List.find?_eq_none.mpr; intro y hy
              have hyR : y.2 ∈ qrest := hAddMap ▸ List.mem_map_of_mem hy
              have hne : fd.base y.2 ≠ b := fun eq => hqNotR (hfdInj y.2 q (hsubP y.2 (.tail _ hyR)) hqU eq ▸ hyR)
              simp [hne]
            rw [hnoneRest]; simp only [List.find?_cons, b, beq_self_eq_true, abR1]
            cases hs : side with
            | true =>
              have hqr : q ∈ vertexFinset r.pts := of_decide_eq_true hs
              have hqlF : q ∉ vertexFinset l.pts := Finset.disjoint_right.mp hdisV hqr
              have hbr : fd.base q ∈ r.addrs := by
                have : fd.base q = r.handleOf q := by dsimp only [fd, TNode.forkDir]; simp only [hqlF, ↓reduceIte]
                rw [this]; exact mem_image_of_mem Prod.fst (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqr)))
              simp [hbr]
            | false =>
              have hnotR : fd.base q ∉ r.addrs := Finset.disjoint_left.mp hdisA (hbMemEq.mpr hs)
              simp [hnotR]
          · have hbeqF : (fd.base q == x) = false := beq_eq_false_iff_ne.mpr hxb
            simp only [List.find?_cons, hbeqF]
            cases addRest.find? (fun eq_ => fd.base eq_.2 == x) with
            | none => dsimp only [abR1]; split_ifs <;> simp [Function.update_of_ne (Ne.symm hxb)]
            | some eq_ => dsimp only [abR1]; split_ifs <;> simp [Function.update_of_ne (Ne.symm hxb)]
        · -- bR' outside
          intro x hx
          have hne : x ≠ b := fun eq => hx (eq ▸ List.Mem.head _)
          have hnr : x ∉ qrest.map fd.base := fun m => hx (List.Mem.tail _ m)
          rw [hbOut x hnr, Finmap.lookup_insert_of_ne _ hne]
        · -- bR' inside
          intro e' q' hmem row hlkRow
          rcases List.mem_cons.mp hmem with hhead | htail
          · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hhead
            have hrowEq : row = bRow := Option.some.inj (hlkRow.symm.trans hlkB)
            subst hrowEq
            have hbNotRest : b ∉ qrest.map fd.base := fun m => by
              obtain ⟨y, hy, hyb⟩ := List.mem_map.mp m
              exact hqNotR (hfdInj y q' (hsubP y (.tail _ hy)) hqU hyb ▸ hy)
            rw [hbOut b hbNotRest, Finmap.lookup_insert]
          · have hq'InR : q' ∈ qrest := hAddMap ▸ List.mem_map_of_mem htail
            have hneB' : fd.base q' ≠ b := fun eq => hqNotR (hfdInj q' q (hsubP q' (.tail _ hq'InR)) hqU eq ▸ hq'InR)
            exact hbIn e' q' htail row (by rw [Finmap.lookup_insert_of_ne _ hneB', hlkRow])
        · -- PreservesEngine st t
          have hpres1 : PreservesEngine st st12 :=
            (((((((preservesEngine_put st (i := 21) (by decide) _).trans
              (preservesEngine_put st1 (i := 22) (by decide) _)).trans
              (preservesEngine_alloc st2 (i := 23) (by decide) eNew _)).trans
              ((preservesEngine_updHeap st3 _).trans (preservesEngine_updHeap st4 _))).trans
              ((preservesEngine_put st5 (i := 19) (by decide) _).trans
                ((preservesEngine_updHeap st6 _).trans (preservesEngine_updHeap st7 _)))).trans
              ((preservesEngine_put st8 (i := 19) (by decide) _).trans (preservesEngine_updHeap _ _))).trans
              ((preservesEngine_updHeap st9 _).trans ((preservesEngine_updHeap st10 _).trans (preservesEngine_updHeap st11 _))))
          have hpres2 : PreservesEngine st12 st20 :=
            ((((((preservesEngine_put st12 (i := 17) (by decide) _).trans (preservesEngine_updHeap _ _)).trans
              (preservesEngine_put st13 (i := 18) (by decide) _)).trans
              ((preservesEngine_put st14 (i := 19) (by decide) _).trans
                (preservesEngine_put st15 (i := 22) (by decide) _))).trans
              ((preservesEngine_put st16 (i := 19) (by decide) _).trans (preservesEngine_updHeap st17 _))).trans
              ((preservesEngine_put st18 (i := 20) (by decide) _).trans
                (preservesEngine_put st19 (i := 16) (by decide) _)))
          exact (hpres1.trans hpres2).trans hpresRest
  -- Rearrange s5.heap for loop
  have hfRow0 : Function.update forkRow 1 (.scalar (((A ++ B).length + ([] : List (ℕ × Point)).length : ℕ) : ℝ)) = forkRow := by
    funext k; by_cases hk : k = 1
    · subst hk; simp [hf1]
    · simp [Function.update_of_ne hk]
  have hs5Heap : s5.heap = (∅ : Rows 10).insert forkNode forkRow ∪ (lh ∪ rh) ∪ baseRows ∪ bigFr := by
    change s.heap = _; rw [hheap]; apply Finmap.ext_lookup; intro k
    by_cases hkf : k = forkNode
    · subst k
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · have hn0 : k ∉ (∅ : Rows 10).insert forkNode forkRow := fun m => (Finmap.mem_insert.mp m).elim hkf Finmap.notMem_empty
      by_cases hke : k ∈ entryRows
      · have hnLR : k ∉ lh ∪ rh := fun m => (Finmap.mem_union.mp m).elim (fun ml => hdisEL k (Finmap.mem_insert.mpr (.inr hke)) ml) (fun mr => hdisER k (Finmap.mem_insert.mpr (.inr hke)) mr)
        have hnB : k ∉ baseRows := fun m => hdisEB k (Finmap.mem_insert.mpr (.inr hke)) m
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hke)))))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hke)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hke)))),
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hke)), Finmap.lookup_insert_of_ne _ hkf,
          Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hn0 hnLR) hnB),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hke)), Finmap.lookup_union_left hke]
      · have hnE1 : k ∉ entryRows.insert forkNode forkRow := fun m => (Finmap.mem_insert.mp m).elim hkf hke
        by_cases hkLR : k ∈ lh ∪ rh
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkLR)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkLR)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkLR)), Finmap.lookup_union_right hnE1,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkLR)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkLR)), Finmap.lookup_union_right hn0]
        · by_cases hkB : k ∈ baseRows
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkB)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkB)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnE1 hkLR),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkB)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hn0 hkLR)]
          · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hn0 hkLR) hkB)]
            by_cases hkO : k ∈ rawRows
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkO)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hnE1 hkLR) hkB),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkO)), Finmap.lookup_union_right hke]
            · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim hnE1 hkLR) hkB) hkO),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hke hkO)]
  obtain ⟨s6, segRows, lh', rh', baseRows', segList, segHead, abL', abR', pLoop, hs6Heap, hfNotSeg,
      hkL', hkR', hkB', hdSegLR, hdSegB, hdSegBig, hSegMap, hDllSeg, hL', hR', habL', habR', hbOut, hbIn,
      hs6A0, hs6A1, hs6A2, hs6A3, hs6A4, hs6A7, hs6A8, hs6A10, hpresLoop⟩ :=
    hloop rawAddrs R [] none none abL abR ∅ lh rh baseRows s5
      hraw hR_nd hsubR hAbR hBaseR ⟨rfl, rfl⟩ hL hR rfl rfl rfl Finmap.notMem_empty
      (by rw [hfRow0]; exact fun k hk m => (Finmap.mem_insert.mp hk).elim (fun eq => hfNotLR (eq ▸ m)) Finmap.notMem_empty)
      (by rw [hfRow0]; exact fun k hk m => (Finmap.mem_insert.mp hk).elim (fun eq => hfNotB (eq ▸ m)) Finmap.notMem_empty)
      (by rw [hfRow0]; exact fun k hk m => (Finmap.mem_insert.mp hk).elim (fun eq => hfNotBig (eq ▸ m)) Finmap.notMem_empty)
      (by rw [hfRow0]; exact hs5Heap)
      (by simp [s5, s4, s3, s2, s1, Store.put, hA0]) (by simp [s5, s4, s3, s2, s1, Store.put, hA1])
      (by simp [s5, s4, s3, s2, s1, Store.put, hA2, cPrev]) (by simp [s5, s4, s3, s2, s1, Store.put, hA3, cNext])
      (by simp [s5, s4, s3, s2, s1, Store.put, hA4]) (by simp [s5, s4, s3, s2, s1, Store.put])
      (by simp [s5, s4, s3, s2, Store.put]) (by simp [s5, s4, s3, Store.put, optPtr])
      (by simp [s5, s4, Store.put, optPtr]) (by simp [s5, Store.put, optPtr])
      (by simp [s5, s4, s3, s2, s1, Store.put, hNil])
  -- Step 6: spliceDllEndCode
  let fRow1 := Function.update forkRow 1 (.scalar (((A ++ B).length + ([] : List (ℕ × Point)).length + R.length : ℕ) : ℝ))
  have hfRow1Eq : Function.update forkRow 1 (.scalar (((A ++ B).length + (([] : List (ℕ × Point)).length + R.length) : ℕ) : ℝ)) =
      Function.update forkRow 1 (.scalar ((A ++ segList ++ B).length : ℝ)) := by
    have hlenS : segList.length = R.length := by simpa using congrArg List.length hSegMap
    have : (A ++ B).length + (([] : List (ℕ × Point)).length + R.length) = (A ++ segList ++ B).length := by
      simp [List.length_append, hlenS]; omega
    rw [this]
  let fRowMid := Function.update forkRow 1 (.scalar ((A ++ segList ++ B).length : ℝ))
  rw [hfRow1Eq] at hs6Heap hdSegLR hdSegB hdSegBig
  let restFr := (lh' ∪ rh') ∪ baseRows' ∪ rawRows ∪ frame
  have hdisESeg : entryRows.Disjoint segRows := fun k hk hs => hdSegBig k (Finmap.mem_insert.mpr (.inr hs)) (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hk))))
  have hdisE1Rest : (entryRows.insert forkNode fRowMid).Disjoint restFr := by
    intro k hk hr
    have hkOld : k ∈ entryRows.insert forkNode forkRow := by
      rcases Finmap.mem_insert.mp hk with rfl | hke
      · exact Finmap.mem_insert.mpr (.inl rfl)
      · exact Finmap.mem_insert.mpr (.inr hke)
    rcases Finmap.mem_union.mp hr with h1 | hf
    · rcases Finmap.mem_union.mp h1 with h2 | ho
      · rcases Finmap.mem_union.mp h2 with hlr | hb
        · rcases Finmap.mem_union.mp hlr with hl | hr_
          · exact hdisEL k hkOld (Finmap.mem_keys.mp (hkL' ▸ Finmap.mem_keys.mpr hl))
          · exact hdisER k hkOld (Finmap.mem_keys.mp (hkR' ▸ Finmap.mem_keys.mpr hr_))
        · exact hdisEB k hkOld (Finmap.mem_keys.mp (hkB' ▸ Finmap.mem_keys.mpr hb))
      · exact hdisEO k hkOld ho
    · exact hdisEF k hkOld hf
  have hdisSegRest : segRows.Disjoint restFr := by
    intro k hk hr
    rcases Finmap.mem_union.mp hr with h1 | hf
    · rcases Finmap.mem_union.mp h1 with h2 | ho
      · rcases Finmap.mem_union.mp h2 with hlr | hb
        · exact hdSegLR k (Finmap.mem_insert.mpr (.inr hk)) hlr
        · exact hdSegB k (Finmap.mem_insert.mpr (.inr hk)) hb
      · exact hdSegBig k (Finmap.mem_insert.mpr (.inr hk)) (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr ho))))
    · exact hdSegBig k (Finmap.mem_insert.mpr (.inr hk)) (Finmap.mem_union.mpr (.inr hf))
  have hs6Splice : s6.heap = entryRows.insert forkNode fRowMid ∪ segRows ∪ restFr := by
    rw [hs6Heap]; apply Finmap.ext_lookup; intro k
    by_cases hkf : k = forkNode
    · subst k
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inl rfl)))),
        Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · by_cases hke : k ∈ entryRows
      · have hnS : k ∉ segRows := fun m => hdisESeg k hke m
        have hnS1 : k ∉ segRows.insert forkNode fRowMid := fun m => (Finmap.mem_insert.mp m).elim hkf hnS
        have hnLR : k ∉ lh' ∪ rh' := fun m => hdisE1Rest k (Finmap.mem_insert.mpr (.inr hke)) (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl m))))))
        have hnB : k ∉ baseRows' := fun m => hdisE1Rest k (Finmap.mem_insert.mpr (.inr hke)) (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr m))))))
        rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hnS1 hnLR) hnB),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hke)), Finmap.lookup_union_left hke,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hke)))),
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hke)), Finmap.lookup_insert_of_ne _ hkf]
      · have hnE1 : k ∉ entryRows.insert forkNode fRowMid := fun m => (Finmap.mem_insert.mp m).elim hkf hke
        by_cases hks : k ∈ segRows
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hks)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hks)))),
            Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hks)), Finmap.lookup_insert_of_ne _ hkf,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hks)), Finmap.lookup_union_right hnE1]
        · have hnS1 : k ∉ segRows.insert forkNode fRowMid := fun m => (Finmap.mem_insert.mp m).elim hkf hks
          rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnE1 hks)]
          by_cases hkLR : k ∈ lh' ∪ rh'
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkLR)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkLR)), Finmap.lookup_union_right hnS1,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hkLR)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hkLR)), Finmap.lookup_union_left hkLR]
          · by_cases hkB : k ∈ baseRows'
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkB)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hnS1 hkLR),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hkB)))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkB)), Finmap.lookup_union_right hkLR]
            · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hnS1 hkLR) hkB)]
              by_cases hkO : k ∈ rawRows
              · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkO)), Finmap.lookup_union_right hke,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hkO)),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hkLR hkB)]
              · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hke hkO),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim hkLR hkB) hkO)]
  have hs6Nil : s6.reg (rNil M) = .nil := by
    change s6.reg (cReg M ⟨8, by omega⟩) = .nil
    rw [hpresLoop ⟨8, by decide⟩]; simp [s5, s4, s3, s2, s1, Store.put, hNil]
  obtain ⟨s7, entryRows', pSplice, hs7Reg, hs7Heap0, hfNotOut, hdisOutRest, hDllOut⟩ :=
    spliceDllEnd_runs M (fHead := 2) hupd1 hupd2 hDllAB (by simpa using hDllSeg) hfNotE hfNotSeg
      (by simp [fRowMid, hf2]) hdisESeg hdisE1Rest hdisSegRest hs6Splice
      hs6A0 hs6A2 hs6A3 hs6A7 (by simpa using hs6A8) hs6Nil
  have hsz6 : s6.size = s.size + R.length := by
    have hcardSeg : segRows.keys.card = R.length := by
      rw [hDllSeg.card_eq]; simpa using congrArg List.length hSegMap
    have hdisLR'B' : (lh' ∪ rh').Disjoint baseRows' := by
      rw [rows_disjoint_iff_keys, Finmap.keys_union, hkL', hkR', hkB', ← Finmap.keys_union, ← rows_disjoint_iff_keys]
      exact rows_disjoint_union_left.mpr ⟨hdisLB, hdisRB⟩
    have hdisLR'Big : (lh' ∪ rh').Disjoint bigFr := by
      rw [rows_disjoint_iff_keys, Finmap.keys_union, hkL', hkR', ← Finmap.keys_union, ← rows_disjoint_iff_keys]
      exact rows_disjoint_union_left.mpr ⟨hdisLBig, hdisRBig⟩
    have hdisB'Big : baseRows'.Disjoint bigFr := by rw [rows_disjoint_iff_keys, hkB', ← rows_disjoint_iff_keys]; exact hdisBBig
    have hd1 : (segRows.insert forkNode fRowMid ∪ (lh' ∪ rh') ∪ baseRows').Disjoint bigFr :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdSegBig, hdisLR'Big⟩, hdisB'Big⟩
    have hd2 : (segRows.insert forkNode fRowMid ∪ (lh' ∪ rh')).Disjoint baseRows' :=
      rows_disjoint_union_left.mpr ⟨hdSegB, hdisLR'B'⟩
    have hs5Card : ((∅ : Rows 10).insert forkNode forkRow ∪ (lh ∪ rh) ∪ baseRows ∪ bigFr).keys.card = s.size := by
      change _ = s5.heap.keys.card; rw [hs5Heap]
    have hd0_1 : ((∅ : Rows 10).insert forkNode forkRow ∪ (lh ∪ rh) ∪ baseRows).Disjoint bigFr :=
      rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨fun k hk m =>
        (Finmap.mem_insert.mp hk).elim (fun eq => hfNotBig (eq ▸ m)) Finmap.notMem_empty,
        rows_disjoint_union_left.mpr ⟨hdisLBig, hdisRBig⟩⟩, hdisBBig⟩
    have hd0_2 : ((∅ : Rows 10).insert forkNode forkRow ∪ (lh ∪ rh)).Disjoint baseRows :=
      rows_disjoint_union_left.mpr ⟨fun k hk m =>
        (Finmap.mem_insert.mp hk).elim (fun eq => hfNotB (eq ▸ m)) Finmap.notMem_empty,
        rows_disjoint_union_left.mpr ⟨hdisLB, hdisRB⟩⟩
    have hd0_3 : ((∅ : Rows 10).insert forkNode forkRow).Disjoint (lh ∪ rh) := fun k hk m =>
      (Finmap.mem_insert.mp hk).elim (fun eq => hfNotLR (eq ▸ m)) Finmap.notMem_empty
    simp only [Store.size, hs6Heap]
    rw [rows_union_card hd1, rows_union_card hd2, rows_union_card hdSegLR,
      keys_insert_card_of_notMem _ (fun m => hfNotSeg (Finmap.mem_keys.mp m)), hcardSeg,
      Finmap.keys_union, hkL', hkR', ← Finmap.keys_union, hkB']
    rw [rows_union_card hd0_1, rows_union_card hd0_2, rows_union_card hd0_3,
      keys_insert_card_of_notMem _ (fun m => Finmap.notMem_empty (Finmap.mem_keys.mp m))] at hs5Card
    simp only [Finmap.keys_empty, Finset.card_empty] at hs5Card
    change _ = s.size + R.length
    omega
  have hsz7 : s7.size = s.size + R.length := by
    have hcardE : entryRows'.keys.card = entryRows.keys.card + R.length := by
      rw [hDllOut.card_eq, hDllAB.card_eq]
      have hlenS : segList.length = R.length := by simpa using congrArg List.length hSegMap
      simp [List.length_append, hlenS]; omega
    have hdisE0Rest : (entryRows.insert forkNode forkRow).Disjoint ((lh ∪ rh) ∪ baseRows ∪ rawRows ∪ frame) :=
      rows_disjoint_comm (rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨
        rows_disjoint_union_left.mpr ⟨rows_disjoint_comm hdisEL, rows_disjoint_comm hdisER⟩,
        rows_disjoint_comm hdisEB⟩, rows_disjoint_comm hdisEO⟩, rows_disjoint_comm hdisEF⟩)
    have hrestKeys : restFr.keys = ((lh ∪ rh) ∪ baseRows ∪ rawRows ∪ frame).keys := by
      simp [restFr, Finmap.keys_union, hkL', hkR', hkB']
    have hsCard : s.size = (entryRows.insert forkNode forkRow).keys.card + ((lh ∪ rh) ∪ baseRows ∪ rawRows ∪ frame).keys.card := by
      have : s.heap = entryRows.insert forkNode forkRow ∪ ((lh ∪ rh) ∪ baseRows ∪ rawRows ∪ frame) := by
        rw [hheap]; apply Finmap.ext_lookup; intro k
        by_cases h1 : k ∈ entryRows.insert forkNode forkRow
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
            Finmap.lookup_union_left h1]
        · rw [Finmap.lookup_union_right h1]
          by_cases h2 : k ∈ lh ∪ rh
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2]
          · by_cases h3 : k ∈ baseRows
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h3)))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h3)))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)), Finmap.lookup_union_right h2]
            · by_cases h4 : k ∈ rawRows
              · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h4)),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1 h2) h3),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h4)),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h2 h3)]
              · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim h1 h2) h3) h4),
                  Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h2 h3) h4)]
      simp only [Store.size, this, rows_union_card hdisE0Rest]
    simp only [Store.size, hs7Heap0, rows_union_card hdisOutRest, hrestKeys,
      keys_insert_card_of_notMem _ (fun m => hfNotOut (Finmap.mem_keys.mp m)), hcardE]
    rw [keys_insert_card_of_notMem _ (fun m => hfNotE (Finmap.mem_keys.mp m))] at hsCard
    change _ = s.size + R.length
    omega
  -- Step 7: link lastRaw[1] := tailWord and set rA4 := newPend
  let forkRow' := Function.update fRowMid 2 (optPtr ((A ++ segList ++ B).head?.map Prod.fst))
  let rawRows' := updField rawRows rawAddrs.getLast? 1 tailWord
  have hrawInS7 : ∀ a, rawAddrs.getLast? = some a → a ∈ rawRows := by
    intro a ha
    have hm : a ∈ rawAddrs := List.mem_of_getLast? ha
    exact Finmap.mem_keys.mp ((reportPacket10_to_spine hraw).mem_keys a hm)
  have hfinalStep : ∃ t,
      (ifEq (rA10 M) (rNil M) (.skip (Regs M) 10) (seqList (rNil M) [rWrite (rA10 M) 1 (rA4 M), rCopy (rA1 M) (rA4 M)])).Runs s7 t 5 (s.size + R.length) ∧
      t.heap = entryRows'.insert forkNode forkRow' ∪ (lh' ∪ rh') ∪ baseRows' ∪ rawRows' ∪ frame ∧
      t.reg (rA4 M) = (if rawAddrs = [] then tailWord else optPtr rawAddrs.head?) ∧
      PreservesEngine s7 t := by
    have hDisOutO : (entryRows'.insert forkNode forkRow').Disjoint rawRows := fun k hk ho =>
      hdisOutRest k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr ho))))
    have hDisLRO : (lh' ∪ rh').Disjoint rawRows := by
      rw [rows_disjoint_iff_keys, Finmap.keys_union, hkL', hkR', ← Finmap.keys_union, ← rows_disjoint_iff_keys]
      exact rows_disjoint_union_left.mpr ⟨hdisLO, hdisRO⟩
    have hDisBO' : baseRows'.Disjoint rawRows := by rw [rows_disjoint_iff_keys, hkB', ← rows_disjoint_iff_keys]; exact hdisBO
    have hReassoc : ∀ rR : Rows 10, rR.keys = rawRows.keys →
        entryRows'.insert forkNode forkRow' ∪ ((lh' ∪ rh') ∪ baseRows' ∪ rR ∪ frame) =
        entryRows'.insert forkNode forkRow' ∪ (lh' ∪ rh') ∪ baseRows' ∪ rR ∪ frame := by
      intro rR _
      apply Finmap.ext_lookup; intro k
      by_cases h1 : k ∈ entryRows'.insert forkNode forkRow'
      · rw [Finmap.lookup_union_left h1,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
      · rw [Finmap.lookup_union_right h1]
        by_cases h2 : k ∈ lh' ∪ rh'
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h2)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1]
        · by_cases h3 : k ∈ baseRows'
          · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h3)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)), Finmap.lookup_union_right h2,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h3)))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
              Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2)]
          · by_cases h4 : k ∈ rR
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h4)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h2 h3),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h4)),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1 h2) h3)]
            · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h2 h3) h4),
                Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => (Finmap.mem_union.mp m3).elim h1 h2) h3) h4)]
    cases hgl : rawAddrs.getLast? with
    | none =>
      have hNilRaw : rawAddrs = [] := List.getLast?_eq_none_iff.mp hgl
      have heqN : s7.reg (rA10 M) = s7.reg (rNil M) := by rw [hs7Reg, hs6A10, hgl, Option.none_or, hs6Nil]; rfl
      refine ⟨s7, (ifEq_true heqN (Routine.skip_runs s7)).mono (by omega) (by rw [hsz7]; simp),
        by rw [hs7Heap0, hReassoc rawRows rfl]; simp [rawRows', hgl],
        by rw [hs7Reg, hs6A4]; simp [hNilRaw], PreservesEngine.refl s7⟩
    | some la =>
      have hNeNilRaw : rawAddrs ≠ [] := by intro e; rw [e] at hgl; simp at hgl
      have hneN : s7.reg (rA10 M) ≠ s7.reg (rNil M) := by rw [hs7Reg, hs6A10, hgl, Option.some_or, hs6Nil]; simp [optPtr]
      have hlaInO : la ∈ rawRows := hrawInS7 la hgl
      obtain ⟨laRow, hlkLa⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hlaInO)
      have hlaNotF : la ∉ frame := fun m => hdisOF la hlaInO m
      have hlaNotPre : la ∉ entryRows'.insert forkNode forkRow' ∪ (lh' ∪ rh') ∪ baseRows' := fun m =>
        (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim (fun m3 => hDisOutO la m3 hlaInO) (fun m3 => hDisLRO la m3 hlaInO))
          (fun m2 => hDisBO' la m2 hlaInO)
      have hs7HeapFlat : s7.heap = entryRows'.insert forkNode forkRow' ∪ (lh' ∪ rh') ∪ baseRows' ∪ rawRows ∪ frame :=
        hs7Heap0.trans (hReassoc rawRows rfl)
      have hlkLa7 : s7.heap.lookup la = some laRow := by
        rw [hs7HeapFlat, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hlaInO)),
          Finmap.lookup_union_right hlaNotPre, hlkLa]
      have q1 := rWrite_runs s7 (rA10 M) 1 (rA4 M) (by rw [hs7Reg, hs6A10, hgl, Option.some_or]; rfl) hlkLa7
      have hq1h : s7.heap.insert la (Function.update laRow 1 (s7.reg (rA4 M))) =
          entryRows'.insert forkNode forkRow' ∪ (lh' ∪ rh') ∪ baseRows' ∪ rawRows' ∪ frame := by
        have hr4 : s7.reg (rA4 M) = tailWord := by rw [hs7Reg, hs6A4]
        rw [hr4, hs7HeapFlat, rows_insert_union hlaNotF, rows_insert_union_right hlaNotPre]
        congr 2; simp [rawRows', hgl, updField, hlkLa]
      rw [hq1h] at q1
      let s8 : Store (Regs M) 10 := ⟨s7.reg, entryRows'.insert forkNode forkRow' ∪ (lh' ∪ rh') ∪ baseRows' ∪ rawRows' ∪ frame⟩
      have hsz8 : s8.size = s.size + R.length := by
        have : s8.heap.keys.card = s7.heap.keys.card := by simp only [s8]; rw [← hq1h]; exact keys_insert_card_of_mem _ (Finmap.mem_of_lookup_eq_some hlkLa7)
        exact this.trans hsz7
      have q2 := rCopy_runs s8 (rA1 M) (rA4 M)
      let t := s8.put (rA4 M) (optPtr rawAddrs.head?)
      have hq2 : s8.put (rA4 M) (s8.reg (rA1 M)) = t := by simp [t, s8, hs7Reg, hs6A1]
      rw [hq2] at q2
      have qc := seqList_pair_le (rNil M) (q1.mono le_rfl (by rw [hsz7])) (q2.mono le_rfl (by rw [hsz8]))
      refine ⟨t, (ifEq_false (P := .skip (Regs M) 10) hneN qc).mono (by omega) (by rw [hsz7]; simp),
        rfl, by simp [t, Store.put, hNeNilRaw],
        (preservesEngine_updHeap s7 _).trans (preservesEngine_put s8 (i := 14) (by decide) _)⟩
  obtain ⟨t, pFinal, htHeap, htA4, hpresFinal⟩ := hfinalStep
  have hcomb : (spliceReportCode M).Runs s t (65 * R.length + 35) (s.size + R.length) := by
    have c : (spliceReportCode M).Runs s t _ (s.size + R.length) :=
      seqList_cons_le (rNil M) (p1.mono le_rfl (by omega))
      (seqList_cons_le (rNil M) (p2.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (p3.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (p4.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (p5.mono le_rfl (by change s.size ≤ _; omega))
      (seqList_cons_le (rNil M) (pLoop.mono le_rfl (by change s.size + R.length ≤ _; omega))
      (seqList_pair_le (rNil M) (pSplice.mono le_rfl (by rw [hsz6])) pFinal))))))
    exact c.mono (by omega) le_rfl
  have hpres : PreservesEngine s t :=
    ((((((preservesEngine_put s (i := 15) (by decide) _).trans
      (preservesEngine_put s1 (i := 16) (by decide) _)).trans
      (preservesEngine_put s2 (i := 17) (by decide) _)).trans
      (preservesEngine_put s3 (i := 18) (by decide) _)).trans
      (preservesEngine_put s4 (i := 20) (by decide) _)).trans
      (hpresLoop.trans (fun j => by rw [hs7Reg]))).trans hpresFinal
  refine ⟨t, entryRows', lh', rh', baseRows', segList, abL', abR',
    hcomb, htHeap, hfNotOut, hkL', hkR', hkB',
    fun k hk hl => hdisOutRest k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hl)))))))),
    fun k hk hr => hdisOutRest k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hr)))))))),
    fun k hk hb => hdisOutRest k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr hb)))))),
    fun k hk ho => hdisOutRest k hk (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (updField_keys .. ▸ Finmap.mem_keys.mpr ho)))))),
    fun k hk hf => hdisOutRest k hk (Finmap.mem_union.mpr (.inr hf)),
    hSegMap, hDllOut, hL', hR', habL', habR', hbOut, hbIn, htA4, hpres⟩

end DCH.Unified.JoinDelete
