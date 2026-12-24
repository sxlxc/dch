module

public import DCH.Unified.JoinDelete.Block
import Mathlib.Tactic

/-! Reusable algebraic invariants (`SubBase`, `BaseDelta`, `DLL_iff`, `updField`,
`TreeRep` above-pointer and splice lemmas) and verified 10-field `PointerMachine`
helper routines shared by `Engine.lean` and `Impl.lean`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.JoinDelete
open PointerMachine HeapFrame Merger Finset FingerTree.Code.Flow
open DCH.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

/-! ### Shared Register Convention & Simplification Lemmas -/

@[simp] theorem cReg_inj_iff (M : PhysMerger) (i j : Fin 24) :
    cReg M i = cReg M j ↔ i = j :=
  ⟨cReg_inj M, congrArg (cReg M)⟩

@[simp] theorem pubReg_inj_iff (M : PhysMerger) (i j : Fin 10) :
    pubReg M i = pubReg M j ↔ i = j :=
  ⟨fun h => Fin.ext (by simpa [pubReg] using congrArg Fin.val h), congrArg (pubReg M)⟩

@[simp] theorem pubReg_ne_cReg_iff (M : PhysMerger) (i : Fin 10) (j : Fin 24) :
    pubReg M i ≠ cReg M j := pubReg_ne_cReg M i j

@[simp] theorem cReg_ne_pubReg_iff (M : PhysMerger) (j : Fin 24) (i : Fin 10) :
    cReg M j ≠ pubReg M i := (pubReg_ne_cReg M i j).symm

-- Persistent engine state registers (`cReg M 0 .. 9`)
abbrev rMode (M : PhysMerger) : Fin (Regs M) := cReg M 0
abbrev rStk  (M : PhysMerger) : Fin (Regs M) := cReg M 1
abbrev rNode (M : PhysMerger) : Fin (Regs M) := cReg M 2
abbrev rBase (M : PhysMerger) : Fin (Regs M) := cReg M 3
abbrev rLoc  (M : PhysMerger) : Fin (Regs M) := cReg M 4
abbrev rRet  (M : PhysMerger) : Fin (Regs M) := cReg M 5
abbrev rPend (M : PhysMerger) : Fin (Regs M) := cReg M 6
abbrev rOut  (M : PhysMerger) : Fin (Regs M) := cReg M 7
abbrev rNil  (M : PhysMerger) : Fin (Regs M) := cReg M 8
abbrev rDone (M : PhysMerger) : Fin (Regs M) := cReg M 9

-- Local scratch / argument registers (`cReg M 10 .. 23`)
abbrev rA0  (M : PhysMerger) : Fin (Regs M) := cReg M 10
abbrev rA1  (M : PhysMerger) : Fin (Regs M) := cReg M 11
abbrev rA2  (M : PhysMerger) : Fin (Regs M) := cReg M 12
abbrev rA3  (M : PhysMerger) : Fin (Regs M) := cReg M 13
abbrev rA4  (M : PhysMerger) : Fin (Regs M) := cReg M 14
abbrev rA5  (M : PhysMerger) : Fin (Regs M) := cReg M 15
abbrev rA6  (M : PhysMerger) : Fin (Regs M) := cReg M 16
abbrev rA7  (M : PhysMerger) : Fin (Regs M) := cReg M 17
abbrev rA8  (M : PhysMerger) : Fin (Regs M) := cReg M 18
abbrev rA9  (M : PhysMerger) : Fin (Regs M) := cReg M 19
abbrev rA10 (M : PhysMerger) : Fin (Regs M) := cReg M 20
abbrev rA11 (M : PhysMerger) : Fin (Regs M) := cReg M 21
abbrev rA12 (M : PhysMerger) : Fin (Regs M) := cReg M 22
abbrev rA13 (M : PhysMerger) : Fin (Regs M) := cReg M 23

/-- Predicate asserting that all 10 persistent engine registers (`cReg M 0..9`) are unchanged. -/
def PreservesEngine {M : PhysMerger} (s t : Store (Regs M) 10) : Prop :=
  ∀ i : Fin 10, t.reg (cReg M ⟨i.val, by omega⟩) = s.reg (cReg M ⟨i.val, by omega⟩)

theorem PreservesEngine.refl {M : PhysMerger} (s : Store (Regs M) 10) : PreservesEngine s s :=
  fun _ => rfl

theorem PreservesEngine.trans {M : PhysMerger} {s t u : Store (Regs M) 10}
    (h1 : PreservesEngine s t) (h2 : PreservesEngine t u) : PreservesEngine s u :=
  fun i => (h2 i).trans (h1 i)

theorem rWrite_upd {R F : ℕ} {s : Store R F} {base : Fin R} {f : Fin F} {src : Fin R}
    {a : ℕ} {h : Rows F} {row : Fin F → Word}
    (hp : s.reg base = .ptr a) (hheap : s.heap = h.insert a row) :
    (rWrite base f src).Runs s
      ⟨s.reg, h.insert a (Function.update row f (s.reg src))⟩ 1 s.size := by
  have hl : s.heap.lookup a = some row := by rw [hheap, Finmap.lookup_insert]
  have h1 := rWrite_runs s base f src hp hl
  rwa [hheap, rows_insert_insert] at h1

/-! ### Optional Single-Field Heap Update Helper (`updField`) -/

def updField (h : Rows 10) (optA : Option ℕ) (f : Fin 10) (v : Word) : Rows 10 :=
  match optA with
  | none => h
  | some a => match h.lookup a with
      | none => h
      | some r => h.insert a (Function.update r f v)

@[simp] theorem updField_none (h : Rows 10) (f : Fin 10) (v : Word) :
    updField h none f v = h := rfl

@[simp] theorem updField_keys (h : Rows 10) (optA : Option ℕ) (f : Fin 10) (v : Word) :
    (updField h optA f v).keys = h.keys := by
  cases optA with
  | none => rfl
  | some a =>
    dsimp only [updField]
    cases hl : h.lookup a with
    | none => rfl
    | some r => rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some hl)]

theorem updField_lookup_self {h : Rows 10} {a : ℕ} {r : Fin 10 → Word} (f : Fin 10) (v : Word)
    (hl : h.lookup a = some r) :
    (updField h (some a) f v).lookup a = some (Function.update r f v) := by
  simp [updField, hl]

theorem updField_lookup_ne {h : Rows 10} {optA : Option ℕ} {k : ℕ} (f : Fin 10) (v : Word)
    (hne : optA ≠ some k) :
    (updField h optA f v).lookup k = h.lookup k := by
  cases optA with
  | none => rfl
  | some a =>
    have hne' : k ≠ a := fun e => hne (congrArg some e.symm)
    dsimp only [updField]
    cases h.lookup a <;> simp [Finmap.lookup_insert_of_ne _ hne']

theorem updField_union_left {h1 h2 : Rows 10} {optA : Option ℕ} (f : Fin 10) (v : Word)
    (hdis : h1.Disjoint h2) (hin : ∀ a, optA = some a → a ∈ h1) :
    updField (h1 ∪ h2) optA f v = updField h1 optA f v ∪ h2 := by
  cases optA with
  | none => rfl
  | some a =>
    have ha1 : a ∈ h1 := hin a rfl
    have haNot2 : a ∉ h2 := fun hm => hdis a ha1 hm
    dsimp only [updField]
    rw [Finmap.lookup_union_left ha1]
    cases h1.lookup a with
    | none => rfl
    | some r => exact rows_insert_union haNot2

/-! ### Subtree Base-Row Invariant (`SubBase`) & Framed Delta (`BaseDelta`) -/

def SubBase {M : PhysMerger} (live : ℕ → Bool) (t : TNode M)
    (above topIn : ℕ → Option ℕ) (leafMap : ℕ → Option (ℕ × ℕ))
    (baseRows : Rows 10) : Prop :=
  ∀ e ∈ t.elems, ∃ row, baseRows.lookup e.1 = some row ∧
    row 0 = .scalar e.2.1 ∧
    row 1 = .scalar e.2.2 ∧
    row 3 = (if live e.1 then .nil else .scalar 1) ∧
    row 6 = optPtr ((leafMap e.1).map Prod.fst) ∧
    row 7 = optPtr ((leafMap e.1).map Prod.snd) ∧
    (above e.1 = none → row 8 = optPtr (topIn e.1))

structure BaseDelta {M : PhysMerger} (t t' : TNode M) (above : ℕ → Option ℕ)
    (baseRows baseRows' : Rows 10) : Prop where
  keys_eq : baseRows'.keys = baseRows.keys
  outside : ∀ b, b ∉ t.addrs → baseRows'.lookup b = baseRows.lookup b
  fields_keep : ∀ b row row', baseRows.lookup b = some row → baseRows'.lookup b = some row' →
    row' 0 = row 0 ∧ row' 1 = row 1 ∧ row' 2 = row 2 ∧ row' 3 = row 3 ∧
    row' 4 = row 4 ∧ row' 5 = row 5 ∧ row' 9 = row 9 ∧
    (above b ≠ none → row' 8 = row 8)
  removed_nil : ∀ b ∈ t.addrs, b ∉ t'.addrs →
    ∃ row', baseRows'.lookup b = some row' ∧ row' 6 = .nil ∧ row' 7 = .nil ∧ row' 8 = .nil

theorem BaseDelta.refl {M : PhysMerger} (t : TNode M) (above : ℕ → Option ℕ) (baseRows : Rows 10) :
    BaseDelta t t above baseRows baseRows :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ h1 h2 => by
      obtain rfl := Option.some.inj (h1.symm.trans h2); exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
    fun _ hm hnot => (hnot hm).elim⟩

theorem BaseDelta.trans {M : PhysMerger} {t1 t2 t3 : TNode M} {above : ℕ → Option ℕ}
    {b1 b2 b3 : Rows 10} (hsub : t2.addrs ⊆ t1.addrs)
    (d1 : BaseDelta t1 t2 above b1 b2) (d2 : BaseDelta t2 t3 above b2 b3) :
    BaseDelta t1 t3 above b1 b3 := by
  refine ⟨d2.keys_eq.trans d1.keys_eq, fun b hb => ?_, fun b r1 r3 hl1 hl3 => ?_, fun b hb1 hnot3 => ?_⟩
  · exact (d2.outside b (fun m => hb (hsub m))).trans (d1.outside b hb)
  · have hm2 : b ∈ b2 := Finmap.mem_keys.mp (d1.keys_eq ▸ Finmap.mem_of_lookup_eq_some hl1)
    obtain ⟨r2, hl2⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr hm2)
    have k1 := d1.fields_keep b r1 r2 hl1 hl2
    have k2 := d2.fields_keep b r2 r3 hl2 hl3
    exact ⟨k2.1.trans k1.1, k2.2.1.trans k1.2.1, k2.2.2.1.trans k1.2.2.1,
      k2.2.2.2.1.trans k1.2.2.2.1, k2.2.2.2.2.1.trans k1.2.2.2.2.1,
      k2.2.2.2.2.2.1.trans k1.2.2.2.2.2.1, k2.2.2.2.2.2.2.1.trans k1.2.2.2.2.2.2.1,
      fun ha => (k2.2.2.2.2.2.2.2 ha).trans (k1.2.2.2.2.2.2.2 ha)⟩
  · by_cases hb2 : b ∈ t2.addrs
    · exact d2.removed_nil b hb2 hnot3
    · obtain ⟨r2, hl2, h6, h7, h8⟩ := d1.removed_nil b hb1 hb2
      have hl3 : b3.lookup b = some r2 := (d2.outside b hb2).trans hl2
      exact ⟨r2, hl3, h6, h7, h8⟩

theorem SubBase.dirStored10 {M : PhysMerger} {live : ℕ → Bool} {t : TNode M}
    {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {baseRows : Rows 10}
    (hsb : SubBase live t above topIn leafMap baseRows)
    {intDir : Directory} {P : Finset Point}
    (hmem : ∀ q ∈ P, (intDir.base q, q) ∈ t.elems)
    (hinj : Set.InjOn intDir.base (↑P : Set Point)) :
    DirStored10 intDir baseRows P := by
  refine ⟨fun q hq => ?_, hinj⟩
  obtain ⟨row, lk, r0, r1, _⟩ := hsb (intDir.base q, q) (hmem q hq)
  exact ⟨row, lk, r0, r1⟩

theorem SubBase.of_baseTable {M : PhysMerger} {d : Directory} {live rootVis : ℕ → Bool}
    {rootCellMap : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {locTopMap : ℕ → Option ℕ}
    {bs : List Elem} {baseRows : Rows 10}
    (hb : BaseTable d live rootVis rootCellMap leafMap locTopMap bs baseRows)
    {t : TNode M} (hsub : ∀ e ∈ t.elems, e ∈ bs) :
    SubBase live t (fun _ => none) locTopMap leafMap baseRows := by
  intro e he
  refine ⟨_, hb.2.2 e (hsub e he), rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩

theorem SubBase.congr_above {M : PhysMerger} {live : ℕ → Bool} {t : TNode M}
    {above1 above2 topIn1 topIn2 : ℕ → Option ℕ} {leafMap1 leafMap2 : ℕ → Option (ℕ × ℕ)}
    {baseRows : Rows 10}
    (hsb : SubBase live t above1 topIn1 leafMap1 baseRows)
    (hlm : ∀ b ∈ t.addrs, leafMap2 b = leafMap1 b)
    (hab : ∀ b ∈ t.addrs, above2 b = none → above1 b = none ∧ topIn2 b = topIn1 b) :
    SubBase live t above2 topIn2 leafMap2 baseRows := by
  intro e he
  have hba : e.1 ∈ t.addrs := mem_image_of_mem Prod.fst he
  obtain ⟨row, lk, r0, r1, r3, r6, r7, r8⟩ := hsb e he
  refine ⟨row, lk, r0, r1, r3, ?_, ?_, ?_⟩
  · rw [hlm e.1 hba]; exact r6
  · rw [hlm e.1 hba]; exact r7
  · intro h2; obtain ⟨h1, ht⟩ := hab e.1 hba h2; rw [ht]; exact r8 h1

/-! ### Pointwise Characterization of `DLL` & Algebraic Splicing Lemmas -/

private theorem nodup_getElem_inj {α : Type} {l : List α} (hnd : l.Nodup)
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (heq : l[i] = l[j]) : i = j := by
  have hinj := List.nodup_iff_injective_getElem.mp hnd
  have hfin : (⟨i, hi⟩ : Fin l.length) = ⟨j, hj⟩ := hinj heq
  exact congrArg Fin.val hfin

theorem DLL_iff {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)} :
    DLL mkRowFn h prevOpt headOpt xs ↔
      headOpt = xs.head?.map Prod.fst ∧
      (xs.map Prod.fst).Nodup ∧
      h.keys = (xs.map Prod.fst).toFinset ∧
      ∀ (i : ℕ) (hi : i < xs.length),
        h.lookup xs[i].1 = some (mkRowFn xs[i].2
          (xs[i + 1]?.map Prod.fst)
          (if _h0 : i = 0 then prevOpt else some xs[i - 1].1)) := by
  constructor
  · intro hd
    induction xs generalizing h prevOpt headOpt with
    | nil =>
      obtain ⟨rfl, rfl⟩ := hd
      exact ⟨rfl, List.nodup_nil, rfl, fun i hi => by simp at hi⟩
    | cons ax rest ih =>
      obtain ⟨a, x⟩ := ax
      obtain ⟨rfl, restH, hnot, rfl, hrest⟩ := hd
      obtain ⟨_, hndR, hkeysR, hlkR⟩ := ih hrest
      have haNotR : a ∉ rest.map Prod.fst := fun m => hnot (Finmap.mem_keys.mp (hkeysR ▸ List.mem_toFinset.mpr m))
      refine ⟨rfl, List.nodup_cons.mpr ⟨haNotR, hndR⟩, ?_, ?_⟩
      · rw [keys_insert_eq, hkeysR]; simp
      · intro i hi
        cases i with
        | zero =>
          simp only [List.getElem_cons_zero, Nat.zero_add, ↓reduceDIte]
          rw [Finmap.lookup_insert]
          cases rest with
          | nil => rfl
          | cons by_ bs => rfl
        | succ j =>
          simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
            Nat.add_sub_cancel]
          have hj : j < rest.length := Nat.lt_of_succ_lt_succ hi
          have hne : rest[j].1 ≠ a := fun eq => haNotR (List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, eq⟩)
          rw [Finmap.lookup_insert_of_ne _ hne]
          have hj_lk := hlkR j hj
          cases j with
          | zero => simpa using hj_lk
          | succ k => simpa using hj_lk
  · rintro ⟨hhead, hnd, hkeys, hlk⟩
    induction xs generalizing h prevOpt headOpt with
    | nil =>
      refine ⟨hhead, ?_⟩
      apply Finmap.ext_lookup; intro k
      rw [Finmap.lookup_empty, Finmap.lookup_eq_none]
      intro hm; have := Finmap.mem_keys.mpr hm; rw [hkeys] at this; simp at this
    | cons ax rest ih =>
      obtain ⟨a, x⟩ := ax
      obtain ⟨haNotR, hndR⟩ := List.nodup_cons.mp hnd
      let restH := h.erase a
      have hnot : a ∉ restH := Finmap.notMem_erase_self
      have h0 := hlk 0 (Nat.zero_lt_succ _)
      have hnext0 : ((a, x) :: rest)[1]?.map Prod.fst = rest.head?.map Prod.fst := by
        cases rest <;> rfl
      simp only [List.getElem_cons_zero, ↓reduceDIte, hnext0] at h0
      have hEq : h = restH.insert a (mkRowFn x (rest.head?.map Prod.fst) prevOpt) := by
        apply Finmap.ext_lookup; intro k
        by_cases eq : k = a
        · subst eq; rw [Finmap.lookup_insert, h0]
        · rw [Finmap.lookup_insert_of_ne _ eq, Finmap.lookup_erase_ne eq]
      have hkeysR : restH.keys = (rest.map Prod.fst).toFinset := by
        ext k
        simp only [restH, Finmap.mem_keys, Finmap.mem_erase, List.mem_toFinset]
        rw [← Finmap.mem_keys, hkeys]
        simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
        constructor
        · rintro ⟨hne, rfl | hm⟩
          · exact (hne rfl).elim
          · exact hm
        · intro hm
          exact ⟨fun e => haNotR (e ▸ hm), .inr hm⟩
      refine ⟨hhead, restH, hnot, hEq, ih rfl hndR hkeysR fun j hj => ?_⟩
      have h1 := hlk (j + 1) (Nat.succ_lt_succ hj)
      have hne : rest[j].1 ≠ a := fun eq => haNotR (List.mem_map.mpr ⟨rest[j], List.getElem_mem hj, eq⟩)
      simp only [List.getElem_cons_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel] at h1
      rw [Finmap.lookup_erase_ne hne]
      cases j with
      | zero => simpa using h1
      | succ k => simpa using h1

theorem DLL.head_eq {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)}
    (hd : DLL mkRowFn h prevOpt headOpt xs) : headOpt = xs.head?.map Prod.fst :=
  (DLL_iff.mp hd).1

theorem DLL.lookup_at {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)}
    (hd : DLL mkRowFn h prevOpt headOpt xs) {i : ℕ} (hi : i < xs.length) :
    h.lookup xs[i].1 = some (mkRowFn xs[i].2
      (xs[i + 1]?.map Prod.fst)
      (if _h0 : i = 0 then prevOpt else some xs[i - 1].1)) :=
  (DLL_iff.mp hd).2.2.2 i hi

theorem DLL.update_point {α : Type} {f1 f2 : α → Option ℕ → Option ℕ → Fin 10 → Word}
    {h : Rows 10} {prevOpt headOpt : Option ℕ} {xs : List (ℕ × α)}
    (hd : DLL f1 h prevOpt headOpt xs)
    {a : ℕ} {x : α} {n p : Option ℕ}
    (hmem : (a, x) ∈ xs)
    (hlkA : h.lookup a = some (f1 x n p))
    (hagree : ∀ y, y ∈ xs → y.1 ≠ a → ∀ n' p', f2 y.2 n' p' = f1 y.2 n' p')
    (hrowA : ∀ n' p', f1 x n' p' = f1 x n p → f2 x n' p' = f2 x n p) :
    DLL f2 (h.insert a (f2 x n p)) prevOpt headOpt xs := by
  obtain ⟨hhead, hnd, hkeys, hlk⟩ := DLL_iff.mp hd
  have haIn : a ∈ h.keys := hkeys ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmem)
  apply DLL_iff.mpr
  refine ⟨hhead, hnd, ?_, ?_⟩
  · rw [keys_insert_eq, Finset.insert_eq_of_mem haIn, hkeys]
  · intro i hi
    by_cases eq : xs[i].1 = a
    · have hxEq : xs[i] = (a, x) := by
        obtain ⟨j, hj, hxj⟩ := List.getElem_of_mem hmem
        have hij := nodup_getElem_inj hnd (i := i) (j := j) (by simpa using hi) (by simpa using hj)
          (by simp [hxj, eq])
        subst hij; exact hxj
      rw [eq, Finmap.lookup_insert]
      have hlk_i := hlk i hi
      rw [eq, hxEq] at hlk_i
      have hsame : f1 x (xs[i + 1]?.map Prod.fst) (if _h0 : i = 0 then prevOpt else some xs[i - 1].1) = f1 x n p :=
        Option.some.inj (hlk_i.symm.trans hlkA)
      rw [hxEq]; exact congrArg some (hrowA _ _ hsame).symm
    · rw [Finmap.lookup_insert_of_ne _ eq, hlk i hi, hagree xs[i] (List.getElem_mem hi) eq]

/-- Unlinking `(a, x)` from `A ++ (a, x) :: B` in a DLL using `updField`! -/
theorem DLL.unlink_mid {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    (hupd1 : ∀ x n n' p, Function.update (mkRowFn x n p) 1 (optPtr n') = mkRowFn x n' p)
    (hupd2 : ∀ x n p p', Function.update (mkRowFn x n p) 2 (optPtr p') = mkRowFn x n p')
    {h : Rows 10} {headOpt : Option ℕ} {A B : List (ℕ × α)} {a : ℕ} {x : α}
    (hd : DLL mkRowFn h none headOpt (A ++ (a, x) :: B)) :
    let cPrev := A.getLast?.map Prod.fst
    let cNext := B.head?.map Prod.fst
    let h1 := updField h cPrev 1 (optPtr cNext)
    let h2 := updField h1 cNext 2 (optPtr cPrev)
    DLL mkRowFn (h2.erase a) none ((A ++ B).head?.map Prod.fst) (A ++ B) := by
  dsimp only
  obtain ⟨_, hnd, hkeys, hlk⟩ := DLL_iff.mp hd
  have hndSplit : (A.map Prod.fst).Nodup ∧ (a ∉ B.map Prod.fst ∧ (B.map Prod.fst).Nodup) ∧
      (∀ y ∈ A.map Prod.fst, y ≠ a ∧ ∀ z ∈ B.map Prod.fst, y ≠ z) := by
    rw [List.map_append, List.map_cons, List.nodup_append] at hnd
    refine ⟨hnd.1, List.nodup_cons.mp hnd.2.1, fun y hy => ⟨hnd.2.2 y hy a (List.Mem.head _),
      fun z hz => hnd.2.2 y hy z (List.Mem.tail _ hz)⟩⟩
  have haNotA : a ∉ A.map Prod.fst := fun hm => (hndSplit.2.2 a hm).1 rfl
  have haNotB : a ∉ B.map Prod.fst := hndSplit.2.1.1
  have hDisAB : ∀ y ∈ A.map Prod.fst, y ∉ B.map Prod.fst := fun y hy hb => (hndSplit.2.2 y hy).2 y hb rfl
  have hndAB : ((A ++ B).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨hndSplit.1, hndSplit.2.1.2, fun y hy z hz => (hndSplit.2.2 y hy).2 z hz⟩
  let cPrev := A.getLast?.map Prod.fst
  let cNext := B.head?.map Prod.fst
  let h1 := updField h cPrev 1 (optPtr cNext)
  let h2 := updField h1 cNext 2 (optPtr cPrev)
  have hkeysOut : (h2.erase a).keys = ((A ++ B).map Prod.fst).toFinset := by
    ext k
    have hmem2 : k ∈ h2.keys ↔ k ∈ ((A ++ (a, x) :: B).map Prod.fst).toFinset := by
      rw [updField_keys, updField_keys, hkeys]
    rw [Finmap.mem_keys, Finmap.mem_erase, ← Finmap.mem_keys, hmem2]
    simp only [List.map_append, List.map_cons, List.toFinset_append, List.toFinset_cons,
      Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro ⟨hne, hA | rfl | hB⟩
      · exact .inl hA
      · exact (hne rfl).elim
      · exact .inr hB
    · rintro (hA | hB)
      · exact ⟨fun e => haNotA (e ▸ hA), .inl hA⟩
      · exact ⟨fun e => haNotB (e ▸ hB), .inr (.inr hB)⟩
  apply DLL_iff.mpr
  refine ⟨rfl, hndAB, hkeysOut, fun i hi => ?_⟩
  have hneA : (A ++ B)[i].1 ≠ a := by
    intro eq
    have hm : a ∈ (A ++ B).map Prod.fst := List.mem_map.mpr ⟨(A ++ B)[i], List.getElem_mem hi, eq⟩
    rw [List.map_append, List.mem_append] at hm
    exact hm.elim haNotA haNotB
  rw [Finmap.lookup_erase_ne hneA]
  by_cases hltA : i < A.length
  · have hiO : i < (A ++ (a, x) :: B).length := by rw [List.length_append]; omega
    have hget : (A ++ B)[i] = A[i] := List.getElem_append_left hltA
    have hgetO : (A ++ (a, x) :: B)[i] = A[i] := List.getElem_append_left hltA
    have hneNext : cNext ≠ some A[i].1 := by
      by_cases hB : B = []
      · simp [cNext, hB]
      · have hBpos : 0 < B.length := List.length_pos_of_ne_nil hB
        have hhd : B.head? = some B[0] := by cases B with | nil => exact (hB rfl).elim | cons _ _ => rfl
        simp only [cNext, hhd, Option.map_some, ne_eq, Option.some.injEq]
        intro eq
        exact hDisAB A[i].1 (List.mem_map.mpr ⟨A[i], List.getElem_mem hltA, rfl⟩)
          (List.mem_map.mpr ⟨B[0], List.getElem_mem hBpos, eq⟩)
    rw [hget, updField_lookup_ne 2 (optPtr cPrev) hneNext]
    have hprevEq : (if _h0 : i = 0 then (none : Option ℕ) else some (A ++ B)[i - 1].1) =
        (if _h0 : i = 0 then none else some (A ++ (a, x) :: B)[i - 1].1) := by
      split_ifs with h0
      · rfl
      · have hlt1 : i - 1 < A.length := by omega
        have hiO1 : i - 1 < (A ++ (a, x) :: B).length := by rw [List.length_append]; omega
        rw [List.getElem_append_left hlt1, List.getElem_append_left hlt1]
    have hlkOrig := hlk i hiO
    rw [hgetO] at hlkOrig
    by_cases hlast : i + 1 = A.length
    · have hAne : A ≠ [] := by intro e; rw [e] at hltA; simp at hltA
      have hcP : cPrev = some A[i].1 := by
        have hgl : A.getLast? = some A[i] := by
          rw [List.getLast?_eq_getLast_of_ne_nil hAne, List.getLast_eq_getElem]; congr 2; omega
        simp [cPrev, hgl]
      have hnxtAB : (A ++ B)[i + 1]?.map Prod.fst = cNext := by
        rw [List.getElem?_append_right (by omega), show i + 1 - A.length = 0 by omega]
        cases B <;> rfl
      change (updField h cPrev 1 (optPtr cNext)).lookup A[i].1 = _
      rw [hcP, updField_lookup_self 1 (optPtr cNext) hlkOrig, hupd1, hnxtAB, hprevEq]
    · have hltS : i + 1 < A.length := by omega
      have hneP : cPrev ≠ some A[i].1 := by
        have hAne : A ≠ [] := by intro e; rw [e] at hltA; simp at hltA
        have hgl : A.getLast? = some A[A.length - 1] := by
          rw [List.getLast?_eq_getLast_of_ne_nil hAne, List.getLast_eq_getElem]
        simp only [cPrev, hgl, Option.map_some, ne_eq, Option.some.injEq]
        intro eq
        have hij := nodup_getElem_inj hndSplit.1 (i := A.length - 1) (j := i) (by simp; omega) (by simp; omega)
          (by simpa using eq)
        omega
      rw [updField_lookup_ne 1 (optPtr cNext) hneP, hlkOrig, hprevEq]
      have hnxtEq : (A ++ B)[i + 1]?.map Prod.fst = (A ++ (a, x) :: B)[i + 1]?.map Prod.fst := by
        rw [List.getElem?_append_left hltS, List.getElem?_append_left hltS]
      rw [hnxtEq]
  · have hi' : i < A.length + B.length := by simpa [List.length_append] using hi
    let j := i - A.length
    have hj : j < B.length := by omega
    have hiO1 : i + 1 < (A ++ (a, x) :: B).length := by rw [List.length_append, List.length_cons]; omega
    have hget : (A ++ B)[i] = B[j] := List.getElem_append_right (by omega)
    have hgetO : (A ++ (a, x) :: B)[i + 1] = B[j] := by
      rw [List.getElem_append_right (by omega)]
      have hidx : i + 1 - A.length = j + 1 := by omega
      simp [hidx]
    have hnePrev : cPrev ≠ some B[j].1 := by
      by_cases hA : A = []
      · simp [cPrev, hA]
      · simp only [cPrev, List.getLast?_eq_getLast_of_ne_nil hA, Option.map_some, ne_eq, Option.some.injEq]
        intro eq
        exact hDisAB (A.getLast hA).1
          (List.mem_map.mpr ⟨A.getLast hA, List.getLast_mem hA, rfl⟩)
          (List.mem_map.mpr ⟨B[j], List.getElem_mem hj, eq.symm⟩)
    have hl1 : h1.lookup B[j].1 = h.lookup B[j].1 := updField_lookup_ne 1 (optPtr cNext) hnePrev
    have hnxtEq : (A ++ B)[i + 1]?.map Prod.fst = (A ++ (a, x) :: B)[i + 2]?.map Prod.fst := by
      rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
      have h1_ : i + 1 - A.length = j + 1 := by omega
      have h2_ : i + 2 - A.length = j + 2 := by omega
      rw [h1_, h2_]; rfl
    have hlkOrig := hlk (i + 1) hiO1
    rw [hgetO] at hlkOrig
    rw [hget]
    by_cases hj0 : j = 0
    · have hBpos : 0 < B.length := by omega
      have hBhd : B.head? = some B[0] := by cases B with | nil => simp at hBpos | cons _ _ => rfl
      have hcN : cNext = some B[j].1 := by simp [cNext, hBhd, hj0]
      have hprevAB : (if _h0 : i = 0 then (none : Option ℕ) else some (A ++ B)[i - 1].1) = cPrev := by
        have hiA : i = A.length := by omega
        by_cases hA : A = []
        · have hi0 : i = 0 := by simp [hiA, hA]
          simp [hi0, cPrev, hA]
        · have hiPos : i ≠ 0 := by have := List.length_pos_of_ne_nil hA; omega
          simp only [hiPos, ↓reduceDIte, cPrev, List.getLast?_eq_getLast_of_ne_nil hA, Option.map_some, Option.some.injEq]
          rw [List.getElem_append_left (by omega), List.getLast_eq_getElem]
          congr 2; omega
      change (updField h1 cNext 2 (optPtr cPrev)).lookup B[j].1 = _
      rw [hcN, updField_lookup_self 2 (optPtr cPrev) (hl1.trans hlkOrig), hupd2, hnxtEq, hprevAB]
    · have hBpos : 0 < B.length := by omega
      have hBhd : B.head? = some B[0] := by cases B with | nil => simp at hBpos | cons _ _ => rfl
      have hneN : cNext ≠ some B[j].1 := by
        simp only [cNext, hBhd, Option.map_some, ne_eq, Option.some.injEq]
        intro eq
        have hij := nodup_getElem_inj hndSplit.2.1.2 (i := 0) (j := j) (by simp; omega) (by simp; omega)
          (by simpa using eq)
        omega
      rw [updField_lookup_ne 2 (optPtr cPrev) hneN, hl1, hlkOrig, hnxtEq]
      have hiO0 : i < (A ++ (a, x) :: B).length := by rw [List.length_append, List.length_cons]; omega
      have hprevEq : (if _h0 : i = 0 then (none : Option ℕ) else some (A ++ B)[i - 1].1) =
          (if _h0 : i + 1 = 0 then none else some (A ++ (a, x) :: B)[i + 1 - 1].1) := by
        have hiPos : i ≠ 0 := by omega
        simp only [hiPos, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, Nat.add_sub_cancel]
        rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        have hk : i - A.length = (i - 1 - A.length) + 1 := by omega
        simp only [hk, List.getElem_cons_succ]
      rw [hprevEq]

/-- Splicing a fresh segment `S` (with DLL heap `segH`, disjoint from `h`) between `A` and `B`
in an existing DLL `DLL mkRowFn h none headOpt (A ++ B)`! -/
theorem DLL.splice_between {α : Type} {mkRowFn : α → Option ℕ → Option ℕ → Fin 10 → Word}
    (hupd1 : ∀ x n n' p, Function.update (mkRowFn x n p) 1 (optPtr n') = mkRowFn x n' p)
    (hupd2 : ∀ x n p p', Function.update (mkRowFn x n p) 2 (optPtr p') = mkRowFn x n p')
    {h segH : Rows 10} {headOpt segHead : Option ℕ} {A S B : List (ℕ × α)}
    (hdAB : DLL mkRowFn h none headOpt (A ++ B))
    (hdS : DLL mkRowFn segH (A.getLast?.map Prod.fst) segHead S)
    (hdis : h.Disjoint segH) :
    let cPrev := A.getLast?.map Prod.fst
    let cNext := B.head?.map Prod.fst
    let segLast := S.getLast?.map Prod.fst
    let hA := segHead.elim h (fun sh => updField h cPrev 1 (.ptr sh))
    let hS := cNext.elim segH (fun na => updField segH segLast 1 (.ptr na))
    let hAB := segLast.elim hA (fun sl => updField hA cNext 2 (.ptr sl))
    DLL mkRowFn (hAB ∪ hS) none ((A ++ S ++ B).head?.map Prod.fst) (A ++ S ++ B) := by
  dsimp only
  obtain ⟨_, hndAB, hkeysAB, hlkAB⟩ := DLL_iff.mp hdAB
  obtain ⟨hHeadS, hndS, hkeysS, hlkS⟩ := DLL_iff.mp hdS
  have hDisKeys : Disjoint ((A ++ B).map Prod.fst).toFinset (S.map Prod.fst).toFinset := by
    rw [← hkeysAB, ← hkeysS]; exact rows_disjoint_iff_keys.mp hdis
  have hDisList : ∀ y ∈ (A ++ B).map Prod.fst, y ∉ S.map Prod.fst := fun y hy hs =>
    Finset.disjoint_left.mp hDisKeys (List.mem_toFinset.mpr hy) (List.mem_toFinset.mpr hs)
  have hndSplitAB : (A.map Prod.fst).Nodup ∧ (B.map Prod.fst).Nodup ∧
      ∀ y ∈ A.map Prod.fst, ∀ z ∈ B.map Prod.fst, y ≠ z := by
    rw [List.map_append, List.nodup_append] at hndAB; exact hndAB
  have hDisAB : ∀ y ∈ A.map Prod.fst, y ∉ B.map Prod.fst := fun y hy hb => hndSplitAB.2.2 y hy y hb rfl
  have hndOut : ((A ++ S ++ B).map Prod.fst).Nodup := by
    rw [List.map_append, List.map_append, List.nodup_append]
    refine ⟨List.nodup_append.mpr ⟨hndSplitAB.1, hndS, fun x hx y hy eq =>
        hDisList x (by rw [List.map_append, List.mem_append]; exact .inl hx) (eq ▸ hy)⟩,
      hndSplitAB.2.1, fun x hx y hy eq => ?_⟩
    rcases List.mem_append.mp hx with hA | hS_
    · exact hndSplitAB.2.2 x hA y hy eq
    · exact hDisList y (by rw [List.map_append, List.mem_append]; exact .inr hy) (eq ▸ hS_)
  let cPrev := A.getLast?.map Prod.fst
  let cNext := B.head?.map Prod.fst
  let segLast := S.getLast?.map Prod.fst
  let hA := segHead.elim h (fun sh => updField h cPrev 1 (.ptr sh))
  let hS := cNext.elim segH (fun na => updField segH segLast 1 (.ptr na))
  let hAB := segLast.elim hA (fun sl => updField hA cNext 2 (.ptr sl))
  have hkA : hA.keys = h.keys := by dsimp only [hA]; cases segHead <;> simp
  have hkAB : hAB.keys = h.keys := by dsimp only [hAB]; cases segLast <;> simp [hkA]
  have hkS : hS.keys = segH.keys := by dsimp only [hS]; cases cNext <;> simp
  change DLL mkRowFn (hAB ∪ hS) none ((A ++ S ++ B).head?.map Prod.fst) (A ++ S ++ B)
  by_cases hSnil : S = []
  · subst hSnil
    have hsh : segHead = none := by rw [hHeadS]; rfl
    have hsl : segLast = none := rfl
    have hABeq : hAB = h := by simp [hAB, hA, hsh, hsl]
    have hseg0 : segH = ∅ := by obtain ⟨_, rfl⟩ := hdS; rfl
    have hSeq : hS = ∅ := by dsimp only [hS]; cases cNext <;> simp [hsl, hseg0]
    have hu : hAB ∪ hS = h := by
      rw [hABeq, hSeq]; apply Finmap.ext_lookup; intro k
      by_cases m : k ∈ h
      · exact Finmap.lookup_union_left m
      · rw [Finmap.lookup_union_right m, Finmap.lookup_empty, Finmap.lookup_eq_none.mpr m]
    rw [hu, List.append_nil]
    have hhAB : headOpt = (A ++ B).head?.map Prod.fst := hdAB.head_eq
    rwa [← hhAB]
  · have hSpos : 0 < S.length := List.length_pos_of_ne_nil hSnil
    have hShd : S.head? = some S[0] := by cases S with | nil => exact (hSnil rfl).elim | cons _ _ => rfl
    have hshSome : segHead = some S[0].1 := by rw [hHeadS, hShd]; rfl
    have hslSome : segLast = some (S.getLast hSnil).1 := by
      simp [segLast, List.getLast?_eq_getLast_of_ne_nil hSnil]
    have hkeysOut : (hAB ∪ hS).keys = ((A ++ S ++ B).map Prod.fst).toFinset := by
      rw [Finmap.keys_union, hkAB, hkS, hkeysAB, hkeysS]
      ext k; simp only [Finset.mem_union, List.map_append, List.toFinset_append, List.mem_toFinset]; tauto
    apply DLL_iff.mpr
    refine ⟨rfl, hndOut, hkeysOut, fun i hi => ?_⟩
    have hi' : i < A.length + S.length + B.length := by rw [List.length_append, List.length_append] at hi; exact hi
    by_cases hltA : i < A.length
    · have hget : (A ++ S ++ B)[i] = A[i] := by
        rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hltA]
      have hmAB : A[i].1 ∈ hAB := Finmap.mem_keys.mp (hkAB ▸ hkeysAB ▸ List.mem_toFinset.mpr
        (by rw [List.map_append, List.mem_append]; exact .inl (List.mem_map.mpr ⟨A[i], List.getElem_mem hltA, rfl⟩)))
      rw [hget, Finmap.lookup_union_left hmAB]
      have hneNext : cNext ≠ some A[i].1 := by
        by_cases hB : B = []
        · simp [cNext, hB]
        · have hBpos : 0 < B.length := List.length_pos_of_ne_nil hB
          have hBhd : B.head? = some B[0] := by cases B with | nil => exact (hB rfl).elim | cons _ _ => rfl
          simp only [cNext, hBhd, Option.map_some, ne_eq, Option.some.injEq]
          intro eq
          exact hDisAB A[i].1 (List.mem_map.mpr ⟨A[i], List.getElem_mem hltA, rfl⟩)
            (List.mem_map.mpr ⟨B[0], List.getElem_mem hBpos, eq⟩)
      have hlAB : hAB.lookup A[i].1 = hA.lookup A[i].1 := by
        dsimp only [hAB]; rw [hslSome]; exact updField_lookup_ne 2 _ hneNext
      rw [hlAB]
      have hiAB : i < (A ++ B).length := by rw [List.length_append]; omega
      have hprevEq : (if _h0 : i = 0 then (none : Option ℕ) else some (A ++ S ++ B)[i - 1].1) =
          (if _h0 : i = 0 then none else some (A ++ B)[i - 1].1) := by
        split_ifs with h0
        · rfl
        · have hlt1 : i - 1 < A.length := by omega
          rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_left hlt1,
            List.getElem_append_left hlt1]
      have hlkO := hlkAB i hiAB
      rw [List.getElem_append_left hltA] at hlkO
      by_cases hlast : i + 1 = A.length
      · have hAne : A ≠ [] := by intro e; rw [e] at hltA; simp at hltA
        have hcP : cPrev = some A[i].1 := by
          have hgl : A.getLast? = some A[i] := by
            rw [List.getLast?_eq_getLast_of_ne_nil hAne, List.getLast_eq_getElem]; congr 2; omega
          simp [cPrev, hgl]
        have hnxtS : (A ++ S ++ B)[i + 1]?.map Prod.fst = some S[0].1 := by
          rw [List.append_assoc, List.getElem?_append_right (by omega), show i + 1 - A.length = 0 by omega,
            List.getElem?_append_left hSpos, List.getElem?_eq_getElem hSpos]
          rfl
        change (segHead.elim h (fun sh => updField h cPrev 1 (.ptr sh))).lookup A[i].1 = _
        rw [hshSome, Option.elim_some, hcP, updField_lookup_self 1 (.ptr S[0].1) hlkO]
        have hup := hupd1 A[i].2 ((A ++ B)[i + 1]?.map Prod.fst) (some S[0].1) (if _h0 : i = 0 then none else some (A ++ B)[i - 1].1)
        simp only [optPtr] at hup
        rw [hup, hnxtS, hprevEq]
      · have hltS : i + 1 < A.length := by omega
        have hneP : cPrev ≠ some A[i].1 := by
          have hAne : A ≠ [] := by intro e; rw [e] at hltA; simp at hltA
          have hgl : A.getLast? = some A[A.length - 1] := by
            rw [List.getLast?_eq_getLast_of_ne_nil hAne, List.getLast_eq_getElem]
          simp only [cPrev, hgl, Option.map_some, ne_eq, Option.some.injEq]
          intro eq
          have hij := nodup_getElem_inj hndSplitAB.1 (i := A.length - 1) (j := i) (by simp; omega) (by simp; omega)
            (by simpa using eq)
          omega
        change (segHead.elim h (fun sh => updField h cPrev 1 (.ptr sh))).lookup A[i].1 = _
        rw [hshSome, Option.elim_some, updField_lookup_ne 1 _ hneP, hlkO, hprevEq]
        have hnxtEq : (A ++ S ++ B)[i + 1]?.map Prod.fst = (A ++ B)[i + 1]?.map Prod.fst := by
          rw [List.append_assoc, List.getElem?_append_left hltS, List.getElem?_append_left hltS]
        rw [hnxtEq]
    · by_cases hltAS : i < A.length + S.length
      · let k := i - A.length
        have hk : k < S.length := by omega
        have hget : (A ++ S ++ B)[i] = S[k] := by
          rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
        have hnotAB : S[k].1 ∉ hAB := by
          intro hm
          have hmk : S[k].1 ∈ ((A ++ B).map Prod.fst) := List.mem_toFinset.mp (hkeysAB ▸ hkAB ▸ Finmap.mem_keys.mpr hm)
          exact hDisList S[k].1 hmk (List.mem_map.mpr ⟨S[k], List.getElem_mem hk, rfl⟩)
        rw [hget, Finmap.lookup_union_right hnotAB]
        have hprevS : (if _h0 : i = 0 then (none : Option ℕ) else some (A ++ S ++ B)[i - 1].1) =
            (if _h0 : k = 0 then cPrev else some S[k - 1].1) := by
          by_cases hk0 : k = 0
          · have hiA : i = A.length := by omega
            simp only [hk0, ↓reduceDIte]
            by_cases hA_ : A = []
            · have hi0 : i = 0 := by simp [hiA, hA_]
              simp [hi0, cPrev, hA_]
            · have hiPos : i ≠ 0 := by have := List.length_pos_of_ne_nil hA_; omega
              simp only [hiPos, ↓reduceDIte, cPrev, List.getLast?_eq_getLast_of_ne_nil hA_, Option.map_some, Option.some.injEq]
              rw [List.getElem_append_left (by rw [List.length_append]; omega),
                List.getElem_append_left (by omega), List.getLast_eq_getElem]
              have hidx : i - 1 = A.length - 1 := by omega
              simp only [hidx]
          · have hiPos : i ≠ 0 := by omega
            simp only [hiPos, hk0, ↓reduceDIte]
            rw [List.getElem_append_left (by rw [List.length_append]; omega), List.getElem_append_right (by omega)]
            have hidx : i - 1 - A.length = k - 1 := by omega
            simp only [hidx]
        by_cases hlastS : k + 1 = S.length
        · have hslEq : segLast = some S[k].1 := by
            simp only [segLast, List.getLast?_eq_getLast_of_ne_nil hSnil, Option.map_some, Option.some.injEq]
            rw [List.getLast_eq_getElem]; congr 2; omega
          have hlkO := hlkS k hk
          have hnxtSB : (A ++ S ++ B)[i + 1]?.map Prod.fst = cNext := by
            rw [List.getElem?_append_right (by rw [List.length_append]; omega),
              show i + 1 - (A ++ S).length = 0 by rw [List.length_append]; omega]
            cases B <;> rfl
          change (cNext.elim segH (fun na => updField segH segLast 1 (.ptr na))).lookup S[k].1 = _
          cases hcN : cNext with
          | none =>
            have hSnone : S[k + 1]? = none := List.getElem?_eq_none (by omega)
            rw [Option.elim_none, hlkO, hSnone, hnxtSB, hprevS, hcN]; rfl
          | some na =>
            rw [Option.elim_some, hslEq, updField_lookup_self 1 (.ptr na) hlkO]
            have hup := hupd1 S[k].2 (S[k + 1]?.map Prod.fst) (some na) (if _h0 : k = 0 then cPrev else some S[k - 1].1)
            simp only [optPtr] at hup
            rw [hup, hnxtSB, hprevS, hcN]
        · have hklt : k + 1 < S.length := by omega
          have hneSL : segLast ≠ some S[k].1 := by
            simp only [segLast, List.getLast?_eq_getLast_of_ne_nil hSnil, Option.map_some, ne_eq, Option.some.injEq]
            rw [List.getLast_eq_getElem]
            intro eq
            have hij := nodup_getElem_inj hndS (i := S.length - 1) (j := k) (by simp; omega) (by simp; omega)
              (by simpa using eq)
            omega
          have hlS : hS.lookup S[k].1 = segH.lookup S[k].1 := by
            dsimp only [hS]; cases cNext with | none => rfl | some na => exact updField_lookup_ne 1 _ hneSL
          rw [hlS, hlkS k hk, hprevS]
          have hnxtEq : (A ++ S ++ B)[i + 1]?.map Prod.fst = S[k + 1]?.map Prod.fst := by
            rw [List.getElem?_append_left (by rw [List.length_append]; omega),
              List.getElem?_append_right (by omega)]
            congr 2; omega
          rw [hnxtEq]
      · let j := i - (A.length + S.length)
        have hj : j < B.length := by omega
        have hget : (A ++ S ++ B)[i] = B[j] := by
          rw [List.getElem_append_right (by rw [List.length_append]; omega)]
          simp [List.length_append, j]
        have hmAB : B[j].1 ∈ hAB := Finmap.mem_keys.mp (hkAB ▸ hkeysAB ▸ List.mem_toFinset.mpr
          (by rw [List.map_append, List.mem_append]; exact .inr (List.mem_map.mpr ⟨B[j], List.getElem_mem hj, rfl⟩)))
        rw [hget, Finmap.lookup_union_left hmAB]
        have hnePrev : cPrev ≠ some B[j].1 := by
          by_cases hA_ : A = []
          · simp [cPrev, hA_]
          · simp only [cPrev, List.getLast?_eq_getLast_of_ne_nil hA_, Option.map_some, ne_eq, Option.some.injEq]
            intro eq
            exact hDisAB (A.getLast hA_).1
              (List.mem_map.mpr ⟨A.getLast hA_, List.getLast_mem hA_, rfl⟩)
              (List.mem_map.mpr ⟨B[j], List.getElem_mem hj, eq.symm⟩)
        have hlA : hA.lookup B[j].1 = h.lookup B[j].1 := by
          dsimp only [hA]; rw [hshSome]; exact updField_lookup_ne 1 _ hnePrev
        have hnxtEq : (A ++ S ++ B)[i + 1]?.map Prod.fst = (A ++ B)[A.length + j + 1]?.map Prod.fst := by
          rw [List.getElem?_append_right (by rw [List.length_append]; omega),
            List.getElem?_append_right (by omega)]
          congr 2; rw [List.length_append]; omega
        have hABj : A.length + j < (A ++ B).length := by rw [List.length_append]; omega
        have hlkO := hlkAB (A.length + j) hABj
        have hgetAB : (A ++ B)[A.length + j] = B[j] := by
          rw [List.getElem_append_right (by omega)]; simp
        rw [hgetAB] at hlkO
        have hBpos : 0 < B.length := by omega
        have hBhd : B.head? = some B[0] := by cases B with | nil => simp at hBpos | cons _ _ => rfl
        by_cases hj0 : j = 0
        · have hcN : cNext = some B[j].1 := by simp [cNext, hBhd, hj0]
          have hprevB : (if _h0 : i = 0 then (none : Option ℕ) else some (A ++ S ++ B)[i - 1].1) = segLast := by
            have hiPos : i ≠ 0 := by omega
            simp only [hiPos, ↓reduceDIte, hslSome, Option.some.injEq]
            rw [List.getElem_append_left (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega), List.getLast_eq_getElem]
            congr 2; omega
          change (segLast.elim hA (fun sl => updField hA cNext 2 (.ptr sl))).lookup B[j].1 = _
          rw [hslSome, Option.elim_some, hcN, updField_lookup_self 2 _ (hlA.trans hlkO)]
          have hup := hupd2 B[j].2 ((A ++ B)[A.length + j + 1]?.map Prod.fst)
            (if _h0 : A.length + j = 0 then none else some (A ++ B)[A.length + j - 1].1)
            (some (S.getLast hSnil).1)
          simp only [optPtr] at hup
          rw [hup, hnxtEq, hprevB, hslSome]
        · have hneN : cNext ≠ some B[j].1 := by
            simp only [cNext, hBhd, Option.map_some, ne_eq, Option.some.injEq]
            intro eq
            have hij := nodup_getElem_inj hndSplitAB.2.1 (i := 0) (j := j) (by simp; omega) (by simp; omega)
              (by simpa using eq)
            omega
          have hlAB : hAB.lookup B[j].1 = hA.lookup B[j].1 := by
            dsimp only [hAB]; rw [hslSome]; exact updField_lookup_ne 2 _ hneN
          rw [hlAB, hlA, hlkO, hnxtEq]
          have hprevEq : (if _h0 : i = 0 then (none : Option ℕ) else some (A ++ S ++ B)[i - 1].1) =
              (if _h0 : A.length + j = 0 then none else some (A ++ B)[A.length + j - 1].1) := by
            have hiPos : i ≠ 0 := by omega
            have hjPos : A.length + j ≠ 0 := by omega
            simp only [hiPos, hjPos, ↓reduceDIte]
            rw [List.getElem_append_right (by rw [List.length_append]; omega),
              List.getElem_append_right (by omega)]
            have hidx : i - 1 - (A ++ S).length = A.length + j - 1 - A.length := by rw [List.length_append]; omega
            simp only [hidx]
          rw [hprevEq]

/-! ### `TreeRep` Algebraic Lemmas (`above` updates, `Packet10`, visible lookup, side test) -/

/-- Updating `above` at the handle `b = t.handleOf q` of a visible vertex `q ∈ vertexFinset t.pts`:
mutates ONLY `e[7]` (inside `entryRows`) when `t` is a fork (`topIn b = some e`), and performs
ZERO heap writes when `t` is a leaf (`topIn b = none`)! -/
theorem TreeRep.update_above {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
    {th : Rows 10}
    (hv : t.Valid M)
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th)
    {q : Point} (hq : q ∈ vertexFinset t.pts) (newAb : Option ℕ) :
    let b := t.handleOf q
    let th' := updField th (topIn b) 7 (optPtr newAb)
    th'.keys = th.keys ∧
    TreeRep M f t rNode (Function.update above b newAb) topIn leafMap headOpt th' := by
  dsimp only
  refine ⟨updField_keys .., ?_⟩
  cases hr with
  | @leaf xs cells _ _ _ cellRows hMatch hDll hNotIn hAbove =>
    rw [updField_none]
    refine TreeRep.leaf xs cells rNode (Function.update above _ newAb) headOpt cellRows
      hMatch hDll hNotIn ?_
    intro b' hb'
    by_cases eq : b' = (TNode.leaf (M := M) xs).handleOf q
    · exact ⟨q, hq, eq.symm⟩
    · simp only [Function.update_of_ne eq] at hb'; exact hAbove b' hb'
  | @fork isProper fl fr l r dir loc phiM ownM _ lNode rNode_ _ topL topR leafL leafR
      headL headR _ leftHeap rightHeap entryRows entries hEntries hDll hEntryAddr
      hLeft hRight hDisLR hDisML hDisMR hDisEL hDisER hDisEM hNotIn hAbove =>
    let t0 : TNode M := .fork l r dir loc phiM ownM
    let b := t0.handleOf q
    have hqU : q ∈ UpperChain (l.pts ∪ r.pts) :=
      mem_upperChain.mpr (mem_vertexFinset.mp (by simpa [TNode.pts_fork] using hq))
    have hNewAbProp : ∀ b', Function.update above b newAb b' ≠ none →
        ∃ q' ∈ vertexFinset (l.pts ∪ r.pts), t0.handleOf q' = b' := by
      intro b' hb'
      by_cases eq : b' = b
      · exact ⟨q, by simpa [TNode.pts_fork] using hq, eq.symm⟩
      · simp only [Function.update_of_ne eq] at hb'; exact hAbove b' hb'
    cases hfind : entries.find? (fun eq_ => t0.handleOf eq_.2 == b) with
    | none =>
      obtain ⟨a, ha⟩ := hEntryAddr q hqU
      have hfalse := List.find?_eq_none.mp hfind (a, q) ha
      simp [b] at hfalse
    | some eq_ =>
      obtain ⟨e, q'⟩ := eq_
      have hmemE : (e, q') ∈ entries := List.mem_of_find?_eq_some hfind
      have hbe : t0.handleOf q' = b := beq_iff_eq.mp (by simpa using List.find?_some hfind)
      have hq'V : q' ∈ vertexFinset t0.pts := by
        rw [TNode.pts_fork]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hEntries ▸ List.mem_map_of_mem hmemE))
      have hqq' : q' = q := hv.handleOf_injOn (Finset.mem_coe.mpr hq'V) (Finset.mem_coe.mpr hq) hbe
      subst q'
      have heInE : e ∈ entryRows :=
        Finmap.mem_keys.mp (hDll.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmemE))
      have hneF : e ≠ rNode := fun h => hNotIn (h ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE))))))
      obtain ⟨row, hlkE⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr heInE)
      obtain ⟨q2, n, p, hmem2, hrowEq, _, _⟩ := hDll.lookup_mem hlkE
      have hq2Eq : q2 = q := by
        obtain ⟨_, hndE, _, _⟩ := DLL_iff.mp hDll
        obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem hmemE
        obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hmem2
        have hij := nodup_getElem_inj hndE (i := i1) (j := i2) (by simpa using hi1) (by simpa using hi2)
          (by simp [h1, h2])
        subst hij; exact (Prod.mk.inj (h2.symm.trans h1)).2
      subst q2
      let entryRows' := entryRows.insert e (Function.update row 7 (optPtr newAb))
      have hkeysE' : entryRows'.keys = entryRows.keys := by
        rw [keys_insert_eq, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr heInE)]
      have hUpdRow : Function.update row 7 (optPtr newAb) =
          locEntryRow b n p (loc.locate q) rNode (decide (q ∈ vertexFinset r.pts))
            (if decide (q ∈ vertexFinset r.pts) then topR b else topL b) (Function.update above b newAb b) := by
        rw [hrowEq]; funext k; fin_cases k <;> simp [locEntryRow, mkRow, b, t0]
      have hDll' : DLL (fun qx nx px =>
          let bx := t0.handleOf qx
          let sx := decide (qx ∈ vertexFinset r.pts)
          let bel := if sx then topR bx else topL bx
          locEntryRow bx nx px (loc.locate qx) rNode sx bel (Function.update above b newAb bx))
          entryRows' none headOpt entries := by
        have hDll1 := hDll.update_point hmemE (hrowEq ▸ hlkE)
          (f2 := fun qx nx px =>
            let bx := t0.handleOf qx
            let sx := decide (qx ∈ vertexFinset r.pts)
            let bel := if sx then topR bx else topL bx
            locEntryRow bx nx px (loc.locate qx) rNode sx bel (Function.update above b newAb bx))
          (fun y hy hne n' p' => by
            have hyV : y.2 ∈ vertexFinset t0.pts := by
              rw [TNode.pts_fork]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hEntries ▸ List.mem_map_of_mem hy))
            have hneB : t0.handleOf y.2 ≠ b := by
              intro eq
              have hyq : y.2 = q := hv.handleOf_injOn (Finset.mem_coe.mpr hyV) (Finset.mem_coe.mpr hq) eq
              have hndQ : (entries.map Prod.snd).Nodup := by
                rw [hEntries]; exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
              obtain ⟨i1, hi1, h1⟩ := List.getElem_of_mem hy
              obtain ⟨i2, hi2, h2⟩ := List.getElem_of_mem hmemE
              have hij := nodup_getElem_inj hndQ (i := i1) (j := i2) (by simpa using hi1) (by simpa using hi2)
                (by simp [h1, h2, hyq])
              subst hij; exact hne (congrArg Prod.fst (h1.symm.trans h2))
            simp only [Function.update_of_ne hneB]; rfl)
          (fun n' p' hsame => by
            have h1 : optPtr n' = optPtr n := by simpa [locEntryRow, mkRow] using congrFun hsame 1
            have h2 : optPtr p' = optPtr p := by simpa [locEntryRow, mkRow] using congrFun hsame 2
            funext k; fin_cases k <;> simp [locEntryRow, mkRow, h1, h2])
        simpa only [entryRows', hUpdRow] using hDll1
      have hTopEq : (match entries.find? (fun eq_ => t0.handleOf eq_.2 == b) with
          | some eq_ => some eq_.1
          | none => if b ∈ l.addrs then topL b else topR b) = some e := by
        simp [hfind]
      have hHeapEq : updField ((entryRows ∪ ownM ∪ leftHeap ∪ rightHeap).insert rNode
            (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt lNode rNode_ dir))
            (some e) 7 (optPtr newAb) =
          (entryRows' ∪ ownM ∪ leftHeap ∪ rightHeap).insert rNode
            (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt lNode rNode_ dir) := by
        have hlkFull : ((entryRows ∪ ownM ∪ leftHeap ∪ rightHeap).insert rNode
            (forkNodeRow isProper (UpperChain (l.pts ∪ r.pts)).length headOpt lNode rNode_ dir)).lookup e = some row := by
          rw [Finmap.lookup_insert_of_ne _ hneF,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heInE)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl heInE)),
            Finmap.lookup_union_left heInE, hlkE]
        dsimp only [updField]; rw [hlkFull]
        apply Finmap.ext_lookup; intro x
        by_cases hxF : x = rNode
        · subst hxF; rw [Finmap.lookup_insert_of_ne _ hneF.symm, Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ hxF]
          by_cases hxE : x = e
          · subst x
            have hm' : e ∈ entryRows' := Finmap.mem_insert.mpr (.inl rfl)
            rw [Finmap.lookup_insert,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl hm')))),
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hm')),
              Finmap.lookup_union_left hm', Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ hxE, Finmap.lookup_insert_of_ne _ hxF]
            by_cases h1 : x ∈ entryRows
            · have h1' : x ∈ entryRows' := Finmap.mem_insert.mpr (.inr h1)
              rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1')))),
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1')), Finmap.lookup_union_left h1',
                Finmap.lookup_insert_of_ne _ hxE]
            · have h1' : x ∉ entryRows' := fun m => (Finmap.mem_insert.mp m).elim hxE h1
              by_cases h2 : x ∈ ownM
              · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h2)))),
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h2)), Finmap.lookup_union_right h1']
              · by_cases h3 : x ∈ leftHeap
                · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
                    Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1 h2),
                    Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h3)),
                    Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim h1' h2)]
                · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1 h2) h3),
                    Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim (fun m2 => (Finmap.mem_union.mp m2).elim h1' h2) h3)]
      change TreeRep M (.branch isProper fl fr) t0 rNode (Function.update above b newAb) _ _ headOpt
        (updField _ (match entries.find? (fun eq_ => t0.handleOf eq_.2 == b) with
          | some eq_ => some eq_.1
          | none => if b ∈ l.addrs then topL b else topR b) 7 (optPtr newAb))
      rw [hTopEq, hHeapEq]
      exact TreeRep.fork isProper fl fr l r dir loc phiM ownM rNode lNode rNode_
        (Function.update above b newAb) topL topR leafL leafR headL headR headOpt
        leftHeap rightHeap entryRows' entries hEntries hDll' hEntryAddr hLeft hRight
        hDisLR hDisML hDisMR
        (by rw [rows_disjoint_iff_keys, hkeysE', ← rows_disjoint_iff_keys]; exact hDisEL)
        (by rw [rows_disjoint_iff_keys, hkeysE', ← rows_disjoint_iff_keys]; exact hDisER)
        (by rw [rows_disjoint_iff_keys, hkeysE', ← rows_disjoint_iff_keys]; exact hDisEM)
        (by intro hm; apply hNotIn; rw [← Finmap.mem_keys] at hm ⊢; simp only [Finmap.keys_union, hkeysE'] at hm ⊢; exact hm)
        hNewAbProp

theorem TreeRep.packet10 {M : PhysMerger} {f : Form} {t : TNode M} {rNode : ℕ}
    {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
    {th : Rows 10} (hv : t.Valid M)
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th)
    {intDir : Directory} (hdir : ∀ q ∈ vertexFinset t.pts, intDir.base q = t.handleOf q) :
    ∃ addrs : List ℕ, addrs.Nodup ∧
      (∀ a ∈ addrs, a ∈ th.keys) ∧
      Packet10 intDir th (optPtr headOpt) (UpperChain t.pts) addrs := by
  have liftPkt : ∀ {h1 h2 : Rows 10} {w : Word} {ps : List Point} {as_ : List ℕ},
      Packet10 intDir h1 w ps as_ →
      (∀ a ∈ as_, h2.lookup a = h1.lookup a) →
      Packet10 intDir h2 w ps as_ := by
    intro h1 h2 w ps as_ hp heq
    induction ps generalizing w as_ with
    | nil => cases as_ with | nil => exact hp | cons _ _ => exact hp.elim
    | cons q qs ih =>
      cases as_ with
      | nil => exact hp.elim
      | cons a rest =>
        obtain ⟨rfl, row, lk, r0, tail⟩ := hp
        exact ⟨rfl, row, (heq a (List.Mem.head _)).trans lk, r0, ih tail (fun b hb => heq b (List.Mem.tail _ hb))⟩
  cases hr with
  | @leaf xs cells _ _ _ cellRows hMatch hDll hNotIn _ =>
    have hpt : cells.map (fun ce => ce.2.2) = UpperChain (TNode.leaf (M := M) xs).pts := by
      rw [TNode.pts_leaf, ← hv.1, ← hMatch, List.map_map]; rfl
    have hEqDir : ∀ ce ∈ cells, intDir.base ce.2.2 = ce.2.1 := by
      intro ce hce
      have hqV : ce.2.2 ∈ vertexFinset (TNode.leaf (M := M) xs).pts :=
        mem_vertexFinset.mpr (mem_upperChain.mp (hpt ▸ List.mem_map_of_mem hce))
      have heq := hv.handleOf_eq hqV (by rw [TNode.elems]; exact List.mem_toFinset.mpr (hMatch ▸ List.mem_map_of_mem hce))
      rw [hdir ce.2.2 hqV, heq]
    have hpktCell : Packet10 intDir cellRows (optPtr headOpt) (cells.map (fun ce => ce.2.2)) (cells.map Prod.fst) := by
      have aux : ∀ (pre : Option ℕ) (hd : Option ℕ) (cs : List (ℕ × Elem)) (ch : Rows 10),
          DLL (fun e n p => leafCellRow e.1 n p) ch pre hd cs →
          (∀ ce ∈ cs, intDir.base ce.2.2 = ce.2.1) →
          Packet10 intDir ch (optPtr hd) (cs.map (fun ce => ce.2.2)) (cs.map Prod.fst) := by
        intro pre hd cs ch hdc hEq
        induction cs generalizing pre hd ch with
        | nil => obtain ⟨rfl, _⟩ := hdc; rfl
        | cons ce rest ih =>
          obtain ⟨rfl, restH, hnot, rfl, hrest⟩ := hdc
          refine ⟨rfl, leafCellRow ce.2.1 (rest.head?.map Prod.fst) pre, Finmap.lookup_insert _,
            by simp [leafCellRow, mkRow, hEq ce (List.Mem.head _)], ?_⟩
          have htail := ih (some ce.1) (rest.head?.map Prod.fst) restH hrest (fun x hx => hEq x (List.Mem.tail _ hx))
          apply liftPkt htail
          intro b hb
          have hne : b ≠ ce.1 := fun e => hnot (Finmap.mem_keys.mp (hrest.keys_eq.1 ▸ List.mem_toFinset.mpr (e ▸ hb)))
          exact Finmap.lookup_insert_of_ne _ hne
      exact aux none headOpt cells cellRows hDll hEqDir
    rw [hpt] at hpktCell
    refine ⟨cells.map Prod.fst, hDll.keys_eq.2, fun a ha => ?_, ?_⟩
    · rw [keys_insert_eq]; exact Finset.mem_insert_of_mem (hDll.keys_eq.1 ▸ List.mem_toFinset.mpr ha)
    · apply liftPkt hpktCell
      intro a ha
      have hne : a ≠ rNode := fun e => hNotIn (Finmap.mem_keys.mp (hDll.keys_eq.1 ▸ List.mem_toFinset.mpr (e ▸ ha)))
      exact Finmap.lookup_insert_of_ne _ hne
  | @fork isProper fl fr l r dir loc phiM ownM _ lNode rNode_ _ topL topR leafL leafR
      headL headR _ leftHeap rightHeap entryRows entries hEntries hDll _ _ _
      _ _ _ _ _ _ hNotIn _ =>
    have hpktE : Packet10 intDir entryRows (optPtr headOpt) (entries.map Prod.snd) (entries.map Prod.fst) := by
      have aux : ∀ (pre : Option ℕ) (hd : Option ℕ) (es : List (ℕ × Point)) (eh : Rows 10),
          DLL (fun q n p =>
            let b := (TNode.fork l r dir loc phiM ownM).handleOf q
            let side := decide (q ∈ vertexFinset r.pts)
            let below := if side then topR b else topL b
            locEntryRow b n p (loc.locate q) rNode side below (above b)) eh pre hd es →
          (∀ eq_ ∈ es, intDir.base eq_.2 = (TNode.fork l r dir loc phiM ownM).handleOf eq_.2) →
          Packet10 intDir eh (optPtr hd) (es.map Prod.snd) (es.map Prod.fst) := by
        intro pre hd es eh hde hEq
        induction es generalizing pre hd eh with
        | nil => obtain ⟨rfl, _⟩ := hde; rfl
        | cons eq_ rest ih =>
          obtain ⟨rfl, restH, hnot, rfl, hrest⟩ := hde
          refine ⟨rfl, _, Finmap.lookup_insert _, by simp [locEntryRow, mkRow, hEq eq_ (List.Mem.head _)], ?_⟩
          have htail := ih (some eq_.1) (rest.head?.map Prod.fst) restH hrest (fun x hx => hEq x (List.Mem.tail _ hx))
          apply liftPkt htail
          intro b hb
          have hne : b ≠ eq_.1 := fun e => hnot (Finmap.mem_keys.mp (hrest.keys_eq.1 ▸ List.mem_toFinset.mpr (e ▸ hb)))
          exact Finmap.lookup_insert_of_ne _ hne
      apply aux none headOpt entries entryRows hDll
      intro eq_ heq
      have hqV : eq_.2 ∈ vertexFinset (TNode.fork l r dir loc phiM ownM).pts := by
        rw [TNode.pts_fork]; exact mem_vertexFinset.mpr (mem_upperChain.mp (hEntries ▸ List.mem_map_of_mem heq))
      exact hdir eq_.2 hqV
    rw [hEntries, ← TNode.pts_fork] at hpktE
    refine ⟨entries.map Prod.fst, hDll.keys_eq.2, fun a ha => ?_, ?_⟩
    · rw [keys_insert_eq]; exact Finset.mem_insert_of_mem (by simp [Finmap.keys_union, hDll.keys_eq.1, ha])
    · apply liftPkt hpktE
      intro a ha
      have haE : a ∈ entryRows := Finmap.mem_keys.mp (hDll.keys_eq.1 ▸ List.mem_toFinset.mpr ha)
      have hne : a ≠ rNode := fun e => hNotIn (e ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl haE))))))
      rw [Finmap.lookup_insert_of_ne _ hne,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl haE)))),
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl haE)),
        Finmap.lookup_union_left haE]

theorem TreeRep.no_above_of_newlyVisible {M : PhysMerger} {f : Form} {t t' : TNode M} {rNode : ℕ}
    {above topIn : ℕ → Option ℕ} {leafMap : ℕ → Option (ℕ × ℕ)} {headOpt : Option ℕ}
    {th : Rows 10} (hv : t.Valid M)
    (hr : TreeRep M f t rNode above topIn leafMap headOpt th)
    (hsub : t'.elems ⊆ t.elems) {q : Point} (hqT' : q ∈ t'.pts) (hnotV : q ∉ vertexFinset t.pts) :
    above (t'.handleOf q) = none := by
  by_contra hne
  have hab : ∀ b, above b ≠ none → ∃ q0 ∈ vertexFinset t.pts, t.handleOf q0 = b := by
    cases hr with
    | @leaf _ _ _ _ _ _ _ _ _ hA => exact hA
    | @fork _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hA =>
      simpa [TNode.pts_fork] using hA
  obtain ⟨q0, hq0V, hq0Eq⟩ := hab _ hne
  have hm1 : (t'.handleOf q, q) ∈ t.elems := hsub (TNode.handleOf_mem hqT')
  have hm2 : (t.handleOf q0, q0) ∈ t.elems := TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hq0V))
  have heq : q0 = q := congrArg Prod.snd (hv.addr_unique hm2 hm1 hq0Eq)
  exact hnotV (heq ▸ hq0V)

theorem TreeRep.fork_split_entry {M : PhysMerger} {l r : TNode M}
    {dir : ℕ} {loc : LocatorTable} {phiM : ℕ} {ownM : Rows 10}
    {entries : List (ℕ × Point)}
    (hv : (TNode.fork l r dir loc phiM ownM).Valid M)
    (hEntries : entries.map Prod.snd = UpperChain (l.pts ∪ r.pts))
    (hEntryAddr : ∀ q ∈ UpperChain (l.pts ∪ r.pts), ∃ a, (a, q) ∈ entries)
    {q : Point} (hq : q ∈ UpperChain (l.pts ∪ r.pts)) :
    ∃ A B e, entries = A ++ (e, q) :: B ∧
      entries.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 ==
        (TNode.fork l r dir loc phiM ownM).handleOf q) = some (e, q) := by
  obtain ⟨e, he⟩ := hEntryAddr q hq
  obtain ⟨A, B, hEq⟩ := List.append_of_mem he
  have hqV : q ∈ vertexFinset (TNode.fork l r dir loc phiM ownM).pts := by
    rw [TNode.pts_fork]; exact mem_vertexFinset.mpr (mem_upperChain.mp hq)
  have hndQ : (entries.map Prod.snd).Nodup := by
    rw [hEntries]; exact (upperChain_increasing _).imp fun h e => h.ne (congrArg Prod.fst e)
  have hnotA : ∀ x ∈ A, (TNode.fork l r dir loc phiM ownM).handleOf x.2 ≠
      (TNode.fork l r dir loc phiM ownM).handleOf q := by
    intro x hx hsame
    have hxU : x.2 ∈ UpperChain (l.pts ∪ r.pts) :=
      hEntries ▸ List.mem_map_of_mem (hEq ▸ List.mem_append_left _ hx)
    have hxV : x.2 ∈ vertexFinset (TNode.fork l r dir loc phiM ownM).pts := by
      rw [TNode.pts_fork]; exact mem_vertexFinset.mpr (mem_upperChain.mp hxU)
    have hxq : x.2 = q := hv.handleOf_injOn (Finset.mem_coe.mpr hxV) (Finset.mem_coe.mpr hqV) hsame
    rw [hEq, List.map_append, List.map_cons, List.nodup_append] at hndQ
    exact hndQ.2.2 q (List.mem_map.mpr ⟨x, hx, hxq⟩) q (List.Mem.head _) rfl
  refine ⟨A, B, e, hEq, ?_⟩
  rw [hEq, List.find?_append]
  have hNone : A.find? (fun eq_ => (TNode.fork l r dir loc phiM ownM).handleOf eq_.2 ==
      (TNode.fork l r dir loc phiM ownM).handleOf q) = none := by
    apply List.find?_eq_none.mpr
    intro x hx; simp [hnotA x hx]
  simp [hNone]

theorem TreeRep.side_classify {M : PhysMerger} {fl fr : Form} {l r : TNode M}
    {lNode rNode : ℕ} {abL abR topL topR : ℕ → Option ℕ}
    {leafL leafR : ℕ → Option (ℕ × ℕ)} {headL headR : Option ℕ} {lh rh : Rows 10}
    (hdisA : Disjoint l.addrs r.addrs)
    (hdisH : lh.Disjoint rh)
    (hL : TreeRep M fl l lNode abL topL leafL headL lh)
    (hR : TreeRep M fr r rNode abR topR leafR headR rh)
    {q : Point} (hq : q ∈ UpperChain (l.pts ∪ r.pts)) :
    let b := if q ∈ vertexFinset l.pts then l.handleOf q else r.handleOf q
    let leafB := if b ∈ l.addrs then leafL b else leafR b
    let topB := if b ∈ l.addrs then topL b else topR b
    (if q ∈ vertexFinset l.pts then
      (match leafB with | some (ln, _) => ln = lNode | none => False) ∨
      (∃ e row, topB = some e ∧ (lh ∪ rh).lookup e = some row ∧ row 4 = .ptr lNode)
     else
      (match leafB with | some (ln, _) => ln ≠ lNode | none => True) ∧
      (∀ e row, topB = some e → (lh ∪ rh).lookup e = some row → row 4 ≠ .ptr lNode)) := by
  dsimp only
  have hrootL : lNode ∈ lh.keys := hL.root_mem
  have hrootR : rNode ∈ rh.keys := hR.root_mem
  have hqV : q ∈ vertexFinset (l.pts ∪ r.pts) := mem_vertexFinset.mpr (mem_upperChain.mp hq)
  by_cases hql : q ∈ vertexFinset l.pts
  · simp only [hql, ↓reduceIte]
    have hbl : l.handleOf q ∈ l.addrs := mem_image_of_mem Prod.fst
      (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hql)))
    simp only [hbl, ↓reduceIte]
    cases hL with
    | @leaf xs cells _ _ _ cellRows hMatch hDll _ _ =>
      left
      have hmXs : (TNode.leaf (M := M) xs |>.handleOf q, q) ∈ xs :=
        List.mem_toFinset.mp (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hql)))
      have hmC : ∃ c, (c, ((TNode.leaf (M := M) xs).handleOf q, q)) ∈ cells := by
        have : ((TNode.leaf (M := M) xs).handleOf q, q) ∈ cells.map Prod.snd := hMatch.symm ▸ hmXs
        obtain ⟨⟨c, e⟩, hc, rfl⟩ := List.mem_map.mp this
        exact ⟨c, hc⟩
      obtain ⟨c, hc⟩ := hmC
      cases hfind : cells.find? (fun ce => ce.2.1 == (TNode.leaf (M := M) xs).handleOf q) with
      | none => have := List.find?_eq_none.mp hfind _ hc; simp at this
      | some ce => dsimp only; rw [hfind]; rfl
    | @fork isPL _ _ ll lr dirL locL phiL ownL _ lNodeL rNodeL _ topLL topLR _ _ _ _ _
        llH lrH eRowsL esL _ hDllL hEA_L _ _ _ _ _ _ _ _ hNotL _ =>
      right
      have hqUL : q ∈ UpperChain (ll.pts ∪ lr.pts) := by
        rw [TNode.pts_fork] at hql; exact mem_upperChain.mpr (mem_vertexFinset.mp hql)
      obtain ⟨e, he⟩ := hEA_L q hqUL
      cases hfind : esL.find? (fun eq_ => (TNode.fork ll lr dirL locL phiL ownL).handleOf eq_.2 ==
          (TNode.fork ll lr dirL locL phiL ownL).handleOf q) with
      | none => have := List.find?_eq_none.mp hfind _ he; simp at this
      | some eq_ =>
        have hmem := List.mem_of_find?_eq_some hfind
        have heE : eq_.1 ∈ eRowsL := Finmap.mem_keys.mp (hDllL.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmem))
        obtain ⟨row, hlkE⟩ := Option.isSome_iff_exists.mp (Finmap.lookup_isSome.mpr heE)
        obtain ⟨_, _, _, _, hrowEq, _, _⟩ := hDllL.lookup_mem hlkE
        have hneF : eq_.1 ≠ lNode := fun h => hNotL (h ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heE))))))
        have heInL : eq_.1 ∈ ((eRowsL ∪ ownL ∪ llH ∪ lrH).insert lNode
            (forkNodeRow isPL (UpperChain (ll.pts ∪ lr.pts)).length headL lNodeL rNodeL dirL)) :=
          Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heE)))))))
        refine ⟨eq_.1, row, by simp [hfind], ?_, by simp [hrowEq, locEntryRow, mkRow]⟩
        rw [Finmap.lookup_union_left heInL, Finmap.lookup_insert_of_ne _ hneF,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heE)))),
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl heE)),
          Finmap.lookup_union_left heE, hlkE]
  · simp only [hql, ↓reduceIte]
    have hqr : q ∈ vertexFinset r.pts := (mem_union.mp (vertices_union_subset l.pts r.pts hqV)).resolve_left hql
    have hbr : r.handleOf q ∈ r.addrs := mem_image_of_mem Prod.fst
      (TNode.handleOf_mem (upperVertices_subset _ (mem_vertexFinset.mp hqr)))
    have hnotL : r.handleOf q ∉ l.addrs := Finset.disjoint_right.mp hdisA hbr
    simp only [hnotL, ↓reduceIte]
    refine ⟨?_, ?_⟩
    · cases hlm : leafR (r.handleOf q) with
      | none => trivial
      | some pair =>
        have hlnR : pair.1 ∈ rh.keys := (hR.leafMap_mem _ pair.1 pair.2 hlm).1
        exact fun eq => hdisH lNode (Finmap.mem_keys.mp hrootL) (Finmap.mem_keys.mp (eq ▸ hlnR))
    · intro e row htop hlk hrow4
      have heR : e ∈ rh.keys := hR.topIn_mem _ e htop
      have heNotL : e ∉ lh := fun hm => hdisH e hm (Finmap.mem_keys.mp heR)
      rw [Finmap.lookup_union_right heNotL] at hlk
      cases hR with
      | leaf => simp at htop
      | @fork _ _ _ rl rr dirR locR phiR ownR _ _ _ _ _ _ _ _ _ _ _ rlH rrH eRowsR esR _ hDllR hEA_R _ _ _ _ _ _ _ _ hNotR _ =>
        have hqUR : q ∈ UpperChain (rl.pts ∪ rr.pts) := by
          rw [TNode.pts_fork] at hqr; exact mem_upperChain.mpr (mem_vertexFinset.mp hqr)
        obtain ⟨er, her⟩ := hEA_R q hqUR
        cases hfind : esR.find? (fun eq_ => (TNode.fork rl rr dirR locR phiR ownR).handleOf eq_.2 ==
            (TNode.fork rl rr dirR locR phiR ownR).handleOf q) with
        | none => have := List.find?_eq_none.mp hfind _ her; simp at this
        | some eq_ =>
          simp only [hfind] at htop; obtain rfl := Option.some.inj htop
          have hmem := List.mem_of_find?_eq_some hfind
          have heE : eq_.1 ∈ eRowsR := Finmap.mem_keys.mp (hDllR.keys_eq.1 ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hmem))
          have hneF : eq_.1 ≠ rNode := fun h => hNotR (h ▸ Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heE))))))
          rw [Finmap.lookup_insert_of_ne _ hneF,
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl heE)))),
            Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl heE)),
            Finmap.lookup_union_left heE] at hlk
          obtain ⟨_, _, _, _, hrowEq, _, _⟩ := hDllR.lookup_mem hlk
          simp [hrowEq, locEntryRow, mkRow] at hrow4
          exact hdisH lNode (Finmap.mem_keys.mp hrootL) (Finmap.mem_keys.mp (hrow4.symm ▸ hrootR))

end DCH.Unified.JoinDelete
