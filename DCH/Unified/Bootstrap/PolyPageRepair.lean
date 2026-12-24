module

public import DCH.Unified.Bootstrap.PolyPageEdit
public import DCH.Machine.ArenaSweep
public import DCH.Machine.RegisterBank
import Mathlib.Tactic

/-! Complete two-child page repair (`repairTwo12`) at uniform width `F = 12`
with real hardware `.release` via `Arena.sweepFrom` on the seek stack, the
collected item list, and the entire old page.

Reuses `makeTip12`, `makeFork12`, `SeekStack.replace_cur`, `closeLoop_runs`,
`collectPage12`, and `buildPage12` directly via `.bank 14` on `RepairRegs`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyPageRepair
open PointerMachine HeapFrame RecordFields
open IntervalTree.Sentinels.Symbolic RecordKeys
open DCH.IntervalTree.BTree (Growth)
open DCH.Merger.Physical.BridgeCode (Script ops assign Atom)
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageEdit
open scoped Classical

abbrev RepairRegs : ℕ := PageRegs + 14

def pR (k : Fin 20) : Fin RepairRegs := Fin.castAdd 14 (pReg k)
def sR (k : Fin 10) : Fin RepairRegs := Fin.castAdd 4 (Fin.natAdd PageRegs k)

theorem pR_val (k : Fin 20) : (pR k).val = CmpWidth + k.val := rfl
theorem sR_val (k : Fin 10) : (sR k).val = CmpWidth + 20 + k.val := rfl

theorem pR_ne {i j : Fin 20} (h : i ≠ j) : pR i ≠ pR j := fun eq => by
  have := congrArg Fin.val eq; simp [pR_val] at this; exact h (Fin.ext this)

theorem sR_ne {i j : Fin 10} (h : i ≠ j) : sR i ≠ sR j := fun eq => by
  have := congrArg Fin.val eq; simp [sR_val] at this; exact h (Fin.ext this)

theorem pR_ne_sR (i : Fin 20) (j : Fin 10) : pR i ≠ sR j := fun eq => by
  have := congrArg Fin.val eq; simp [pR_val, sR_val] at this; omega

theorem sR_ne_pR (j : Fin 10) (i : Fin 20) : sR j ≠ pR i := (pR_ne_sR i j).symm

theorem pR_ne_head (i : Fin 20) : pR i ≠ Arena.head (PageRegs + 10) := fun eq => by
  have := congrArg Fin.val eq; simp [pR_val, Arena.head, PageRegs] at this; omega

theorem pR_ne_null (i : Fin 20) : pR i ≠ Arena.null (PageRegs + 10) := fun eq => by
  have := congrArg Fin.val eq; simp [pR_val, Arena.null, PageRegs] at this; omega

theorem sR_ne_head (j : Fin 10) : sR j ≠ Arena.head (PageRegs + 10) := fun eq => by
  have := congrArg Fin.val eq; simp [sR_val, Arena.head, PageRegs] at this; omega

theorem sR_ne_null (j : Fin 10) : sR j ≠ Arena.null (PageRegs + 10) := fun eq => by
  have := congrArg Fin.val eq; simp [sR_val, Arena.null, PageRegs] at this; omega

private theorem bank14_runs {P : Routine PageRegs 12} {s : Store RepairRegs 12}
    {tb : Store PageRegs 12} {k p : ℕ}
    (h : P.Runs (s.base (K := 14)) tb k p) :
    (P.bank 14).Runs s (tb.extend (s.extra (R := PageRegs) (K := 14))) k p := by
  have h1 := P.bank_runs (s.extra (R := PageRegs) (K := 14)) h
  rwa [Store.extend_base] at h1

private theorem base_pR (s : Store RepairRegs 12) (k : Fin 20) :
    (s.base (K := 14)).reg (pReg k) = s.reg (pR k) := rfl

private theorem extend_pR (tb : Store PageRegs 12) (ex : Fin 14 → Word) (k : Fin 20) :
    (tb.extend ex).reg (pR k) = tb.reg (pReg k) := by
  simp [Store.extend, pR]

private theorem extend_sR (tb : Store PageRegs 12) (s : Store RepairRegs 12) (k : Fin 10) :
    (tb.extend (s.extra (R := PageRegs) (K := 14))).reg (sR k) = s.reg (sR k) := by
  change (Fin.append tb.reg (s.extra (R := PageRegs) (K := 14))) (Fin.natAdd PageRegs (Fin.castAdd 4 k)) = _
  rw [Fin.append_right]; rfl

private theorem base_size (s : Store RepairRegs 12) : (s.base (K := 14)).size = s.size := rfl

private theorem rows_mem_insert_self {F : ℕ} (h : Rows F) (a : ℕ) (r : Fin F → Word) :
    a ∈ h.insert a r := Finmap.mem_insert.mpr (.inl rfl)

private theorem rows_union_card {F : ℕ} {a b : Rows F} (hdis : a.Disjoint b) :
    (a ∪ b).keys.card = a.keys.card + b.keys.card := by
  have hd : Disjoint a.keys b.keys := Finset.disjoint_left.mpr fun k ha hb =>
    hdis k (Finmap.mem_keys.mp ha) (Finmap.mem_keys.mp hb)
  rw [Finmap.keys_union, Finset.card_union_of_disjoint hd]

private theorem rows_disjoint_union_right {F : ℕ} {a b c : Rows F} :
    a.Disjoint (b ∪ c) ↔ a.Disjoint b ∧ a.Disjoint c :=
  ⟨fun h => ⟨fun k ha hb => h k ha (Finmap.mem_union.mpr (.inl hb)),
      fun k ha hc => h k ha (Finmap.mem_union.mpr (.inr hc))⟩,
   fun ⟨h1, h2⟩ k ha hbc => (Finmap.mem_union.mp hbc).elim (h1 k ha) (h2 k ha)⟩

/-! ### 1. Real Hardware `.release` Sweep Helpers -/

theorem clearedRows_lookup_mem {F : ℕ} (h : Rows F) (xs : List ℕ) {k : ℕ} (hk : k ∈ xs) :
    (Arena.clearedRows h xs).lookup k = none := by
  induction xs generalizing h with
  | nil => cases hk
  | cons a rest ih =>
    change (Arena.clearedRows (h.erase a) rest).lookup k = none
    rcases List.mem_cons.mp hk with rfl | hrest
    · have hkeys := Arena.clearedRows_keys (h.erase k) rest
      apply Finmap.lookup_eq_none.mpr
      intro hm
      have hk' := Finmap.mem_keys.mpr hm
      rw [hkeys, Finmap.keys_erase] at hk'
      exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp hk').1).1 rfl
    · exact ih (h.erase a) hrest

theorem clearedRows_lookup_notMem {F : ℕ} (h : Rows F) (xs : List ℕ) {k : ℕ} (hk : k ∉ xs) :
    (Arena.clearedRows h xs).lookup k = h.lookup k := by
  induction xs generalizing h with
  | nil => rfl
  | cons a rest ih =>
    change (Arena.clearedRows (h.erase a) rest).lookup k = h.lookup k
    have hne : k ≠ a := fun eq => hk (List.mem_cons.mpr (.inl eq))
    have hnr : k ∉ rest := fun hm => hk (List.mem_cons.mpr (.inr hm))
    rw [ih (h.erase a) hnr, Finmap.lookup_erase_ne hne]

theorem clearedRows_union_eq {F : ℕ} {a b : Rows F} {xs : List ℕ}
    (hdis : a.Disjoint b) (hkeys : a.keys = xs.toFinset) :
    Arena.clearedRows (a ∪ b) xs = b := by
  apply Finmap.ext_lookup; intro k
  by_cases hk : k ∈ xs
  · rw [clearedRows_lookup_mem _ _ hk]
    have ha : k ∈ a := Finmap.mem_keys.mp (hkeys ▸ List.mem_toFinset.mpr hk)
    exact (Finmap.lookup_eq_none.mpr (fun hb => hdis k ha hb)).symm
  · rw [clearedRows_lookup_notMem _ _ hk]
    have hna : k ∉ a := fun ha => hk (List.mem_toFinset.mp (hkeys ▸ Finmap.mem_keys.mpr ha))
    rw [Finmap.lookup_union_right hna]

theorem spineAt_union_left {a b : Rows 12} {xs : List ℕ}
    (hsp : Arena.SpineAt (F := 10) 10 a xs) :
    Arena.SpineAt (F := 10) 10 (a ∪ b) xs := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    obtain ⟨⟨r, lk, h10⟩, tail⟩ := hsp
    exact ⟨⟨r, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some lk) ▸ lk, h10⟩, ih tail⟩

def sweepFromReg (src : Fin 10) : Routine RepairRegs 12 :=
  .seq (pR 17)
    ((ops [.assignment (.copy (sR src) (Arena.head (PageRegs + 10))),
      .assignment (.clear (Arena.null (PageRegs + 10)))] : Script RepairRegs 12).code (pR 17))
    (Arena.sweepFrom (PageRegs + 10) 10 10)

theorem sweepFromReg_runs (src : Fin 10) {a b : Rows 12} {xs : List ℕ}
    (s : Store RepairRegs 12) (hheap : s.heap = a ∪ b) (hdis : a.Disjoint b)
    (hkeys : a.keys = xs.toFinset) (hnd : xs.Nodup)
    (hsp : Arena.SpineAt (F := 10) 10 a xs)
    (hsrc : s.reg (sR src) = Arena.front xs .nil) :
    ∃ t : Store RepairRegs 12,
      (sweepFromReg src).Runs s t (4 * xs.length + 10) s.size ∧
      t.heap = b ∧
      (∀ k : Fin 20, t.reg (pR k) = s.reg (pR k)) ∧
      (∀ k : Fin 10, t.reg (sR k) = s.reg (sR k)) := by
  let s1 := (s.put (Arena.head (PageRegs + 10)) (Arena.front xs .nil)).put (Arena.null (PageRegs + 10)) .nil
  have hev : (ops [.assignment (.copy (sR src) (Arena.head (PageRegs + 10))),
      .assignment (.clear (Arena.null (PageRegs + 10)))] : Script RepairRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hsrc, s1]
  have hpre := ((ops [.assignment (.copy (sR src) (Arena.head (PageRegs + 10))),
      .assignment (.clear (Arena.null (PageRegs + 10)))] : Script RepairRegs 12).sound (pR 17) hev).1
  have hsp1 : Arena.SpineAt (F := 10) 10 s1.heap xs := by
    change Arena.SpineAt (F := 10) 10 s.heap xs
    rw [hheap]; exact spineAt_union_left hsp
  have hhd1 : s1.reg (Arena.head (PageRegs + 10)) = Arena.front xs .nil := by
    simp [s1, Store.put, Arena.head, Arena.null]
  have hnl1 : s1.reg (Arena.null (PageRegs + 10)) = .nil := by simp [s1, Store.put]
  obtain ⟨t, hsw, htH, _, _, hports⟩ :=
    Arena.sweepFrom_runs (R := PageRegs + 10) (F := 10) 10 s1 xs hnd hsp1 hhd1 hnl1
  have htHeap : t.heap = b := by
    rw [htH]; change Arena.clearedRows s.heap xs = b
    rw [hheap]; exact clearedRows_union_eq hdis hkeys
  have hrun := Routine.seq_runs (pR 17) hpre hsw
  refine ⟨t, hrun.mono (by simp [Script.cost, ops]; omega) (by simp [s1, Store.size, Store.put]), htHeap,
    fun k => ?_, fun k => ?_⟩
  · have hp := hports (Fin.castAdd 10 (pReg k))
    change t.reg (pR k) = s1.reg (pR k) at hp
    rw [hp]; simp [s1, Store.put, pR_ne_head, pR_ne_null]
  · have hp := hports (Fin.natAdd PageRegs k)
    change t.reg (sR k) = s1.reg (sR k) at hp
    rw [hp]; simp [s1, Store.put, sR_ne_head, sR_ne_null]

private theorem rows_keys_insert_eq' {F : ℕ} (h : Rows F) (a : ℕ) (r : Fin F → Word) :
    (h.insert a r).keys = insert a h.keys := by
  ext k; simp [Finmap.mem_keys, Finmap.mem_insert]

private theorem keyOwned12_upd10 {tickets h : Rows 12} {a b : ℕ} {k : RecordKeys.Key}
    {row : Fin 12 → Word} {w : Word}
    (hk : KeyOwned12 tickets h a k) (hrow : h.lookup b = some row) :
    KeyOwned12 tickets (h.insert b (Function.update row 10 w)) a k := by
  obtain ⟨r0, rd0, h0, h3, h4, h5, h6, h7, h8, h9, h11, hrest⟩ := hk
  by_cases eq : a = b
  · subst eq
    have heq : r0 = row := Option.some.inj (rd0.symm.trans hrow)
    subst heq
    refine ⟨Function.update r0 10 w, Finmap.lookup_insert ..,
      by simp [h0], by simp [h3], by simp [h4], by simp [h5],
      by simp [h6], by simp [h7], by simp [h8], by simp [h9], by simp [h11], ?_⟩
    cases k with
    | zero | bottom | top => simp [hrest.1, hrest.2]
    | crossing x y _ =>
      obtain ⟨pa, pb, r1, r2, hpa, hpb⟩ := hrest
      exact ⟨pa, pb, by simp [r1], by simp [r2], hpa, hpb⟩
  · exact ⟨r0, (Finmap.lookup_insert_of_ne _ eq).trans rd0,
      h0, h3, h4, h5, h6, h7, h8, h9, h11, hrest⟩

private theorem pageTree_disjoint_roots {α} {childAddr : α → ℕ} {tickets pg : Rows 12}
    {l r : RecordKeys.Page α} {lNd rNd : ℕ} {lSet rSet : Finset ℕ}
    (hl : PageTree childAddr tickets pg l lNd lSet)
    (hr : PageTree childAddr tickets pg r rNd rSet)
    (hdis : Disjoint lSet rSet) : lNd ≠ rNd := fun eq =>
  Finset.disjoint_left.mp hdis hl.root_mem (eq ▸ hr.root_mem)

/-! ### 2. Stage 1 + Stage 2: Splice Two New Tips and Close Path (`spliceTwoAndClose12`) -/

/-- Save `tipNd` (`sR 9`), `stkW` (`sR 8`), build `tipA`, `tipB`, `midFork`,
splice `midFork` into root (`frames = []`) or parent fork (`frames ≠ []`),
and close every ancestor fork via `closeForkBody` while freeing `stkRows`. -/
def spliceBuildMid12 : Routine RepairRegs 12 :=
  .seq (pR 17)
    ((ops [.assignment (.copy (pR 0) (sR 9)),
      .assignment (.copy (pR 2) (sR 8)),
      .assignment (.copy (sR 2) (pR 0))] : Script RepairRegs 12).code (pR 17))
  (.seq (pR 17) (makeTip12.bank 14)
  (.seq (pR 17)
    ((ops [.assignment (.copy (pR 0) (sR 6)),
      .assignment (.copy (sR 3) (pR 0))] : Script RepairRegs 12).code (pR 17))
  (.seq (pR 17) (makeTip12.bank 14)
  (.seq (pR 17)
    ((ops [.assignment (.copy (pR 0) (pR 1)),
      .assignment (.copy (sR 6) (pR 0))] : Script RepairRegs 12).code (pR 17))
  (.seq (pR 17) (makeFork12.bank 14)
    ((ops [.assignment (.copy (pR 15) (sR 1)),
      .assignment (.copy (sR 8) (pR 2))] : Script RepairRegs 12).code (pR 17)))))))

def spliceAttachParent12 : Routine RepairRegs 12 :=
  .branch (.equal (pR 2) (pR 19))
    ((ops [.assignment (.copy (pR 0) (sR 0)),
      .assignment (.constant 1 (pR 14))] : Script RepairRegs 12).code (pR 17))
    (.seq (pR 17)
      ((ops [.read (pR 2) 0 (pR 3), .read (pR 3) 2 (pR 4)] : Script RepairRegs 12).code (pR 17))
      (.seq (pR 17)
        (.branch (.equal (pR 4) (sR 9))
          ((Script.atom (.write (pR 3) 2 (pR 0)) : Script RepairRegs 12).code (pR 17))
          ((Script.atom (.write (pR 3) 3 (pR 0)) : Script RepairRegs 12).code (pR 17)))
        ((assign (.clear (pR 14)) : Script RepairRegs 12).code (pR 17))))

def closeLoopRoutine12 : Routine PageRegs 12 :=
  Routine.repeatWhile (.equal (pReg 14) (pReg 19)) (pReg 17) closeForkBody

def spliceTwoAndClose12 : Routine RepairRegs 12 :=
  .seq (pR 17) spliceBuildMid12
    (.seq (pR 17) spliceAttachParent12 (closeLoopRoutine12.bank 14))

private theorem spliceBuildMid12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg stkRows frame : Rows 12}
    {a b : RecordKeys.Item α} {aCell aLo aHi bCell bLo bHi : ℕ} {aRow bRow : Fin 12 → Word}
    {tipNd : ℕ} {stkW arenaW : Word} {arenaList : List ℕ}
    (s : Store RepairRegs 12)
    (hheap : s.heap = stkRows ∪ (pg ∪ frame))
    (hdisSP : stkRows.Disjoint pg) (hdisSF : stkRows.Disjoint frame) (hdisPF : pg.Disjoint frame)
    (htk : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (hpgKeys : pg.keys = arenaList.toFinset) (hndAr : arenaList.Nodup)
    (hspAr : Arena.SpineAt (F := 10) 10 pg arenaList)
    (hArW : arenaW = Arena.front arenaList .nil)
    (haLk : frame.lookup aCell = some aRow)
    (ha0 : aRow 0 = .ptr (childAddr a.data)) (ha1 : aRow 1 = .ptr aLo) (ha2 : aRow 2 = .ptr aHi)
    (haLo : KeyOwned12 tickets frame aLo a.lo) (haHi : KeyOwned12 tickets frame aHi a.hi)
    (hbLk : frame.lookup bCell = some bRow)
    (hb0 : bRow 0 = .ptr (childAddr b.data)) (hb1 : bRow 1 = .ptr bLo) (hb2 : bRow 2 = .ptr bHi)
    (hbLo : KeyOwned12 tickets frame bLo b.lo) (hbHi : KeyOwned12 tickets frame bHi b.hi)
    (r0 : s.reg (pR 0) = .ptr tipNd) (r2 : s.reg (pR 2) = stkW)
    (r15 : s.reg (pR 15) = arenaW) (r19 : s.reg (pR 19) = .nil)
    (rs2 : s.reg (sR 2) = .ptr aCell) (rs3 : s.reg (sR 3) = .ptr bCell) :
    ∃ (t : Store RepairRegs 12) (pg1 : Rows 12) (midNd : ℕ) (midSet : Finset ℕ) (arenaList1 : List ℕ),
      spliceBuildMid12.Runs s t 450 (s.size + 11) ∧
      t.size = s.size + 11 ∧
      t.heap = stkRows ∪ (pg1 ∪ frame) ∧
      stkRows.Disjoint pg1 ∧ pg1.Disjoint frame ∧
      pg1.keys = arenaList1.toFinset ∧ arenaList1.Nodup ∧
      Arena.SpineAt (F := 10) 10 pg1 arenaList1 ∧
      PageTree childAddr tickets pg1 (RecordKeys.Page.link (.tip a) (.tip b)) midNd midSet ∧
      Disjoint midSet arenaList.toFinset ∧
      (∀ k ∈ pg, pg1.lookup k = pg.lookup k) ∧
      t.reg (pR 0) = .ptr midNd ∧
      t.reg (pR 2) = stkW ∧
      t.reg (pR 19) = .nil ∧
      t.reg (sR 0) = s.reg (sR 0) ∧
      t.reg (sR 1) = Arena.front arenaList1 .nil ∧
      t.reg (sR 4) = s.reg (sR 4) ∧
      t.reg (sR 5) = s.reg (sR 5) ∧
      t.reg (sR 8) = stkW ∧
      t.reg (sR 9) = .ptr tipNd := by
  let extFr := stkRows ∪ frame
  have hdisPExt : pg.Disjoint extFr := fun k hp he =>
    (Finmap.mem_union.mp he).elim (fun hs => hdisSP k hs hp) (fun hf => hdisPF k hp hf)
  have hsHeapExt : s.heap = pg ∪ extFr := by
    rw [hheap]; apply Finmap.ext_lookup; intro k
    by_cases hP : k ∈ pg
    · have hnS : k ∉ stkRows := fun m => hdisSP k m hP
      rw [Finmap.lookup_union_right hnS, Finmap.lookup_union_left hP, Finmap.lookup_union_left hP]
    · rw [Finmap.lookup_union_right hP]
      by_cases hS : k ∈ stkRows
      · rw [Finmap.lookup_union_left hS, Finmap.lookup_union_left hS]
      · rw [Finmap.lookup_union_right hS, Finmap.lookup_union_right hS, Finmap.lookup_union_right hP]
  have hfrSubExt : ∀ i r, frame.lookup i = some r → extFr.lookup i = some r := fun i r hi => by
    have hnS : i ∉ stkRows := fun m => hdisSF i m (Finmap.mem_of_lookup_eq_some hi)
    rw [Finmap.lookup_union_right hnS]; exact hi
  -- Step 1: save tipNd -> sR 9, stkW -> sR 8, aCell -> pR 0
  let s1 := ((s.put (sR 9) (.ptr tipNd)).put (sR 8) stkW).put (pR 0) (.ptr aCell)
  have hev1 : (ops [.assignment (.copy (pR 0) (sR 9)),
      .assignment (.copy (pR 2) (sR 8)),
      .assignment (.copy (sR 2) (pR 0))] : Script RepairRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r0, r2, rs2, s1,
      pR_ne_sR, sR_ne (by decide : (2 : Fin 10) ≠ 9), sR_ne (by decide : (2 : Fin 10) ≠ 8)]
  have hrun1 := ((ops [.assignment (.copy (pR 0) (sR 9)),
      .assignment (.copy (pR 2) (sR 8)),
      .assignment (.copy (sR 2) (pR 0))] : Script RepairRegs 12).sound (pR 17) hev1).1
  have hsub1 : ∀ i r, frame.lookup i = some r → (s1.base (K := 14)).heap.lookup i = some r := fun i r hi => by
    change s.heap.lookup i = some r
    rw [hsHeapExt]
    have hnP : i ∉ pg := fun m => hdisPF i m (Finmap.mem_of_lookup_eq_some hi)
    rw [Finmap.lookup_union_right hnP]; exact hfrSubExt i r hi
  -- Step 2: makeTip12 on aCell
  obtain ⟨tb2, pgA, aNd, aLoA, aHiA, hrunA0, hheapA, hdisAExt, hkeysA, hndA, hspA,
      htA, hdisASet, hkeepA, htb2_0, htb2_15, htb2_19, _, _, _⟩ :=
    makeTip12_runs (childAddr := childAddr) (tickets := tickets) (pg := pg) (frame := extFr)
      (e := a) (itCell := aCell) (loSrc := aLo) (hiSrc := aHi) (itRow := aRow)
      (s1.base (K := 14)) hsHeapExt hdisPExt hpgKeys hndAr hspAr hArW
      (hsub1 _ _ haLk) ha0 ha1 ha2 (keyOwned12_mono_sub haLo hsub1) (keyOwned12_mono_sub haHi hsub1)
      (by simp [base_pR, s1, Store.put])
      (by simp [base_pR, s1, Store.put, pR_ne (by decide : (15 : Fin 20) ≠ 0), pR_ne_sR, r15])
      (by simp [base_pR, s1, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 0), pR_ne_sR, r19])
  have hrun2 := bank14_runs hrunA0
  let s2 := tb2.extend (s1.extra (R := PageRegs) (K := 14))
  -- Step 3: save aNd -> sR 6, bCell -> pR 0
  let s3 := (s2.put (sR 6) (.ptr aNd)).put (pR 0) (.ptr bCell)
  have hs2R0 : s2.reg (pR 0) = .ptr aNd := (extend_pR tb2 _ 0).trans htb2_0
  have hs2S3 : s2.reg (sR 3) = .ptr bCell := by
    rw [extend_sR]; simp [s1, Store.put, sR_ne_pR,
      sR_ne (by decide : (3 : Fin 10) ≠ 8), sR_ne (by decide : (3 : Fin 10) ≠ 9), rs3]
  have hev3 : (ops [.assignment (.copy (pR 0) (sR 6)),
      .assignment (.copy (sR 3) (pR 0))] : Script RepairRegs 12).exec s2 = some s3 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2R0, hs2S3, s3,
      sR_ne (by decide : (3 : Fin 10) ≠ 6)]
  have hrun3 := ((ops [.assignment (.copy (pR 0) (sR 6)),
      .assignment (.copy (sR 3) (pR 0))] : Script RepairRegs 12).sound (pR 17) hev3).1
  have hsub3 : ∀ i r, frame.lookup i = some r → (s3.base (K := 14)).heap.lookup i = some r := fun i r hi => by
    change tb2.heap.lookup i = some r
    rw [hheapA]
    have hIn : i ∈ extFr := Finmap.mem_of_lookup_eq_some (hfrSubExt i r hi)
    rw [Finmap.lookup_union_right (fun m => hdisAExt i m hIn)]; exact hfrSubExt i r hi
  -- Step 4: makeTip12 on bCell
  obtain ⟨tb4, pgB, bNd, bLoA, bHiA, hrunB0, hheapB, hdisBExt, hkeysB, hndB, hspB,
      htB, hdisBSet, hkeepB, htb4_0, htb4_15, htb4_19, _, _, _⟩ :=
    makeTip12_runs (childAddr := childAddr) (tickets := tickets) (pg := pgA) (frame := extFr)
      (e := b) (itCell := bCell) (loSrc := bLo) (hiSrc := bHi) (itRow := bRow)
      (s3.base (K := 14)) hheapA hdisAExt hkeysA hndA hspA (by rfl)
      (hsub3 _ _ hbLk) hb0 hb1 hb2 (keyOwned12_mono_sub hbLo hsub3) (keyOwned12_mono_sub hbHi hsub3)
      (by simp [base_pR, s3, Store.put])
      (by simp [base_pR, s3, Store.put, pR_ne (by decide : (15 : Fin 20) ≠ 0), pR_ne_sR, s2, extend_pR, htb2_15, Arena.front])
      (by simp [base_pR, s3, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 0), pR_ne_sR, s2, extend_pR, htb2_19])
  have hrun4 := bank14_runs hrunB0
  let s4 := tb4.extend (s3.extra (R := PageRegs) (K := 14))
  -- Step 5: move bNd -> pR 1, aNd -> pR 0
  let s5 := (s4.put (pR 1) (.ptr bNd)).put (pR 0) (.ptr aNd)
  have hs4R0 : s4.reg (pR 0) = .ptr bNd := (extend_pR tb4 _ 0).trans htb4_0
  have hs4S6 : s4.reg (sR 6) = .ptr aNd := by
    rw [extend_sR]; simp [s3, Store.put, sR_ne_pR]
  have hev5 : (ops [.assignment (.copy (pR 0) (pR 1)),
      .assignment (.copy (sR 6) (pR 0))] : Script RepairRegs 12).exec s4 = some s5 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs4R0, hs4S6, s5, sR_ne_pR]
  have hrun5 := ((ops [.assignment (.copy (pR 0) (pR 1)),
      .assignment (.copy (sR 6) (pR 0))] : Script RepairRegs 12).sound (pR 17) hev5).1
  -- Step 6: makeFork12 on (aNd, bNd)
  have htA_B : PageTree childAddr tickets pgB (.tip a) aNd {aNd, aLoA, aHiA} :=
    htA.mono fun x hx => hkeepB x (Finmap.mem_keys.mp (htA.sub_keys hx))
  have haSubB : ({aNd, aLoA, aHiA} : Finset ℕ) ⊆ pgB.keys := by
    rw [hkeysB]; intro x hx
    have hxA : x ∈ (aNd :: aHiA :: aLoA :: arenaList).toFinset := hkeysA ▸ htA.sub_keys hx
    simp only [List.toFinset_cons, Finset.mem_insert] at hxA ⊢
    exact .inr (.inr (.inr hxA))
  have hdisAB : Disjoint ({aNd, aLoA, aHiA} : Finset ℕ) ({bNd, bLoA, bHiA} : Finset ℕ) :=
    (hdisBSet.mono_right (hkeysA ▸ htA.sub_keys)).symm
  have htkB : ∀ i r, tickets.lookup i = some r → (pgB ∪ extFr).lookup i = some r := fun i r hi => by
    have hfr := hfrSubExt i r (htk i r hi)
    rw [Finmap.lookup_union_right (fun m => hdisBExt i m (Finmap.mem_of_lookup_eq_some hfr))]
    exact hfr
  obtain ⟨tb6, pg1, midNd, loF, hiF, aF, bF, hrunF0, hheapF, hdisFExt, hkeys1, hnd1, hsp1,
      htMid, hdisFSet, hkeepF, htb6_0, htb6_15, _, htb6_19⟩ :=
    makeFork12_runs (childAddr := childAddr) (tickets := tickets) (pg := pgB) (frame := extFr)
      (s5.base (K := 14)) hheapB hdisBExt hkeysB hndB hspB (by rfl) htkB
      htA_B htB hdisAB haSubB htB.sub_keys
      (by simp [base_pR, s5, Store.put])
      (by simp [base_pR, s5, Store.put, pR_ne (by decide : (1 : Fin 20) ≠ 0)])
      (by simp [base_pR, s5, Store.put, pR_ne (by decide : (15 : Fin 20) ≠ 0), pR_ne (by decide : (15 : Fin 20) ≠ 1), s4, extend_pR, htb4_15, Arena.front])
      (by simp [base_pR, s5, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 0), pR_ne (by decide : (19 : Fin 20) ≠ 1), s4, extend_pR, htb4_19])
  have hrun6 := bank14_runs hrunF0
  let s6 := tb6.extend (s5.extra (R := PageRegs) (K := 14))
  -- Step 7: save pR 15 -> sR 1, restore sR 8 -> pR 2
  have hs6R15 : s6.reg (pR 15) = .ptr midNd := (extend_pR tb6 _ 15).trans htb6_15
  have hs6S8 : s6.reg (sR 8) = stkW := by
    simp [s6, extend_sR, s5, Store.put, sR_ne_pR, s4, s3, sR_ne (by decide : (8 : Fin 10) ≠ 6), s2, s1]
  let t := (s6.put (sR 1) (.ptr midNd)).put (pR 2) stkW
  have hev7 : (ops [.assignment (.copy (pR 15) (sR 1)),
      .assignment (.copy (sR 8) (pR 2))] : Script RepairRegs 12).exec s6 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs6R15, hs6S8, t,
      sR_ne (by decide : (8 : Fin 10) ≠ 1)]
  have hrun7 := ((ops [.assignment (.copy (pR 15) (sR 1)),
      .assignment (.copy (sR 8) (pR 2))] : Script RepairRegs 12).sound (pR 17) hev7).1
  -- Sizes, disjointness, heap reassociation, and preservation!
  let arenaList1 := midNd :: bF :: aF :: hiF :: loF :: bNd :: bHiA :: bLoA :: aNd :: aHiA :: aLoA :: arenaList
  have hszA : s2.size = s.size + 3 := by
    change tb2.heap.keys.card = s.heap.keys.card + 3
    rw [hheapA, hsHeapExt, rows_union_card hdisAExt, rows_union_card hdisPExt,
      hkeysA, hpgKeys, List.toFinset_card_of_nodup hndA, List.toFinset_card_of_nodup hndAr]
    simp; omega
  have hszB : s4.size = s.size + 6 := by
    change tb4.heap.keys.card = s.heap.keys.card + 6
    rw [hheapB, hsHeapExt, rows_union_card hdisBExt, rows_union_card hdisPExt,
      hkeysB, hpgKeys, List.toFinset_card_of_nodup hndB, List.toFinset_card_of_nodup hndAr]
    simp; omega
  have hszF : t.size = s.size + 11 := by
    change tb6.heap.keys.card = s.heap.keys.card + 11
    rw [hheapF, hsHeapExt, rows_union_card hdisFExt, rows_union_card hdisPExt,
      hkeys1, hpgKeys, List.toFinset_card_of_nodup hnd1, List.toFinset_card_of_nodup hndAr]
    simp; omega
  have hdisSP1 : stkRows.Disjoint pg1 := fun k hs hp => hdisFExt k hp (Finmap.mem_union.mpr (.inl hs))
  have hdisP1F : pg1.Disjoint frame := fun k hp hf => hdisFExt k hp (Finmap.mem_union.mpr (.inr hf))
  have htHeap : t.heap = stkRows ∪ (pg1 ∪ frame) := by
    change tb6.heap = _; rw [hheapF]; apply Finmap.ext_lookup; intro k
    by_cases hS : k ∈ stkRows
    · have hnP : k ∉ pg1 := fun m => hdisSP1 k hS m
      rw [Finmap.lookup_union_right hnP, Finmap.lookup_union_left hS, Finmap.lookup_union_left hS]
    · rw [Finmap.lookup_union_right hS]
      by_cases hP : k ∈ pg1
      · rw [Finmap.lookup_union_left hP, Finmap.lookup_union_left hP]
      · rw [Finmap.lookup_union_right hP, Finmap.lookup_union_right hP, Finmap.lookup_union_right hS]
  have hkeepAll : ∀ k ∈ pg, pg1.lookup k = pg.lookup k := fun k hk => by
    have hkAr := List.mem_toFinset.mp (hpgKeys ▸ Finmap.mem_keys.mpr hk)
    have hkA : k ∈ pgA := Finmap.mem_keys.mp (hkeysA ▸ List.mem_toFinset.mpr (by simp [hkAr]))
    have hkB : k ∈ pgB := Finmap.mem_keys.mp (hkeysB ▸ List.mem_toFinset.mpr (by simp [hkAr]))
    rw [hkeepF k hkB, hkeepB k hkA, hkeepA k hk]
  have hdisMid : Disjoint ({midNd, loF, hiF, aF, bF} ∪ ({aNd, aLoA, aHiA} ∪ {bNd, bLoA, bHiA}) : Finset ℕ)
      arenaList.toFinset := by
    refine Finset.disjoint_union_left.mpr ⟨?_, Finset.disjoint_union_left.mpr ⟨hdisASet, ?_⟩⟩
    · exact hdisFSet.mono_right (fun x hx => by simp [List.toFinset_cons, hx])
    · exact hdisBSet.mono_right (fun x hx => by simp [List.toFinset_cons, hx])
  have hrunAll := Routine.seq_runs (pR 17) hrun1
    (Routine.seq_runs (pR 17) hrun2
      (Routine.seq_runs (pR 17) hrun3
        (Routine.seq_runs (pR 17) hrun4
          (Routine.seq_runs (pR 17) hrun5
            (Routine.seq_runs (pR 17) hrun6 hrun7)))))
  refine ⟨t, pg1, midNd, {midNd, loF, hiF, aF, bF} ∪ ({aNd, aLoA, aHiA} ∪ {bNd, bLoA, bHiA}), arenaList1,
    hrunAll.mono (by simp [Script.cost, ops]) (by
      have h1 : (s1.base (K := 14)).size = s.size := rfl
      have h3 : (s3.base (K := 14)).size = s2.size := rfl
      have h5 : (s5.base (K := 14)).size = s4.size := rfl
      have h3' : s3.size = s2.size := rfl
      have h5' : s5.size = s4.size := rfl
      have h6 : s6.size = t.size := rfl
      omega),
    hszF, htHeap, hdisSP1, hdisP1F, hkeys1, hnd1, hsp1, htMid, hdisMid, hkeepAll,
    by simp [t, Store.put, pR_ne (by decide : (0 : Fin 20) ≠ 2), pR_ne_sR, s6, extend_pR, htb6_0],
    by simp [t, Store.put],
    by simp [t, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 2), pR_ne_sR, s6, extend_pR, htb6_19],
    by simp [t, Store.put, sR_ne_pR, sR_ne (by decide : (0 : Fin 10) ≠ 1), s6, extend_sR,
      s5, s4, s3, s2, s1, sR_ne (by decide : (0 : Fin 10) ≠ 6), sR_ne (by decide : (0 : Fin 10) ≠ 8),
      sR_ne (by decide : (0 : Fin 10) ≠ 9)],
    by simp [t, Store.put, sR_ne_pR, Arena.front, arenaList1],
    by simp [t, Store.put, sR_ne_pR, sR_ne (by decide : (4 : Fin 10) ≠ 1), s6, extend_sR,
      s5, s4, s3, s2, s1, sR_ne (by decide : (4 : Fin 10) ≠ 6), sR_ne (by decide : (4 : Fin 10) ≠ 8),
      sR_ne (by decide : (4 : Fin 10) ≠ 9)],
    by simp [t, Store.put, sR_ne_pR, sR_ne (by decide : (5 : Fin 10) ≠ 1), s6, extend_sR,
      s5, s4, s3, s2, s1, sR_ne (by decide : (5 : Fin 10) ≠ 6), sR_ne (by decide : (5 : Fin 10) ≠ 8),
      sR_ne (by decide : (5 : Fin 10) ≠ 9)],
    by simp [t, Store.put, sR_ne_pR, sR_ne (by decide : (8 : Fin 10) ≠ 1), hs6S8],
    by simp [t, Store.put, sR_ne_pR, sR_ne (by decide : (9 : Fin 10) ≠ 1), s6, extend_sR,
      s5, s4, s3, s2, s1, sR_ne (by decide : (9 : Fin 10) ≠ 6), sR_ne (by decide : (9 : Fin 10) ≠ 8)]⟩

theorem spliceTwoAndClose12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg stkRows frame : Rows 12}
    {eOld a b : RecordKeys.Item α} {aCell aLo aHi bCell bLo bHi : ℕ} {aRow bRow : Fin 12 → Word}
    {tipNd rootNd : ℕ} {tipSet : Finset ℕ}
    {stkW arenaW : Word} {stkAddrs arenaList : List ℕ} {frames : List (RecordKeys.Page.Frame α)}
    (s : Store RepairRegs 12)
    (hheap : s.heap = stkRows ∪ (pg ∪ frame))
    (hdisSP : stkRows.Disjoint pg) (hdisSF : stkRows.Disjoint frame) (hdisPF : pg.Disjoint frame)
    (hstkKeys : stkRows.keys = stkAddrs.toFinset)
    (htk : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (hpgKeys : pg.keys = arenaList.toFinset) (hndAr : arenaList.Nodup)
    (hspAr : Arena.SpineAt (F := 10) 10 pg arenaList)
    (hArW : arenaW = Arena.front arenaList .nil)
    (htip : PageTree childAddr tickets pg (.tip eOld) tipNd tipSet)
    (hstk : SeekStack childAddr tickets pg stkRows tipNd tipSet (.tip eOld) stkW stkAddrs frames rootNd arenaList.toFinset)
    (haLk : frame.lookup aCell = some aRow)
    (ha0 : aRow 0 = .ptr (childAddr a.data)) (ha1 : aRow 1 = .ptr aLo) (ha2 : aRow 2 = .ptr aHi)
    (haLo : KeyOwned12 tickets frame aLo a.lo) (haHi : KeyOwned12 tickets frame aHi a.hi)
    (hbLk : frame.lookup bCell = some bRow)
    (hb0 : bRow 0 = .ptr (childAddr b.data)) (hb1 : bRow 1 = .ptr bLo) (hb2 : bRow 2 = .ptr bHi)
    (hbLo : KeyOwned12 tickets frame bLo b.lo) (hbHi : KeyOwned12 tickets frame bHi b.hi)
    (r0 : s.reg (pR 0) = .ptr tipNd) (r2 : s.reg (pR 2) = stkW)
    (r15 : s.reg (pR 15) = arenaW) (r19 : s.reg (pR 19) = .nil)
    (rs0 : s.reg (sR 0) = .ptr rootNd)
    (rs2 : s.reg (sR 2) = .ptr aCell) (rs3 : s.reg (sR 3) = .ptr bCell) :
    ∃ (t : Store RepairRegs 12) (pg' : Rows 12) (root' : ℕ) (topSet' : Finset ℕ) (arenaList' : List ℕ),
      spliceTwoAndClose12.Runs s t (202 * frames.length + 500) (s.size + 11) ∧
      t.size = s.size + 11 - stkAddrs.length ∧
      t.heap = pg' ∪ frame ∧ pg'.Disjoint frame ∧
      pg'.keys = arenaList'.toFinset ∧ arenaList'.Nodup ∧
      Arena.SpineAt (F := 10) 10 pg' arenaList' ∧
      PageTree childAddr tickets pg' (RecordKeys.Page.close frames (RecordKeys.Page.link (.tip a) (.tip b))).ret root' topSet' ∧
      t.reg (pR 19) = .nil ∧
      t.reg (sR 0) = .ptr root' ∧
      t.reg (sR 1) = Arena.front arenaList' .nil ∧
      t.reg (sR 4) = s.reg (sR 4) ∧
      t.reg (sR 5) = s.reg (sR 5) := by
  obtain ⟨s1, pg1, midNd, midSet, arenaList1, hrun1, hs1Sz, hs1Heap, hdisSP1, hdisP1F,
      hkeys1, hnd1, hsp1, htMid, hdisMid, hkeep1, hs1R0, hs1R2, hs1R19, hs1S0, hs1S1, hs1S4, hs1S5, hs1S8, hs1S9⟩ :=
    spliceBuildMid12_runs s hheap hdisSP hdisSF hdisPF htk hpgKeys hndAr hspAr hArW
      haLk ha0 ha1 ha2 haLo haHi hbLk hb0 hb1 hb2 hbLo hbHi r0 r2 r15 r19 rs2 rs3
  -- Attach `midNd` into root (nil) or parent fork (cons_left / cons_right)
  cases hstk with
  | nil =>
    have htest : (Comparison.equal (pR 2) (pR 19)).target s1 = some true := by
      simp [Comparison.target, hs1R2, hs1R19]
    let s2 := (s1.put (sR 0) (.ptr midNd)).put (pR 14) (.scalar 1)
    have hev2 : (ops [.assignment (.copy (pR 0) (sR 0)),
        .assignment (.constant 1 (pR 14))] : Script RepairRegs 12).exec s1 = some s2 := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs1R0, s2]
    have hrun2 := Routine.branch_runs (Q := .seq (pR 17)
        ((ops [.read (pR 2) 0 (pR 3), .read (pR 3) 2 (pR 4)] : Script RepairRegs 12).code (pR 17))
        (.seq (pR 17)
          (.branch (.equal (pR 4) (sR 9))
            ((Script.atom (.write (pR 3) 2 (pR 0)) : Script RepairRegs 12).code (pR 17))
            ((Script.atom (.write (pR 3) 3 (pR 0)) : Script RepairRegs 12).code (pR 17)))
          ((assign (.clear (pR 14)) : Script RepairRegs 12).code (pR 17))))
      htest (((ops [.assignment (.copy (pR 0) (sR 0)),
        .assignment (.constant 1 (pR 14))] : Script RepairRegs 12).sound (pR 17) hev2).1)
    have hstk0 : SeekStack childAddr tickets pg1 stkRows midNd midSet
        (RecordKeys.Page.link (.tip a) (.tip b)) .nil [] [] midNd midSet := .nil
    obtain ⟨tb3, pg', hloop0, hheap3, hdisP'F, hkeys', h10', htree', htb3_19⟩ :=
      closeLoop_runs (tickets := tickets) (frame := frame) htk [] (s2.base (K := 14))
        hs1Heap hdisSP1 hdisSF hdisP1F hstkKeys htMid hstk0
        (by simp [base_pR, s2, Store.put, pR_ne (by decide : (2 : Fin 20) ≠ 14), pR_ne_sR, hs1R2])
        (by simp [base_pR, s2, Store.put])
        (by simp [base_pR, s2, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 14), pR_ne_sR, hs1R19])
    have hrun3 := bank14_runs hloop0
    let t := tb3.extend (s2.extra (R := PageRegs) (K := 14))
    have hstkEmpty : stkRows = ∅ := by
      apply Finmap.ext_lookup; intro k
      exact Finmap.lookup_eq_none.mpr fun m => by
        have := Finmap.mem_keys.mpr m; rw [hstkKeys] at this; simp at this
    have htSz : t.size = s.size + 11 - ([] : List ℕ).length := by
      have h1 : s1.size = pg1.keys.card + frame.keys.card := by
        change s1.heap.keys.card = _; rw [hs1Heap, hstkEmpty]; simp [rows_union_card hdisP1F]
      have h2 : t.size = pg'.keys.card + frame.keys.card := by
        change tb3.heap.keys.card = _; rw [hheap3, rows_union_card hdisP'F]
      rw [hkeys'] at h2; simp; omega
    have hrunAll := Routine.seq_runs (pR 17) hrun1 (Routine.seq_runs (pR 17) hrun2 hrun3)
    exact ⟨t, pg', midNd, midSet, arenaList1,
      hrunAll.mono (by simp [Script.cost, ops]) (by have : (s2.base (K := 14)).size = s1.size := rfl; omega),
      htSz, hheap3, hdisP'F, hkeys'.trans hkeys1, hnd1, spineAt_of_field10 hsp1 h10', htree',
      (extend_pR tb3 _ 19).trans htb3_19,
      by rw [extend_sR]; simp [s2, Store.put, sR_ne_pR],
      by rw [extend_sR]; simp [s2, Store.put, sR_ne_pR, sR_ne (by decide : (1 : Fin 10) ≠ 0), hs1S1],
      by rw [extend_sR]; simp [s2, Store.put, sR_ne_pR, sR_ne (by decide : (4 : Fin 10) ≠ 0), hs1S4],
      by rw [extend_sR]; simp [s2, Store.put, sR_ne_pR, sR_ne (by decide : (5 : Fin 10) ≠ 0), hs1S5]⟩
  | @cons_left _ _ _ rNd rSet r pNd lo hi aP bP loA hiA aA bA cell tailW tailAddrs fs _ _
      ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hr hdisLR hc5 hdisTop htail =>
    have htest1 : (Comparison.equal (pR 2) (pR 19)).target s1 = some false := by
      simp [Comparison.target, hs1R2, hs1R19]
    have hcellLk1 : s1.heap.lookup cell = some cellRow := by
      rw [hs1Heap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hcell)]; exact hcell
    have hpNdInPg : pNd ∈ pg := Finmap.mem_of_lookup_eq_some hlk
    have hpNdNotS : pNd ∉ stkRows := fun m => hdisSP pNd m hpNdInPg
    have hpNdLk1 : s1.heap.lookup pNd = some ndRow := by
      rw [hs1Heap, Finmap.lookup_union_right hpNdNotS,
        Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some ((hkeep1 pNd hpNdInPg).trans hlk))]
      exact (hkeep1 pNd hpNdInPg).trans hlk
    let s1a := (s1.put (pR 3) (.ptr pNd)).put (pR 4) (.ptr tipNd)
    have hev1a : (ops [.read (pR 2) 0 (pR 3), .read (pR 3) 2 (pR 4)] : Script RepairRegs 12).exec s1 = some s1a := by
      simp [ops, Script.exec, Atom.exec, Store.put, hs1R2, hcellLk1, hc0, hpNdLk1, h2, s1a]
    have hrun1a := ((ops [.read (pR 2) 0 (pR 3), .read (pR 3) 2 (pR 4)] : Script RepairRegs 12).sound (pR 17) hev1a).1
    have htestEq : (Comparison.equal (pR 4) (sR 9)).target s1a = some true := by
      simp [Comparison.target, s1a, Store.put, sR_ne_pR, hs1S9]
    let ndRow' := Function.update ndRow 2 (.ptr midNd)
    let pg2 := pg1.insert pNd ndRow'
    let s1b : Store RepairRegs 12 := ⟨s1a.reg, stkRows ∪ (pg2 ∪ frame)⟩
    have hs1bEq : s1a.heap.insert pNd ndRow' = stkRows ∪ (pg2 ∪ frame) := by
      change s1.heap.insert pNd ndRow' = _
      rw [hs1Heap]; apply Finmap.ext_lookup; intro k
      by_cases hk : k = pNd
      · subst hk
        rw [Finmap.lookup_insert, Finmap.lookup_union_right hpNdNotS,
          Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ hk]
        by_cases hS : k ∈ stkRows
        · rw [Finmap.lookup_union_left hS, Finmap.lookup_union_left hS]
        · rw [Finmap.lookup_union_right hS, Finmap.lookup_union_right hS]
          by_cases hP : k ∈ pg1
          · rw [Finmap.lookup_union_left hP,
              Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hP)),
              Finmap.lookup_insert_of_ne _ hk]
          · have hn2 : k ∉ pg2 := fun m => (Finmap.mem_insert.mp m).elim hk hP
            rw [Finmap.lookup_union_right hP, Finmap.lookup_union_right hn2]
    have hev1b : (Script.atom (.write (pR 3) 2 (pR 0)) : Script RepairRegs 12).exec s1a = some s1b := by
      have h0a : s1a.reg (pR 0) = .ptr midNd := by
        simp [s1a, Store.put, pR_ne (by decide : (0 : Fin 20) ≠ 4), pR_ne (by decide : (0 : Fin 20) ≠ 3), hs1R0]
      have h3a : s1a.reg (pR 3) = .ptr pNd := by
        simp [s1a, Store.put, pR_ne (by decide : (3 : Fin 20) ≠ 4)]
      have hlk1a : s1a.heap.lookup pNd = some ndRow := hpNdLk1
      simp only [Script.exec, Atom.exec, h3a, h0a, hlk1a]
      change some ⟨s1a.reg, s1a.heap.insert pNd ndRow'⟩ = some s1b
      rw [hs1bEq]
    have hrun1b := Routine.branch_runs (Q := (Script.atom (.write (pR 3) 3 (pR 0)) : Script RepairRegs 12).code (pR 17))
      htestEq (((Script.atom (.write (pR 3) 2 (pR 0)) : Script RepairRegs 12).sound (pR 17) hev1b).1)
    let s2 := s1b.put (pR 14) .nil
    have hev1c : (assign (.clear (pR 14)) : Script RepairRegs 12).exec s1b = some s2 := rfl
    have hrun1c := ((assign (.clear (pR 14)) : Script RepairRegs 12).sound (pR 17) hev1c).1
    have hrun2 := Routine.branch_runs (P := (ops [.assignment (.copy (pR 0) (sR 0)),
        .assignment (.constant 1 (pR 14))] : Script RepairRegs 12).code (pR 17))
      htest1 (Routine.seq_runs (pR 17) hrun1a (Routine.seq_runs (pR 17) hrun1b hrun1c))
    -- Build `SeekStack` on `pg2` and invoke `closeLoop_runs`!
    have hkeys2 : pg2.keys = arenaList1.toFinset := by
      rw [rows_keys_insert_eq', hkeys1, Finset.insert_eq_of_mem (hkeys1 ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some ((hkeep1 pNd hpNdInPg).trans hlk)))]
    have hdisSP2 : stkRows.Disjoint pg2 := fun k hs hp =>
      hdisSP1 k hs (Finmap.mem_keys.mp (hkeys1 ▸ hkeys2 ▸ Finmap.mem_keys.mpr hp))
    have hdisP2F : pg2.Disjoint frame := fun k hp hf =>
      hdisP1F k (Finmap.mem_keys.mp (hkeys1 ▸ hkeys2 ▸ Finmap.mem_keys.mpr hp)) hf
    have h10_12 : ∀ i row, pg1.lookup i = some row → ∃ row', pg2.lookup i = some row' ∧ row' 10 = row 10 := by
      intro i row rd
      by_cases hi : i = pNd
      · subst i
        have eqR : row = ndRow := Option.some.inj (rd.symm.trans ((hkeep1 pNd hpNdInPg).trans hlk))
        exact ⟨ndRow', Finmap.lookup_insert .., by simp [ndRow', eqR]⟩
      · exact ⟨row, (Finmap.lookup_insert_of_ne _ hi).trans rd, rfl⟩
    have hpNdNotMid : pNd ∉ midSet := fun m =>
      Finset.disjoint_left.mp hdisMid m (hpgKeys ▸ Finmap.mem_keys.mpr hpNdInPg)
    have htMid2 : PageTree childAddr tickets pg2 (RecordKeys.Page.link (.tip a) (.tip b)) midNd midSet :=
      htMid.mono fun x hx => Finmap.lookup_insert_of_ne _ (fun eq => hpNdNotMid (eq ▸ hx))
    have hPsub : ({pNd, loA, hiA, aA, bA} ∪ (tipSet ∪ rSet)) ⊆ arenaList.toFinset := htail.meta_.2.2.2.2
    have hnot5 : ∀ x ∈ ({loA, hiA, aA, bA} : Finset ℕ), x ≠ pNd := fun x hx eq => by
      have hcard := hc5
      have hmem : pNd ∈ ({loA, hiA, aA, bA} : Finset ℕ) := eq ▸ hx
      have : ({pNd, loA, hiA, aA, bA} : Finset ℕ) = {loA, hiA, aA, bA} := Finset.insert_eq_of_mem hmem
      rw [this] at hcard
      have hle4 : ({loA, hiA, aA, bA} : Finset ℕ).card ≤ 4 := by
        calc ({loA, hiA, aA, bA} : Finset ℕ).card
            ≤ ({hiA, aA, bA} : Finset ℕ).card + 1 := Finset.card_insert_le ..
          _ ≤ (({aA, bA} : Finset ℕ).card + 1) + 1 := by gcongr; exact Finset.card_insert_le ..
          _ ≤ (({bA} : Finset ℕ).card + 1) + 1 + 1 := by gcongr; exact Finset.card_insert_le ..
          _ = 4 := by simp
      omega
    have hdisMidR : Disjoint midSet rSet :=
      hdisMid.mono_right (Finset.Subset.trans (Finset.subset_union_right.trans Finset.subset_union_right) hPsub)
    have hdisTop2 : Disjoint ({pNd, loA, hiA, aA, bA} : Finset ℕ) (midSet ∪ rSet) :=
      Finset.disjoint_union_right.mpr ⟨(hdisMid.mono_right (Finset.subset_union_left.trans hPsub)).symm,
        hdisTop.mono_right Finset.subset_union_right⟩
    have hlookup2 : ∀ x ∈ arenaList.toFinset, x ≠ pNd → pg2.lookup x = pg.lookup x := fun x hx hne =>
      (Finmap.lookup_insert_of_ne _ hne).trans (hkeep1 x (Finmap.mem_keys.mp (hpgKeys ▸ hx)))
    have hr2 : PageTree childAddr tickets pg2 r rNd rSet :=
      hr.mono fun x hx =>
        hlookup2 x (hPsub (Finset.mem_union_right _ (Finset.mem_union_right _ hx)))
          (fun eq => Finset.disjoint_left.mp hdisTop (by simp) (Finset.mem_union_right _ (eq ▸ hx)))
    let PSet := ({pNd, loA, hiA, aA, bA} : Finset ℕ) ∪ (tipSet ∪ rSet)
    let newPSet := ({pNd, loA, hiA, aA, bA} : Finset ℕ) ∪ (midSet ∪ rSet)
    have hdisNewP : Disjoint newPSet (arenaList.toFinset \ PSet) :=
      Finset.disjoint_left.mpr fun x hx hs_ => by
        obtain ⟨hAr, hnP⟩ := Finset.mem_sdiff.mp hs_
        rcases Finset.mem_union.mp hx with h5 | hmr
        · exact hnP (Finset.mem_union_left _ h5)
        · rcases Finset.mem_union.mp hmr with hm | hr_
          · exact Finset.disjoint_left.mp hdisMid hm hAr
          · exact hnP (Finset.mem_union_right _ (Finset.mem_union_right _ hr_))
    have houtP : ∀ x ∈ arenaList.toFinset, x ∉ PSet → pg2.lookup x = pg.lookup x := fun x hAr hx =>
      hlookup2 x hAr (fun eq => hx (Finset.mem_union_left _ (by simp [eq])))
    have htail2 := htail.replace_cur (newSet := newPSet) (newP := .fork lo hi aP bP (RecordKeys.Page.link (.tip a) (.tip b)) r) hdisNewP houtP
    have hstk2 : SeekStack childAddr tickets pg2 stkRows midNd midSet (RecordKeys.Page.link (.tip a) (.tip b))
        (.ptr cell) (cell :: tailAddrs) (.left r :: fs) rootNd ((arenaList.toFinset \ PSet) ∪ newPSet) :=
      .cons_left ndRow' cellRow hcell hc0 hc1 hcNot (Finmap.lookup_insert ..)
        (by simp [ndRow', h0]) (by simp [ndRow', h1]) (by simp [ndRow']) (by simp [ndRow', h3])
        (by simp [ndRow', h4]) (by simp [ndRow', h5]) (by simp [ndRow', h6]) (by simp [ndRow', h7])
        (by simp [ndRow', h8]) (by simp [ndRow', h9]) (by simp [ndRow', h11])
        (hlo.mono (hlookup2 loA (hPsub (Finset.mem_union_left _ (by simp))) (hnot5 loA (by simp))))
        (hhi.mono (hlookup2 hiA (hPsub (Finset.mem_union_left _ (by simp))) (hnot5 hiA (by simp))))
        (ha.mono (hlookup2 aA (hPsub (Finset.mem_union_left _ (by simp))) (hnot5 aA (by simp))))
        (hb.mono (hlookup2 bA (hPsub (Finset.mem_union_left _ (by simp))) (hnot5 bA (by simp))))
        hr2 hdisMidR hc5 hdisTop2 htail2
    obtain ⟨tb3, pg', hloop0, hheap3, hdisP'F, hkeys', h10', htree', htb3_19⟩ :=
      closeLoop_runs (tickets := tickets) (frame := frame) htk (.left r :: fs) (s2.base (K := 14))
        rfl hdisSP2 hdisSF hdisP2F hstkKeys htMid2 hstk2
        (by simp [base_pR, s2, s1b, s1a, Store.put, pR_ne (by decide : (2 : Fin 20) ≠ 14),
          pR_ne (by decide : (2 : Fin 20) ≠ 4), pR_ne (by decide : (2 : Fin 20) ≠ 3), hs1R2])
        (by simp [base_pR, s2, Store.put])
        (by simp [base_pR, s2, s1b, s1a, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 14),
          pR_ne (by decide : (19 : Fin 20) ≠ 4), pR_ne (by decide : (19 : Fin 20) ≠ 3), hs1R19])
    have hrun3 := bank14_runs hloop0
    let t := tb3.extend (s2.extra (R := PageRegs) (K := 14))
    have hndStk : (cell :: tailAddrs).Nodup := List.nodup_cons.mpr ⟨hcNot, htail.meta_.1⟩
    have hs1bSz : s1b.size = s1.size := by
      change (stkRows ∪ (pg2 ∪ frame)).keys.card = s1.heap.keys.card
      rw [hs1Heap, rows_union_card (rows_disjoint_union_right.mpr ⟨hdisSP2, hdisSF⟩),
        rows_union_card (rows_disjoint_union_right.mpr ⟨hdisSP1, hdisSF⟩),
        rows_union_card hdisP2F, rows_union_card hdisP1F, hkeys2, hkeys1]
    have htSz : t.size = s.size + 11 - (cell :: tailAddrs).length := by
      have h1 : s1.size = stkRows.keys.card + pg1.keys.card + frame.keys.card := by
        change s1.heap.keys.card = _
        rw [hs1Heap, rows_union_card (rows_disjoint_union_right.mpr ⟨hdisSP1, hdisSF⟩),
          rows_union_card hdisP1F]; omega
      have h2 : t.size = pg'.keys.card + frame.keys.card := by
        change tb3.heap.keys.card = _; rw [hheap3, rows_union_card hdisP'F]
      have h3 : stkRows.keys.card = (cell :: tailAddrs).length := by
        rw [hstkKeys, List.toFinset_card_of_nodup hndStk]
      rw [hkeys', hkeys2, ← hkeys1] at h2; omega
    have h10All : ∀ i row, pg1.lookup i = some row → ∃ row', pg'.lookup i = some row' ∧ row' 10 = row 10 := fun i row rd => by
      obtain ⟨r1, rd1, e1⟩ := h10_12 i row rd
      obtain ⟨r2, rd2, e2⟩ := h10' i r1 rd1
      exact ⟨r2, rd2, e2.trans e1⟩
    have hrunAll := Routine.seq_runs (pR 17) hrun1 (Routine.seq_runs (pR 17) hrun2 hrun3)
    exact ⟨t, pg', rootNd, (arenaList.toFinset \ PSet) ∪ newPSet, arenaList1,
      hrunAll.mono (by simp [Script.cost, ops, assign]; omega)
        (by have : s1a.size = s1.size := rfl; have : (s2.base (K := 14)).size = s1b.size := rfl; omega),
      htSz, hheap3, hdisP'F, hkeys'.trans hkeys2, hnd1, spineAt_of_field10 hsp1 h10All, htree',
      (extend_pR tb3 _ 19).trans htb3_19,
      by rw [extend_sR]; simp [s2, s1b, s1a, Store.put, sR_ne_pR, hs1S0, rs0],
      by rw [extend_sR]; simp [s2, s1b, s1a, Store.put, sR_ne_pR, hs1S1],
      by rw [extend_sR]; simp [s2, s1b, s1a, Store.put, sR_ne_pR, hs1S4],
      by rw [extend_sR]; simp [s2, s1b, s1a, Store.put, sR_ne_pR, hs1S5]⟩
  | @cons_right lNd lSet l _ _ _ pNd lo hi aP bP loA hiA aA bA cell tailW tailAddrs fs _ _
      ndRow cellRow hcell hc0 hc1 hcNot hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb hl hdisLR hc5 hdisTop htail =>
    have htest1 : (Comparison.equal (pR 2) (pR 19)).target s1 = some false := by
      simp [Comparison.target, hs1R2, hs1R19]
    have hcellLk1 : s1.heap.lookup cell = some cellRow := by
      rw [hs1Heap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hcell)]; exact hcell
    have hpNdInPg : pNd ∈ pg := Finmap.mem_of_lookup_eq_some hlk
    have hpNdNotS : pNd ∉ stkRows := fun m => hdisSP pNd m hpNdInPg
    have hpNdLk1 : s1.heap.lookup pNd = some ndRow := by
      rw [hs1Heap, Finmap.lookup_union_right hpNdNotS,
        Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some ((hkeep1 pNd hpNdInPg).trans hlk))]
      exact (hkeep1 pNd hpNdInPg).trans hlk
    let s1a := (s1.put (pR 3) (.ptr pNd)).put (pR 4) (.ptr lNd)
    have hev1a : (ops [.read (pR 2) 0 (pR 3), .read (pR 3) 2 (pR 4)] : Script RepairRegs 12).exec s1 = some s1a := by
      simp [ops, Script.exec, Atom.exec, Store.put, hs1R2, hcellLk1, hc0, hpNdLk1, h2, s1a]
    have hrun1a := ((ops [.read (pR 2) 0 (pR 3), .read (pR 3) 2 (pR 4)] : Script RepairRegs 12).sound (pR 17) hev1a).1
    have hlNeTip : lNd ≠ tipNd := pageTree_disjoint_roots hl htip hdisLR
    have htestEq : (Comparison.equal (pR 4) (sR 9)).target s1a = some false := by
      simp [Comparison.target, s1a, Store.put, sR_ne_pR, hs1S9, hlNeTip]
    let ndRow' := Function.update ndRow 3 (.ptr midNd)
    let pg2 := pg1.insert pNd ndRow'
    let s1b : Store RepairRegs 12 := ⟨s1a.reg, stkRows ∪ (pg2 ∪ frame)⟩
    have hs1bEq : s1a.heap.insert pNd ndRow' = stkRows ∪ (pg2 ∪ frame) := by
      change s1.heap.insert pNd ndRow' = _
      rw [hs1Heap]; apply Finmap.ext_lookup; intro k
      by_cases hk : k = pNd
      · subst hk
        rw [Finmap.lookup_insert, Finmap.lookup_union_right hpNdNotS,
          Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ hk]
        by_cases hS : k ∈ stkRows
        · rw [Finmap.lookup_union_left hS, Finmap.lookup_union_left hS]
        · rw [Finmap.lookup_union_right hS, Finmap.lookup_union_right hS]
          by_cases hP : k ∈ pg1
          · rw [Finmap.lookup_union_left hP,
              Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hP)),
              Finmap.lookup_insert_of_ne _ hk]
          · have hn2 : k ∉ pg2 := fun m => (Finmap.mem_insert.mp m).elim hk hP
            rw [Finmap.lookup_union_right hP, Finmap.lookup_union_right hn2]
    have hev1b : (Script.atom (.write (pR 3) 3 (pR 0)) : Script RepairRegs 12).exec s1a = some s1b := by
      have h0a : s1a.reg (pR 0) = .ptr midNd := by
        simp [s1a, Store.put, pR_ne (by decide : (0 : Fin 20) ≠ 4), pR_ne (by decide : (0 : Fin 20) ≠ 3), hs1R0]
      have h3a : s1a.reg (pR 3) = .ptr pNd := by
        simp [s1a, Store.put, pR_ne (by decide : (3 : Fin 20) ≠ 4)]
      have hlk1a : s1a.heap.lookup pNd = some ndRow := hpNdLk1
      simp only [Script.exec, Atom.exec, h3a, h0a, hlk1a]
      change some ⟨s1a.reg, s1a.heap.insert pNd ndRow'⟩ = some s1b
      rw [hs1bEq]
    have hrun1b := Routine.branch_runs (P := (Script.atom (.write (pR 3) 2 (pR 0)) : Script RepairRegs 12).code (pR 17))
      htestEq (((Script.atom (.write (pR 3) 3 (pR 0)) : Script RepairRegs 12).sound (pR 17) hev1b).1)
    let s2 := s1b.put (pR 14) .nil
    have hev1c : (assign (.clear (pR 14)) : Script RepairRegs 12).exec s1b = some s2 := rfl
    have hrun1c := ((assign (.clear (pR 14)) : Script RepairRegs 12).sound (pR 17) hev1c).1
    have hrun2 := Routine.branch_runs (P := (ops [.assignment (.copy (pR 0) (sR 0)),
        .assignment (.constant 1 (pR 14))] : Script RepairRegs 12).code (pR 17))
      htest1 (Routine.seq_runs (pR 17) hrun1a (Routine.seq_runs (pR 17) hrun1b hrun1c))
    have hkeys2 : pg2.keys = arenaList1.toFinset := by
      rw [rows_keys_insert_eq', hkeys1, Finset.insert_eq_of_mem (hkeys1 ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some ((hkeep1 pNd hpNdInPg).trans hlk)))]
    have hdisSP2 : stkRows.Disjoint pg2 := fun k hs hp =>
      hdisSP1 k hs (Finmap.mem_keys.mp (hkeys1 ▸ hkeys2 ▸ Finmap.mem_keys.mpr hp))
    have hdisP2F : pg2.Disjoint frame := fun k hp hf =>
      hdisP1F k (Finmap.mem_keys.mp (hkeys1 ▸ hkeys2 ▸ Finmap.mem_keys.mpr hp)) hf
    have h10_12 : ∀ i row, pg1.lookup i = some row → ∃ row', pg2.lookup i = some row' ∧ row' 10 = row 10 := by
      intro i row rd
      by_cases hi : i = pNd
      · subst i
        have eqR : row = ndRow := Option.some.inj (rd.symm.trans ((hkeep1 pNd hpNdInPg).trans hlk))
        exact ⟨ndRow', Finmap.lookup_insert .., by simp [ndRow', eqR]⟩
      · exact ⟨row, (Finmap.lookup_insert_of_ne _ hi).trans rd, rfl⟩
    have hpNdNotMid : pNd ∉ midSet := fun m =>
      Finset.disjoint_left.mp hdisMid m (hpgKeys ▸ Finmap.mem_keys.mpr hpNdInPg)
    have htMid2 : PageTree childAddr tickets pg2 (RecordKeys.Page.link (.tip a) (.tip b)) midNd midSet :=
      htMid.mono fun x hx => Finmap.lookup_insert_of_ne _ (fun eq => hpNdNotMid (eq ▸ hx))
    have hPsub : ({pNd, loA, hiA, aA, bA} ∪ (lSet ∪ tipSet)) ⊆ arenaList.toFinset := htail.meta_.2.2.2.2
    have hnot5 : ∀ x ∈ ({loA, hiA, aA, bA} : Finset ℕ), x ≠ pNd := fun x hx eq => by
      have hcard := hc5
      have hmem : pNd ∈ ({loA, hiA, aA, bA} : Finset ℕ) := eq ▸ hx
      have : ({pNd, loA, hiA, aA, bA} : Finset ℕ) = {loA, hiA, aA, bA} := Finset.insert_eq_of_mem hmem
      rw [this] at hcard
      have hle4 : ({loA, hiA, aA, bA} : Finset ℕ).card ≤ 4 := by
        calc ({loA, hiA, aA, bA} : Finset ℕ).card
            ≤ ({hiA, aA, bA} : Finset ℕ).card + 1 := Finset.card_insert_le ..
          _ ≤ (({aA, bA} : Finset ℕ).card + 1) + 1 := by gcongr; exact Finset.card_insert_le ..
          _ ≤ (({bA} : Finset ℕ).card + 1) + 1 + 1 := by gcongr; exact Finset.card_insert_le ..
          _ = 4 := by simp
      omega
    have hdisLMid : Disjoint lSet midSet :=
      (hdisMid.mono_right (Finset.Subset.trans (Finset.subset_union_left.trans Finset.subset_union_right) hPsub)).symm
    have hdisTop2 : Disjoint ({pNd, loA, hiA, aA, bA} : Finset ℕ) (lSet ∪ midSet) :=
      Finset.disjoint_union_right.mpr ⟨hdisTop.mono_right Finset.subset_union_left,
        (hdisMid.mono_right (Finset.subset_union_left.trans hPsub)).symm⟩
    have hlookup2 : ∀ x ∈ arenaList.toFinset, x ≠ pNd → pg2.lookup x = pg.lookup x := fun x hx hne =>
      (Finmap.lookup_insert_of_ne _ hne).trans (hkeep1 x (Finmap.mem_keys.mp (hpgKeys ▸ hx)))
    have hl2 : PageTree childAddr tickets pg2 l lNd lSet :=
      hl.mono fun x hx =>
        hlookup2 x (hPsub (Finset.mem_union_right _ (Finset.mem_union_left _ hx)))
          (fun eq => Finset.disjoint_left.mp hdisTop (by simp) (Finset.mem_union_left _ (eq ▸ hx)))
    let PSet := ({pNd, loA, hiA, aA, bA} : Finset ℕ) ∪ (lSet ∪ tipSet)
    let newPSet := ({pNd, loA, hiA, aA, bA} : Finset ℕ) ∪ (lSet ∪ midSet)
    have hdisNewP : Disjoint newPSet (arenaList.toFinset \ PSet) :=
      Finset.disjoint_left.mpr fun x hx hs_ => by
        obtain ⟨hAr, hnP⟩ := Finset.mem_sdiff.mp hs_
        rcases Finset.mem_union.mp hx with h5 | hlm
        · exact hnP (Finset.mem_union_left _ h5)
        · rcases Finset.mem_union.mp hlm with hl_ | hm
          · exact hnP (Finset.mem_union_right _ (Finset.mem_union_left _ hl_))
          · exact Finset.disjoint_left.mp hdisMid hm hAr
    have houtP : ∀ x ∈ arenaList.toFinset, x ∉ PSet → pg2.lookup x = pg.lookup x := fun x hAr hx =>
      hlookup2 x hAr (fun eq => hx (Finset.mem_union_left _ (by simp [eq])))
    have htail2 := htail.replace_cur (newSet := newPSet) (newP := .fork lo hi aP bP l (RecordKeys.Page.link (.tip a) (.tip b))) hdisNewP houtP
    have hstk2 : SeekStack childAddr tickets pg2 stkRows midNd midSet (RecordKeys.Page.link (.tip a) (.tip b))
        (.ptr cell) (cell :: tailAddrs) (.right l :: fs) rootNd ((arenaList.toFinset \ PSet) ∪ newPSet) :=
      .cons_right ndRow' cellRow hcell hc0 hc1 hcNot (Finmap.lookup_insert ..)
        (by simp [ndRow', h0]) (by simp [ndRow', h1]) (by simp [ndRow', h2]) (by simp [ndRow'])
        (by simp [ndRow', h4]) (by simp [ndRow', h5]) (by simp [ndRow', h6]) (by simp [ndRow', h7])
        (by simp [ndRow', h8]) (by simp [ndRow', h9]) (by simp [ndRow', h11])
        (hlo.mono (hlookup2 loA (hPsub (Finset.mem_union_left _ (by simp))) (hnot5 loA (by simp))))
        (hhi.mono (hlookup2 hiA (hPsub (Finset.mem_union_left _ (by simp))) (hnot5 hiA (by simp))))
        (ha.mono (hlookup2 aA (hPsub (Finset.mem_union_left _ (by simp))) (hnot5 aA (by simp))))
        (hb.mono (hlookup2 bA (hPsub (Finset.mem_union_left _ (by simp))) (hnot5 bA (by simp))))
        hl2 hdisLMid hc5 hdisTop2 htail2
    obtain ⟨tb3, pg', hloop0, hheap3, hdisP'F, hkeys', h10', htree', htb3_19⟩ :=
      closeLoop_runs (tickets := tickets) (frame := frame) htk (.right l :: fs) (s2.base (K := 14))
        rfl hdisSP2 hdisSF hdisP2F hstkKeys htMid2 hstk2
        (by simp [base_pR, s2, s1b, s1a, Store.put, pR_ne (by decide : (2 : Fin 20) ≠ 14),
          pR_ne (by decide : (2 : Fin 20) ≠ 4), pR_ne (by decide : (2 : Fin 20) ≠ 3), hs1R2])
        (by simp [base_pR, s2, Store.put])
        (by simp [base_pR, s2, s1b, s1a, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 14),
          pR_ne (by decide : (19 : Fin 20) ≠ 4), pR_ne (by decide : (19 : Fin 20) ≠ 3), hs1R19])
    have hrun3 := bank14_runs hloop0
    let t := tb3.extend (s2.extra (R := PageRegs) (K := 14))
    have hndStk : (cell :: tailAddrs).Nodup := List.nodup_cons.mpr ⟨hcNot, htail.meta_.1⟩
    have hs1bSz : s1b.size = s1.size := by
      change (stkRows ∪ (pg2 ∪ frame)).keys.card = s1.heap.keys.card
      rw [hs1Heap, rows_union_card (rows_disjoint_union_right.mpr ⟨hdisSP2, hdisSF⟩),
        rows_union_card (rows_disjoint_union_right.mpr ⟨hdisSP1, hdisSF⟩),
        rows_union_card hdisP2F, rows_union_card hdisP1F, hkeys2, hkeys1]
    have htSz : t.size = s.size + 11 - (cell :: tailAddrs).length := by
      have h1 : s1.size = stkRows.keys.card + pg1.keys.card + frame.keys.card := by
        change s1.heap.keys.card = _
        rw [hs1Heap, rows_union_card (rows_disjoint_union_right.mpr ⟨hdisSP1, hdisSF⟩),
          rows_union_card hdisP1F]; omega
      have h2 : t.size = pg'.keys.card + frame.keys.card := by
        change tb3.heap.keys.card = _; rw [hheap3, rows_union_card hdisP'F]
      have h3 : stkRows.keys.card = (cell :: tailAddrs).length := by
        rw [hstkKeys, List.toFinset_card_of_nodup hndStk]
      rw [hkeys', hkeys2, ← hkeys1] at h2; omega
    have h10All : ∀ i row, pg1.lookup i = some row → ∃ row', pg'.lookup i = some row' ∧ row' 10 = row 10 := fun i row rd => by
      obtain ⟨r1, rd1, e1⟩ := h10_12 i row rd
      obtain ⟨r2, rd2, e2⟩ := h10' i r1 rd1
      exact ⟨r2, rd2, e2.trans e1⟩
    have hrunAll := Routine.seq_runs (pR 17) hrun1 (Routine.seq_runs (pR 17) hrun2 hrun3)
    exact ⟨t, pg', rootNd, (arenaList.toFinset \ PSet) ∪ newPSet, arenaList1,
      hrunAll.mono (by simp [Script.cost, ops, assign]; omega)
        (by have : s1a.size = s1.size := rfl; have : (s2.base (K := 14)).size = s1b.size := rfl; omega),
      htSz, hheap3, hdisP'F, hkeys'.trans hkeys2, hnd1, spineAt_of_field10 hsp1 h10All, htree',
      (extend_pR tb3 _ 19).trans htb3_19,
      by rw [extend_sR]; simp [s2, s1b, s1a, Store.put, sR_ne_pR, hs1S0, rs0],
      by rw [extend_sR]; simp [s2, s1b, s1a, Store.put, sR_ne_pR, hs1S1],
      by rw [extend_sR]; simp [s2, s1b, s1a, Store.put, sR_ne_pR, hs1S4],
      by rw [extend_sR]; simp [s2, s1b, s1a, Store.put, sR_ne_pR, hs1S5]⟩

/-! ### 3. In-Place Item-List Split (`splitItems12`) -/

private theorem itemOwned_length_eq {α} {childAddr : α → ℕ} {tickets h : Rows 12} {xs w addrs}
    (hl : ItemOwned12 childAddr tickets h xs w addrs) : addrs.length = xs.length := by
  induction hl with
  | nil => rfl
  | cons _ _ _ _ _ _ _ _ _ _ ih => simpa using congrArg Nat.succ ih

private theorem itemOwned_nodup {α} {childAddr : α → ℕ} {tickets h : Rows 12} {xs w addrs}
    (hl : ItemOwned12 childAddr tickets h xs w addrs) : addrs.Nodup := by
  induction hl with
  | nil => exact List.nodup_nil
  | cons _ _ _ _ _ _ _ _ hfr _ ih => exact List.nodup_cons.mpr ⟨hfr, ih⟩

private theorem itemOwned_head_eq {α} {childAddr : α → ℕ} {tickets h : Rows 12} {xs w addrs}
    (hl : ItemOwned12 childAddr tickets h xs w addrs) : w = Arena.front addrs .nil := by
  cases hl <;> rfl

/-- Partition an `ItemOwned12` list at `g` (`1 ≤ g < xs.length`) by clearing `field 10` on cell `g - 1`. -/
theorem itemOwned_split_at {α} {childAddr : α → ℕ} {tickets : Rows 12} :
    ∀ (g : ℕ) {itemRows restFrame : Rows 12} {xs : List (RecordKeys.Item α)} {w : Word} {addrs : List ℕ},
      ItemOwned12 childAddr tickets (itemRows ∪ restFrame) xs w addrs →
      itemRows.Disjoint restFrame → itemRows.keys = addrs.toFinset →
      1 ≤ g → g < xs.length →
      ∃ (lastCell : ℕ) (lastRow : Fin 12 → Word) (h1 h2 : ℕ) (leftRows rightRows : Rows 12),
        w = .ptr h1 ∧
        addrs[g - 1]? = some lastCell ∧
        itemRows.lookup lastCell = some lastRow ∧
        lastRow 10 = .ptr h2 ∧
        itemRows.insert lastCell (Function.update lastRow 10 .nil) = leftRows ∪ rightRows ∧
        leftRows.Disjoint rightRows ∧ leftRows.Disjoint restFrame ∧ rightRows.Disjoint restFrame ∧
        leftRows.keys = (addrs.take g).toFinset ∧ rightRows.keys = (addrs.drop g).toFinset ∧
        Arena.SpineAt (F := 10) 10 leftRows (addrs.take g) ∧
        Arena.SpineAt (F := 10) 10 rightRows (addrs.drop g) ∧
        ItemOwned12 childAddr tickets (leftRows ∪ rightRows ∪ restFrame) (xs.take g) (.ptr h1) (addrs.take g) ∧
        ItemOwned12 childAddr tickets (leftRows ∪ rightRows ∪ restFrame) (xs.drop g) (.ptr h2) (addrs.drop g) := by
  intro g
  induction g with
  | zero => intro _ _ _ _ _ _ _ _ h; omega
  | succ k ih =>
    intro itemRows restFrame xs w addrs hl hdis hkeys _ hlt
    cases hl with
    | nil => simp at hlt
    | @cons e tail cell next restAddrs loA hiA row lk d lo hi lnk hlo hhi hfr htail =>
      have hcIn : cell ∈ itemRows := Finmap.mem_keys.mp (hkeys ▸ List.mem_toFinset.mpr List.mem_cons_self)
      have hlkI : itemRows.lookup cell = some row := by rwa [Finmap.lookup_union_left hcIn] at lk
      cases k with
      | zero =>
        cases htail with
        | nil => simp at hlt
        | @cons e2 tail2 h2 next2 rest2 loA2 hiA2 row2 lk2 d2 lo2 hi2 lnk2 hlo2 hhi2 hfr2 htail2 =>
          let row' := Function.update row 10 .nil
          let leftRows : Rows 12 := (∅ : Rows 12).insert cell row'
          let rightRows : Rows 12 := itemRows.erase cell
          have hdisLR : leftRows.Disjoint rightRows := fun x ha hb => by
            rcases Finmap.mem_insert.mp ha with rfl | hne
            · exact (Finmap.mem_erase.mp hb).1 rfl
            · exact Finmap.notMem_empty hne
          have hdisLF : leftRows.Disjoint restFrame := fun x ha hb => by
            rcases Finmap.mem_insert.mp ha with rfl | hne
            · exact hdis x hcIn hb
            · exact Finmap.notMem_empty hne
          have hdisRF : rightRows.Disjoint restFrame := fun x ha hb =>
            hdis x (Finmap.mem_erase.mp ha).2 hb
          have hinsEq : itemRows.insert cell row' = leftRows ∪ rightRows := by
            apply Finmap.ext_lookup; intro x
            by_cases hx : x = cell
            · subst hx; rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
            · have hnl : x ∉ leftRows := fun m => (Finmap.mem_insert.mp m).elim hx Finmap.notMem_empty
              rw [Finmap.lookup_insert_of_ne _ hx, Finmap.lookup_union_right hnl, Finmap.lookup_erase_ne hx]
          have hlkR : rightRows.keys = (h2 :: rest2).toFinset := by
            ext x; simp only [rightRows, Finmap.mem_keys, Finmap.mem_erase, List.mem_toFinset]
            rw [← Finmap.mem_keys, hkeys]; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
            constructor
            · rintro ⟨hne, rfl | hm⟩
              · exact (hne rfl).elim
              · exact List.mem_cons.mpr hm
            · exact fun hm => ⟨fun eq => hfr (eq ▸ hm), .inr (List.mem_cons.mp hm)⟩
          have hupdEq : (leftRows ∪ rightRows ∪ restFrame) =
              (itemRows ∪ restFrame).insert cell row' := by
            rw [← hinsEq]; apply Finmap.ext_lookup; intro x
            by_cases hx : x = cell
            · subst hx; rw [Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert, Finmap.lookup_insert]
            · rw [Finmap.lookup_insert_of_ne _ hx]
              by_cases hI : x ∈ itemRows
              · rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hI)),
                  Finmap.lookup_insert_of_ne _ hx, Finmap.lookup_union_left hI]
              · have hnI' : x ∉ itemRows.insert cell row' := fun m => (Finmap.mem_insert.mp m).elim hx hI
                rw [Finmap.lookup_union_right hnI', Finmap.lookup_union_right hI]
          have htailOrig : ItemOwned12 childAddr tickets (itemRows ∪ restFrame) (e2 :: tail2) (.ptr h2) (h2 :: rest2) :=
            .cons row2 lk2 d2 lo2 hi2 lnk2 hlo2 hhi2 hfr2 htail2
          have htailUpd : ∀ {ys w' as_},
              ItemOwned12 childAddr tickets (itemRows ∪ restFrame) ys w' as_ →
              cell ∉ as_ →
              ItemOwned12 childAddr tickets ((itemRows ∪ restFrame).insert cell row') ys w' as_ := by
            intro ys w' as_ h
            induction h with
            | nil => intro _; exact .nil
            | @cons e' ys' c' nx' as' lo' hi' r' lk' d' lo'e hi'e lnk' hlo' hhi' hfr' _ ih' =>
              intro hnc
              have hne : c' ≠ cell := fun eq => hnc (eq ▸ List.mem_cons_self)
              exact .cons r' ((Finmap.lookup_insert_of_ne _ hne).trans lk') d' lo'e hi'e lnk'
                (keyOwned12_upd10 hlo' lk) (keyOwned12_upd10 hhi' lk) hfr'
                (ih' (fun m => hnc (List.mem_cons_of_mem _ m)))
          have hspRight : ∀ {ys w' as_},
              ItemOwned12 childAddr tickets (itemRows ∪ restFrame) ys w' as_ →
              (∀ a ∈ as_, a ∈ rightRows) →
              Arena.SpineAt (F := 10) 10 rightRows as_ := by
            intro ys w' as_ h
            induction h with
            | nil => intro _; trivial
            | @cons _ _ c' _ _ _ _ r' lk' _ _ _ lnk' _ _ _ t' ih' =>
              intro hm
              have hc'R : c' ∈ rightRows := hm c' List.mem_cons_self
              have hc'I : c' ∈ itemRows := (Finmap.mem_erase.mp hc'R).2
              have hne : c' ≠ cell := (Finmap.mem_erase.mp hc'R).1
              rw [Finmap.lookup_union_left hc'I] at lk'
              exact ⟨⟨r', (Finmap.lookup_erase_ne hne).trans lk', lnk'.trans (itemOwned_head_eq t')⟩,
                ih' (fun a ha => hm a (List.mem_cons_of_mem _ ha))⟩
          refine ⟨cell, row, cell, h2, leftRows, rightRows, rfl, rfl, hlkI, lnk, hinsEq,
            hdisLR, hdisLF, hdisRF, by simp [leftRows, rows_keys_insert_eq'], hlkR,
            ⟨⟨row', Finmap.lookup_insert .., by simp [row', Arena.front]⟩, trivial⟩,
            hspRight htailOrig (fun a ha => Finmap.mem_keys.mp (hlkR ▸ List.mem_toFinset.mpr ha)),
            ?_, ?_⟩
          · rw [hupdEq]
            exact .cons row' (Finmap.lookup_insert ..) (by simp [row', d]) (by simp [row', lo]) (by simp [row', hi])
              (by simp [row']) (keyOwned12_upd10 hlo lk) (keyOwned12_upd10 hhi lk) (by simp) .nil
          · rw [hupdEq]; exact htailUpd htailOrig hfr
      | succ m =>
        let itemRows1 := itemRows.erase cell
        let restFrame1 := ((∅ : Rows 12).insert cell row) ∪ restFrame
        have hdis1 : itemRows1.Disjoint restFrame1 := fun x ha hb => by
          have ⟨hne, hI⟩ := Finmap.mem_erase.mp ha
          rcases Finmap.mem_union.mp hb with hb1 | hb2
          · exact (Finmap.mem_insert.mp hb1).elim hne Finmap.notMem_empty
          · exact hdis x hI hb2
        have hkeys1 : itemRows1.keys = restAddrs.toFinset := by
          ext x; simp only [itemRows1, Finmap.mem_keys, Finmap.mem_erase, List.mem_toFinset]
          rw [← Finmap.mem_keys, hkeys]; simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset]
          constructor
          · rintro ⟨hne, rfl | hm⟩
            · exact (hne rfl).elim
            · exact hm
          · exact fun hm => ⟨fun eq => hfr (eq ▸ hm), .inr hm⟩
        have hunionEq1 : itemRows1 ∪ restFrame1 = itemRows ∪ restFrame := by
          apply Finmap.ext_lookup; intro x
          by_cases hx : x = cell
          · subst x
            have hn1 : cell ∉ itemRows1 := fun m => (Finmap.mem_erase.mp m).1 rfl
            rw [Finmap.lookup_union_right hn1, Finmap.lookup_union_left (rows_mem_insert_self ..),
              Finmap.lookup_insert, Finmap.lookup_union_left hcIn, hlkI]
          · have hnc : x ∉ (∅ : Rows 12).insert cell row := fun m => (Finmap.mem_insert.mp m).elim hx Finmap.notMem_empty
            by_cases hI : x ∈ itemRows
            · have hI1 : x ∈ itemRows1 := Finmap.mem_erase.mpr ⟨hx, hI⟩
              rw [Finmap.lookup_union_left hI1, Finmap.lookup_erase_ne hx, Finmap.lookup_union_left hI]
            · have hnI1 : x ∉ itemRows1 := fun m => hI (Finmap.mem_erase.mp m).2
              rw [Finmap.lookup_union_right hnI1, Finmap.lookup_union_right hnc, Finmap.lookup_union_right hI]
        obtain ⟨lastCell, lastRow, h1', h2, leftRows1, rightRows, hnextEq, hlastIdx, hlastLk1, hlast10,
            hinsEq1, hdisLR1, hdisLF1, hdisRF1, hlkL1, hlkR, hspL1, hspR, hownL1, hownR⟩ :=
          ih (itemRows := itemRows1) (restFrame := restFrame1)
            (hunionEq1.symm ▸ htail) hdis1 hkeys1 (by omega) (by simp at hlt; omega)
        have hlastNeC : lastCell ≠ cell := (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some hlastLk1)).1
        have hlastLk : itemRows.lookup lastCell = some lastRow := by
          rwa [Finmap.lookup_erase_ne hlastNeC] at hlastLk1
        have hcNotL1 : cell ∉ leftRows1 := fun m => hdisLF1 cell m (Finmap.mem_union.mpr (.inl (rows_mem_insert_self ..)))
        have hcNotR : cell ∉ rightRows := fun m => hdisRF1 cell m (Finmap.mem_union.mpr (.inl (rows_mem_insert_self ..)))
        let leftRows := leftRows1.insert cell row
        have hdisLR : leftRows.Disjoint rightRows := fun x ha hb =>
          (Finmap.mem_insert.mp ha).elim (fun eq => hcNotR (eq ▸ hb)) (fun hm => hdisLR1 x hm hb)
        have hdisLF : leftRows.Disjoint restFrame := fun x ha hb =>
          (Finmap.mem_insert.mp ha).elim (fun eq => hdis x (eq ▸ hcIn) hb) (fun hm => hdisLF1 x hm (Finmap.mem_union.mpr (.inr hb)))
        have hdisRF : rightRows.Disjoint restFrame := fun x ha hb =>
          hdisRF1 x ha (Finmap.mem_union.mpr (.inr hb))
        have hinsEq : itemRows.insert lastCell (Function.update lastRow 10 .nil) = leftRows ∪ rightRows := by
          apply Finmap.ext_lookup; intro x
          by_cases hxc : x = cell
          · subst x
            rw [Finmap.lookup_insert_of_ne _ hlastNeC.symm, hlkI,
              Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
          · have h1 := congrArg (Finmap.lookup x) hinsEq1
            by_cases hxL : x = lastCell
            · subst x
              rw [Finmap.lookup_insert] at h1 ⊢
              by_cases hInL1 : lastCell ∈ leftRows1
              · rw [Finmap.lookup_union_left hInL1] at h1
                rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hInL1)),
                  Finmap.lookup_insert_of_ne _ hxc, ← h1]
              · rw [Finmap.lookup_union_right hInL1] at h1
                have hnL : lastCell ∉ leftRows := fun m => (Finmap.mem_insert.mp m).elim hxc hInL1
                rw [Finmap.lookup_union_right hnL, ← h1]
            · rw [Finmap.lookup_insert_of_ne _ hxL, Finmap.lookup_erase_ne hxc] at h1
              rw [Finmap.lookup_insert_of_ne _ hxL, h1]
              by_cases hInL1 : x ∈ leftRows1
              · rw [Finmap.lookup_union_left hInL1, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hInL1)),
                  Finmap.lookup_insert_of_ne _ hxc]
              · have hnL : x ∉ leftRows := fun m => (Finmap.mem_insert.mp m).elim hxc hInL1
                rw [Finmap.lookup_union_right hInL1, Finmap.lookup_union_right hnL]
        have hunionFinal : leftRows ∪ rightRows ∪ restFrame = leftRows1 ∪ rightRows ∪ restFrame1 := by
          apply Finmap.ext_lookup; intro x
          by_cases hxc : x = cell
          · subst x
            have hnLR1 : cell ∉ leftRows1 ∪ rightRows := fun m => (Finmap.mem_union.mp m).elim hcNotL1 hcNotR
            rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (rows_mem_insert_self ..))),
              Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert,
              Finmap.lookup_union_right hnLR1, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
          · have hnc : x ∉ (∅ : Rows 12).insert cell row := fun m => (Finmap.mem_insert.mp m).elim hxc Finmap.notMem_empty
            by_cases hL1 : x ∈ leftRows1
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_insert.mpr (.inr hL1)))),
                Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hL1)), Finmap.lookup_insert_of_ne _ hxc,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hL1)), Finmap.lookup_union_left hL1]
            · have hnL : x ∉ leftRows := fun m => (Finmap.mem_insert.mp m).elim hxc hL1
              by_cases hR : x ∈ rightRows
              · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hR)), Finmap.lookup_union_right hnL,
                  Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hR)), Finmap.lookup_union_right hL1]
              · have hn1 : x ∉ leftRows ∪ rightRows := fun m => (Finmap.mem_union.mp m).elim hnL hR
                have hn2 : x ∉ leftRows1 ∪ rightRows := fun m => (Finmap.mem_union.mp m).elim hL1 hR
                rw [Finmap.lookup_union_right hn1, Finmap.lookup_union_right hn2, Finmap.lookup_union_right hnc]
        have hupdFull : leftRows ∪ rightRows ∪ restFrame =
            (itemRows ∪ restFrame).insert lastCell (Function.update lastRow 10 .nil) := by
          rw [← hinsEq]; apply Finmap.ext_lookup; intro x
          by_cases hx : x = lastCell
          · subst hx; rw [Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ hx]
            by_cases hI : x ∈ itemRows
            · rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hI)),
                Finmap.lookup_insert_of_ne _ hx, Finmap.lookup_union_left hI]
            · have hnI' : x ∉ itemRows.insert lastCell (Function.update lastRow 10 .nil) :=
                fun m => (Finmap.mem_insert.mp m).elim hx hI
              rw [Finmap.lookup_union_right hnI', Finmap.lookup_union_right hI]
        have hlkLastFull : (itemRows ∪ restFrame).lookup lastCell = some lastRow := by
          rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hlastLk)]; exact hlastLk
        have hspL : Arena.SpineAt (F := 10) 10 leftRows (cell :: restAddrs.take (m + 1)) := by
          have hhdL1 : Arena.front (restAddrs.take (m + 1)) .nil = .ptr h1' := by
            rw [← itemOwned_head_eq hownL1]
          have htailSp : ∀ {as_ : List ℕ}, (∀ a ∈ as_, a ∈ leftRows1) →
              Arena.SpineAt (F := 10) 10 leftRows1 as_ → Arena.SpineAt (F := 10) 10 leftRows as_ := by
            intro as_ hm h
            induction as_ with
            | nil => trivial
            | cons a as' ih' =>
              obtain ⟨⟨r', lk', lnk'⟩, rt⟩ := h
              have hne : a ≠ cell := fun eq => hcNotL1 (eq ▸ hm a List.mem_cons_self)
              exact ⟨⟨r', (Finmap.lookup_insert_of_ne _ hne).trans lk', lnk'⟩,
                ih' (fun y hy => hm y (List.mem_cons_of_mem _ hy)) rt⟩
          exact ⟨⟨row, Finmap.lookup_insert .., lnk.trans (hnextEq.trans hhdL1.symm)⟩,
            htailSp (fun a ha => Finmap.mem_keys.mp (hlkL1 ▸ List.mem_toFinset.mpr ha)) hspL1⟩
        refine ⟨lastCell, lastRow, cell, h2, leftRows, rightRows, rfl,
          by simpa [Nat.succ_sub_one] using hlastIdx, hlastLk, hlast10, hinsEq,
          hdisLR, hdisLF, hdisRF,
          by simp [leftRows, rows_keys_insert_eq', hlkL1, List.toFinset_cons],
          by simpa using hlkR,
          by simpa using hspL,
          by simpa using hspR,
          ?_, by simpa [hunionFinal] using hownR⟩
        simp only [List.take_succ_cons]
        have hcNotTake : cell ∉ restAddrs.take (m + 1) := fun mm => hfr (List.mem_of_mem_take mm)
        refine .cons row ?_ d lo hi (lnk.trans hnextEq)
          (hupdFull ▸ keyOwned12_upd10 hlo hlkLastFull)
          (hupdFull ▸ keyOwned12_upd10 hhi hlkLastFull)
          hcNotTake (by simpa [hunionFinal] using hownL1)
        rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (rows_mem_insert_self ..))),
          Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]

def splitWalkBody12 : Routine RepairRegs 12 :=
  (ops [.read (pR 0) 10 (pR 0),
    .assignment (.arithmetic .add (pR 1) (pR 2) (pR 1))] : Script RepairRegs 12).code (pR 17)

/-- Split `ItemOwned12` list headed at `sR 6` at position `g = sR 4` (`1 ≤ g < xs.length`),
clearing `addrs[g - 1][10] := .nil` and storing the second head in `sR 7`. -/
def splitItems12 : Routine RepairRegs 12 :=
  .seq (pR 17)
    ((ops [.assignment (.copy (sR 6) (pR 0)),
      .assignment (.constant 1 (pR 1)),
      .assignment (.constant 1 (pR 2))] : Script RepairRegs 12).code (pR 17))
  (.seq (pR 17)
    (Routine.repeatWhile (.less (pR 1) (sR 4)) (pR 17) splitWalkBody12)
    ((ops [.read (pR 0) 10 (sR 7),
      .write (pR 0) 10 (pR 19)] : Script RepairRegs 12).code (pR 17)))

private theorem splitWalk_runs {α} {childAddr : α → ℕ} {tickets : Rows 12}
    {xs : List (RecordKeys.Item α)} {addrs : List ℕ}
    (g : ℕ) :
    ∀ (k i : ℕ) (cur : ℕ) (s : Store RepairRegs 12),
      ItemOwned12 childAddr tickets s.heap (xs.drop i) (.ptr cur) (addrs.drop i) →
      i + 1 + k = g → g < xs.length →
      s.reg (pR 0) = .ptr cur →
      s.reg (pR 1) = .scalar ((i + 1 : ℕ) : ℝ) →
      s.reg (pR 2) = .scalar 1 →
      s.reg (sR 4) = .scalar (g : ℝ) →
      ∃ t : Store RepairRegs 12,
        (Routine.repeatWhile (.less (pR 1) (sR 4)) (pR 17) splitWalkBody12).Runs s t (7 * k + 1) s.size ∧
        t.heap = s.heap ∧
        (∃ lastCell, addrs[g - 1]? = some lastCell ∧ t.reg (pR 0) = .ptr lastCell) ∧
        t.reg (pR 19) = s.reg (pR 19) ∧
        (∀ j : Fin 10, t.reg (sR j) = s.reg (sR j)) := by
  intro k
  induction k with
  | zero =>
    intro i cur s hl hig hglt r0 r1 r2 rs4
    have hiEq : i = g - 1 := by omega
    have hstop : (Comparison.less (pR 1) (sR 4)).target s = some false := by
      have heq : ((i + 1 : ℕ) : ℝ) = (g : ℝ) := by exact_mod_cast hig
      simp [Comparison.target, r1, rs4, heq]
    have hlen : addrs.length = xs.length := by
      have h1 := itemOwned_length_eq hl; simp only [List.length_drop] at h1; omega
    have hcurEq : addrs[g - 1]? = some cur := by
      have hltA : i < addrs.length := by omega
      have hdropX : xs.drop i = xs[i]'(by omega) :: xs.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
      have hdropA : addrs.drop i = addrs[i]'hltA :: addrs.drop (i + 1) := List.drop_eq_getElem_cons hltA
      rw [hdropX, hdropA] at hl
      have ha : addrs[i]'hltA = cur := by cases hl; rfl
      have hget : addrs[i]? = some (addrs[i]'hltA) := List.getElem?_eq_getElem hltA
      rw [ha, hiEq] at hget; exact hget
    exact ⟨s, (Routine.while_done (reg := pR 17) hstop).mono (by simp) le_rfl,
      rfl, ⟨cur, hcurEq, r0⟩, rfl, fun _ => rfl⟩
  | succ k ih =>
    intro i cur s hl hig hglt r0 r1 r2 rs4
    have hgo : (Comparison.less (pR 1) (sR 4)).target s = some true := by
      have hltR : (i : ℝ) + 1 < (g : ℝ) := by exact_mod_cast (show i + 1 < g by omega)
      simp [Comparison.target, r1, rs4, hltR]
    have hlen : addrs.length = xs.length := by
      have h1 := itemOwned_length_eq hl; simp only [List.length_drop] at h1; omega
    have hltX : i < xs.length := by omega
    have hltA : i < addrs.length := by omega
    have hdropX : xs.drop i = xs[i]'hltX :: xs.drop (i + 1) := List.drop_eq_getElem_cons hltX
    have hdropA : addrs.drop i = addrs[i]'hltA :: addrs.drop (i + 1) := List.drop_eq_getElem_cons hltA
    rw [hdropX, hdropA] at hl
    cases hl with
    | @cons _ _ _ next _ _ _ row lk _ _ _ lnk _ _ _ htail =>
      have hltX1 : i + 1 < xs.length := by omega
      have hltA1 : i + 1 < addrs.length := by omega
      have hdropX1 : xs.drop (i + 1) = xs[i + 1]'hltX1 :: xs.drop (i + 2) := List.drop_eq_getElem_cons hltX1
      have hdropA1 : addrs.drop (i + 1) = addrs[i + 1]'hltA1 :: addrs.drop (i + 2) := List.drop_eq_getElem_cons hltA1
      rw [hdropX1, hdropA1] at htail
      cases htail with
      | @cons _ _ _ next2 _ lo2 hi2 row2 lk2 d2 lo2e hi2e lnk2 hlo2 hhi2 hfr2 htail2 =>
        let s1 := (s.put (pR 0) (.ptr (addrs[i + 1]'hltA1))).put (pR 1) (.scalar (((i + 1 + 1 : ℕ) : ℝ)))
        have hev : (ops [.read (pR 0) 10 (pR 0),
            .assignment (.arithmetic .add (pR 1) (pR 2) (pR 1))] : Script RepairRegs 12).exec s = some s1 := by
          simp [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
            r0, lk, lnk, r1, r2, s1, pR_ne (by decide : (1 : Fin 20) ≠ 0), pR_ne (by decide : (2 : Fin 20) ≠ 0)]
        have hstep := ((ops [.read (pR 0) 10 (pR 0),
            .assignment (.arithmetic .add (pR 1) (pR 2) (pR 1))] : Script RepairRegs 12).sound (pR 17) hev).1
        have htail' : ItemOwned12 childAddr tickets s1.heap (xs.drop (i + 1)) (.ptr (addrs[i + 1]'hltA1)) (addrs.drop (i + 1)) := by
          rw [hdropX1, hdropA1]
          exact .cons row2 lk2 d2 lo2e hi2e lnk2 hlo2 hhi2 hfr2 htail2
        obtain ⟨t, hrest, htH, hlast, ht19, htS⟩ :=
          ih (i + 1) (addrs[i + 1]'hltA1) s1 htail' (by omega) hglt
            (by simp [s1, Store.put, pR_ne (by decide : (0 : Fin 20) ≠ 1)])
            (by simp [s1, Store.put])
            (by simp [s1, Store.put, pR_ne (by decide : (2 : Fin 20) ≠ 1), pR_ne (by decide : (2 : Fin 20) ≠ 0), r2])
            (by simp [s1, Store.put, sR_ne_pR, rs4])
        have hcomb := Routine.while_step hgo hstep hrest
        refine ⟨t, hcomb.mono (by simp [Script.cost, ops]; omega) (by have : s1.size = s.size := rfl; omega),
          htH, hlast, ?_, fun j => ?_⟩
        · rw [ht19]; simp [s1, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 1), pR_ne (by decide : (19 : Fin 20) ≠ 0)]
        · rw [htS j]; simp [s1, Store.put, sR_ne_pR]

theorem splitItems12_runs {α} {childAddr : α → ℕ} {tickets itemRows restFrame : Rows 12}
    {xs : List (RecordKeys.Item α)} {h1 : ℕ} {addrs : List ℕ} {g : ℕ}
    (s : Store RepairRegs 12)
    (hheap : s.heap = itemRows ∪ restFrame) (hdis : itemRows.Disjoint restFrame)
    (hkeys : itemRows.keys = addrs.toFinset)
    (hl : ItemOwned12 childAddr tickets (itemRows ∪ restFrame) xs (.ptr h1) addrs)
    (hg1 : 1 ≤ g) (hglt : g < xs.length)
    (rs4 : s.reg (sR 4) = .scalar (g : ℝ))
    (rs6 : s.reg (sR 6) = .ptr h1)
    (r19 : s.reg (pR 19) = .nil) :
    ∃ (t : Store RepairRegs 12) (h2 : ℕ) (leftRows rightRows : Rows 12),
      splitItems12.Runs s t (7 * g + 25) s.size ∧
      t.size = s.size ∧
      t.heap = leftRows ∪ rightRows ∪ restFrame ∧
      leftRows.Disjoint rightRows ∧ leftRows.Disjoint restFrame ∧ rightRows.Disjoint restFrame ∧
      leftRows.keys = (addrs.take g).toFinset ∧ rightRows.keys = (addrs.drop g).toFinset ∧
      (addrs.take g).Nodup ∧ (addrs.drop g).Nodup ∧
      Arena.SpineAt (F := 10) 10 leftRows (addrs.take g) ∧
      Arena.SpineAt (F := 10) 10 rightRows (addrs.drop g) ∧
      ItemOwned12 childAddr tickets t.heap (xs.take g) (.ptr h1) (addrs.take g) ∧
      ItemOwned12 childAddr tickets t.heap (xs.drop g) (.ptr h2) (addrs.drop g) ∧
      t.reg (pR 19) = .nil ∧
      t.reg (sR 1) = s.reg (sR 1) ∧
      t.reg (sR 6) = .ptr h1 ∧
      t.reg (sR 7) = .ptr h2 := by
  obtain ⟨lastCell, lastRow, h1', h2, leftRows, rightRows, hh1Eq, hlastIdx, hlastLk, hlast10,
      hinsEq, hdisLR, hdisLF, hdisRF, hlkL, hlkR, hspL, hspR, hownL, hownR⟩ :=
    itemOwned_split_at g hl hdis hkeys hg1 hglt
  obtain rfl := Word.ptr.inj hh1Eq
  -- Step 1: init pR 0 := h1, pR 1 := 1, pR 2 := 1
  let s1 := ((s.put (pR 0) (.ptr h1)).put (pR 1) (.scalar 1)).put (pR 2) (.scalar 1)
  have hev1 : (ops [.assignment (.copy (sR 6) (pR 0)),
      .assignment (.constant 1 (pR 1)),
      .assignment (.constant 1 (pR 2))] : Script RepairRegs 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, rs6, s1]
  have hrun1 := ((ops [.assignment (.copy (sR 6) (pR 0)),
      .assignment (.constant 1 (pR 1)),
      .assignment (.constant 1 (pR 2))] : Script RepairRegs 12).sound (pR 17) hev1).1
  -- Step 2: walk g - 1 steps
  have hlS1 : ItemOwned12 childAddr tickets s1.heap (xs.drop 0) (.ptr h1) (addrs.drop 0) := by
    change ItemOwned12 childAddr tickets s.heap xs (.ptr h1) addrs; rw [hheap]; exact hl
  obtain ⟨s2, hrun2, hs2H, ⟨lc', hlc'Idx, hs2R0⟩, hs2R19, hs2S⟩ :=
    splitWalk_runs (childAddr := childAddr) (tickets := tickets) (xs := xs) (addrs := addrs)
      g (g - 1) 0 h1 s1 hlS1 (by omega) hglt
      (by simp [s1, Store.put, pR_ne (by decide : (0 : Fin 20) ≠ 2), pR_ne (by decide : (0 : Fin 20) ≠ 1)])
      (by simp [s1, Store.put, pR_ne (by decide : (1 : Fin 20) ≠ 2)])
      (by simp [s1, Store.put])
      (by simp [s1, Store.put, sR_ne_pR, rs4])
  have hlcEq : lc' = lastCell := Option.some.inj (hlc'Idx.symm.trans hlastIdx)
  subst lc'
  -- Step 3: read head2 -> sR 7, write lastCell[10] := .nil
  have hlastLk2 : s2.heap.lookup lastCell = some lastRow := by
    rw [hs2H]; change s.heap.lookup lastCell = some lastRow
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hlastLk)]; exact hlastLk
  have hs2R19' : s2.reg (pR 19) = .nil := by
    rw [hs2R19]; simp [s1, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 2),
      pR_ne (by decide : (19 : Fin 20) ≠ 1), pR_ne (by decide : (19 : Fin 20) ≠ 0), r19]
  let t : Store RepairRegs 12 := ⟨(s2.put (sR 7) (.ptr h2)).reg, leftRows ∪ rightRows ∪ restFrame⟩
  have hinsFull : s2.heap.insert lastCell (Function.update lastRow 10 .nil) = leftRows ∪ rightRows ∪ restFrame := by
    rw [hs2H]; change s.heap.insert lastCell (Function.update lastRow 10 .nil) = _
    rw [hheap, ← hinsEq]; apply Finmap.ext_lookup; intro x
    by_cases hx : x = lastCell
    · subst x; rw [Finmap.lookup_insert, Finmap.lookup_union_left (rows_mem_insert_self ..), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hx]
      by_cases hI : x ∈ itemRows
      · rw [Finmap.lookup_union_left hI, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hI)),
          Finmap.lookup_insert_of_ne _ hx]
      · have hnI' : x ∉ itemRows.insert lastCell (Function.update lastRow 10 .nil) :=
          fun m => (Finmap.mem_insert.mp m).elim hx hI
        rw [Finmap.lookup_union_right hI, Finmap.lookup_union_right hnI']
  have hev3 : (ops [.read (pR 0) 10 (sR 7),
      .write (pR 0) 10 (pR 19)] : Script RepairRegs 12).exec s2 = some t := by
    let s2a := s2.put (sR 7) (.ptr h2)
    have ha : (Atom.read (pR 0) 10 (sR 7)).exec s2 = some s2a := by
      simp [Atom.exec, hs2R0, hlastLk2, hlast10, s2a]
    have hb : (Atom.write (pR 0) 10 (pR 19)).exec s2a = some t := by
      have hr0a : s2a.reg (pR 0) = .ptr lastCell := by simp [s2a, Store.put, pR_ne_sR, hs2R0]
      have hr19a : s2a.reg (pR 19) = .nil := by simp [s2a, Store.put, pR_ne_sR, hs2R19']
      have hlka : s2a.heap.lookup lastCell = some lastRow := hlastLk2
      simp only [Atom.exec, hr0a, hr19a, hlka]
      change some ⟨s2a.reg, s2.heap.insert lastCell (Function.update lastRow 10 .nil)⟩ = some t
      rw [hinsFull]
    simp [ops, Script.exec, ha, hb]
  have hrun3 := ((ops [.read (pR 0) 10 (sR 7),
      .write (pR 0) 10 (pR 19)] : Script RepairRegs 12).sound (pR 17) hev3).1
  have htSz : t.size = s.size := by
    change (leftRows ∪ rightRows ∪ restFrame).keys.card = s.heap.keys.card
    rw [← hinsFull, rows_keys_insert_eq',
      Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hlastLk2)), hs2H]; rfl
  have hndAll := itemOwned_nodup hl
  have hndTake : (addrs.take g).Nodup := hndAll.sublist (List.take_sublist g addrs)
  have hndDrop : (addrs.drop g).Nodup := hndAll.sublist (List.drop_sublist g addrs)
  have hrunAll := Routine.seq_runs (pR 17) hrun1 (Routine.seq_runs (pR 17) hrun2 hrun3)
  exact ⟨t, h2, leftRows, rightRows,
    hrunAll.mono (by simp [Script.cost, ops]; omega)
      (by
        have h1s : s1.size = s.size := rfl
        have h2s : s2.size = s.size := by change s2.heap.keys.card = _; rw [hs2H]; rfl
        rw [h1s, h2s]; simp),
    htSz, rfl, hdisLR, hdisLF, hdisRF, hlkL, hlkR, hndTake, hndDrop, hspL, hspR, hownL, hownR,
    by simp [t, Store.put, pR_ne_sR, hs2R19'],
    by simp [t, Store.put, sR_ne (by decide : (1 : Fin 10) ≠ 7), hs2S 1, s1, sR_ne_pR],
    by simp [t, Store.put, sR_ne (by decide : (6 : Fin 10) ≠ 7), hs2S 6, s1, sR_ne_pR, rs6],
    by simp [t, Store.put]⟩

/-! ### 4. Complete Two-Child Repair (`repairTwo12`) with Real Hardware `.release` -/

/-- Branch 1 (`st.arity < 2 * g`): pack one balanced page, sweep `itemRows`, sweep old `pg'`. -/
def repairTwoOne12 : Routine RepairRegs 12 :=
  .seq (pR 17) ((assign (.copy (sR 6) (pR 0)) : Script RepairRegs 12).code (pR 17))
  (.seq (pR 17) (buildPage12.bank 14)
  (.seq (pR 17)
    ((ops [.assignment (.copy (pR 0) (sR 2)),
      .assignment (.copy (pR 15) (sR 3))] : Script RepairRegs 12).code (pR 17))
  (.seq (pR 17) (sweepFromReg 6)
  (.seq (pR 17) (sweepFromReg 1)
    ((ops [.assignment (.copy (sR 2) (pR 0)),
      .assignment (.clear (pR 1)),
      .assignment (.copy (sR 3) (pR 2)),
      .assignment (.clear (pR 3))] : Script RepairRegs 12).code (pR 17))))))

/-- Branch 2 (`2 * g ≤ st.arity`): split items at `g`, pack two balanced pages,
sweep `leftItems`, `rightItems`, and old `pg'`. -/
def repairTwoSplit12 : Routine RepairRegs 12 :=
  .seq (pR 17) splitItems12
  (.seq (pR 17) ((assign (.copy (sR 6) (pR 0)) : Script RepairRegs 12).code (pR 17))
  (.seq (pR 17) (buildPage12.bank 14)
  (.seq (pR 17)
    ((ops [.assignment (.copy (pR 0) (sR 2)),
      .assignment (.copy (pR 15) (sR 3)),
      .assignment (.copy (sR 7) (pR 0))] : Script RepairRegs 12).code (pR 17))
  (.seq (pR 17) (buildPage12.bank 14)
  (.seq (pR 17)
    ((ops [.assignment (.copy (pR 0) (sR 8)),
      .assignment (.copy (pR 15) (sR 9))] : Script RepairRegs 12).code (pR 17))
  (.seq (pR 17) (sweepFromReg 6)
  (.seq (pR 17) (sweepFromReg 7)
  (.seq (pR 17) (sweepFromReg 1)
    ((ops [.assignment (.copy (sR 2) (pR 0)),
      .assignment (.copy (sR 8) (pR 1)),
      .assignment (.copy (sR 3) (pR 2)),
      .assignment (.copy (sR 9) (pR 3))] : Script RepairRegs 12).code (pR 17))))))))))

/-- Full two-child page repair matching `RecordKeys.Store.repair g st focus (.two a b)`. -/
def repairTwo12 : Routine RepairRegs 12 :=
  .seq (pR 17) spliceTwoAndClose12
  (.seq (pR 17) ((assign (.copy (sR 0) (pR 0)) : Script RepairRegs 12).code (pR 17))
  (.seq (pR 17) (collectPage12.bank 14)
  (.seq (pR 17)
    ((ops [.assignment (.copy (pR 0) (sR 6)),
      .assignment (.constant 2 (pR 1)),
      .assignment (.arithmetic .mul (pR 1) (sR 4) (pR 1))] : Script RepairRegs 12).code (pR 17))
    (.branch (.less (sR 5) (pR 1)) repairTwoOne12 repairTwoSplit12))))

/-- Result predicate for `repairTwo12`: exact 1-page or 2-page `PageAt12` output with zero leaked rows! -/
def Repaired12 {α : Type*} (childAddr : α → ℕ) (tickets frame : Rows 12)
    (t : Store RepairRegs 12) : Growth (RecordKeys.Store α) → Prop
  | .one st1 =>
      ∃ (pg1 : Rows 12) (r1 : ℕ) (a1 : List ℕ),
        t.heap = pg1 ∪ frame ∧ pg1.Disjoint frame ∧
        t.reg (pR 0) = .ptr r1 ∧ t.reg (pR 1) = .nil ∧
        PageAt12 childAddr tickets pg1 st1.dir r1 (t.reg (pR 2)) a1 ∧
        t.reg (pR 3) = .nil
  | .two st1 st2 =>
      ∃ (pg1 pg2 : Rows 12) (r1 r2 : ℕ) (a1 a2 : List ℕ),
        t.heap = pg1 ∪ pg2 ∪ frame ∧
        pg1.Disjoint pg2 ∧ pg1.Disjoint frame ∧ pg2.Disjoint frame ∧
        t.reg (pR 0) = .ptr r1 ∧ t.reg (pR 1) = .ptr r2 ∧
        PageAt12 childAddr tickets pg1 st1.dir r1 (t.reg (pR 2)) a1 ∧
        PageAt12 childAddr tickets pg2 st2.dir r2 (t.reg (pR 3)) a2

private theorem pageItems_length_pos {α} (p : RecordKeys.Page α) : 1 ≤ (pageItems p).length := by
  induction p with
  | tip _ => simp [pageItems]
  | fork _ _ _ _ l r il _ => simp only [pageItems, List.length_append]; omega

private theorem pageDirUnits_eq_items {α} (p : RecordKeys.Page α) :
    pageDirUnits p = 10 * (pageItems p).length - 6 := by
  induction p with
  | tip _ => simp [pageDirUnits, pageItems]
  | fork _ _ _ _ l r il ir =>
    have hl := pageItems_length_pos l
    have hr := pageItems_length_pos r
    simp only [pageDirUnits, pageItems, List.length_append]
    omega

private theorem repairTwoOne12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets itemRows pg' frame : Rows 12}
    {a : RecordKeys.Item α} {xs : List (RecordKeys.Item α)} {h1 : ℕ}
    {itemAddrs arenaList' : List ℕ}
    (s4 : Store RepairRegs 12)
    (hheap : s4.heap = itemRows ∪ (pg' ∪ frame))
    (hdisIP' : itemRows.Disjoint pg') (hdisIF : itemRows.Disjoint frame) (hdisP'F : pg'.Disjoint frame)
    (hitemKeys : itemRows.keys = itemAddrs.toFinset) (hitemNd : itemAddrs.Nodup)
    (hitemSp : Arena.SpineAt (F := 10) 10 itemRows itemAddrs)
    (hkeys' : pg'.keys = arenaList'.toFinset) (hnd' : arenaList'.Nodup)
    (hsp' : Arena.SpineAt (F := 10) 10 pg' arenaList')
    (htkS4 : ∀ i r, tickets.lookup i = some r → (itemRows ∪ (pg' ∪ frame)).lookup i = some r)
    (hitems : ItemOwned12 childAddr tickets (itemRows ∪ (pg' ∪ frame)) xs (.ptr h1) itemAddrs)
    (hs4R19 : s4.reg (pR 19) = .nil)
    (hs4S1 : s4.reg (sR 1) = Arena.front arenaList' .nil)
    (hs4S6 : s4.reg (sR 6) = .ptr h1) :
    ∃ (t : Store RepairRegs 12) (pgOut : Rows 12) (rOut : ℕ) (arOut : List ℕ),
      repairTwoOne12.Runs s4 t (600 * xs.length + 4 * itemAddrs.length + 4 * arenaList'.length + 50)
        (s4.size + 8 * xs.length) ∧
      t.heap = pgOut ∪ frame ∧ pgOut.Disjoint frame ∧
      t.reg (pR 0) = .ptr rOut ∧ t.reg (pR 1) = .nil ∧
      PageAt12 childAddr tickets pgOut (RecordKeys.Page.build a xs).ret rOut (t.reg (pR 2)) arOut ∧
      t.reg (pR 3) = .nil := by
  have hdisI_PF : itemRows.Disjoint (pg' ∪ frame) := rows_disjoint_union_right.mpr ⟨hdisIP', hdisIF⟩
  let s5 := s4.put (pR 0) (.ptr h1)
  have hev5 : (assign (.copy (sR 6) (pR 0)) : Script RepairRegs 12).exec s4 = some s5 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, hs4S6, s5]
  have hrun5 := ((assign (.copy (sR 6) (pR 0)) : Script RepairRegs 12).sound (pR 17) hev5).1
  obtain ⟨tb6, pgOut, rOut, arOut, hrun6b, hheap6, hdisOut, hpgOutAt, htb6_0, _⟩ :=
    buildPage12_runs (fallback := a) (s5.base (K := 14)) hheap htkS4 hitems
      (by simp [base_pR, s5, Store.put])
      (by simp [base_pR, s5, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 0), hs4R19])
  have hrun6 := bank14_runs hrun6b
  let s6 := tb6.extend (s5.extra (R := PageRegs) (K := 14))
  let s7 := (s6.put (sR 2) (.ptr rOut)).put (sR 3) (tb6.reg (pReg 15))
  have hev7 : (ops [.assignment (.copy (pR 0) (sR 2)),
      .assignment (.copy (pR 15) (sR 3))] : Script RepairRegs 12).exec s6 = some s7 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s6, extend_pR, htb6_0, pR_ne_sR, s7]
  have hrun7 := ((ops [.assignment (.copy (pR 0) (sR 2)),
      .assignment (.copy (pR 15) (sR 3))] : Script RepairRegs 12).sound (pR 17) hev7).1
  have hdisI_OutPF : itemRows.Disjoint (pgOut ∪ (pg' ∪ frame)) :=
    rows_disjoint_union_right.mpr ⟨fun k ha hb => hdisOut k hb (Finmap.mem_union.mpr (.inl ha)), hdisI_PF⟩
  have hdisOut_PF : pgOut.Disjoint (pg' ∪ frame) := fun k ha hb => hdisOut k ha (Finmap.mem_union.mpr (.inr hb))
  have hdisP'_OutF : pg'.Disjoint (pgOut ∪ frame) :=
    rows_disjoint_union_right.mpr ⟨fun k ha hb => hdisOut_PF k hb (Finmap.mem_union.mpr (.inl ha)), hdisP'F⟩
  have hdisOutF : pgOut.Disjoint frame := fun k ha hb => hdisOut_PF k ha (Finmap.mem_union.mpr (.inr hb))
  have hs7Heap : s7.heap = itemRows ∪ (pgOut ∪ (pg' ∪ frame)) := by
    change tb6.heap = _; rw [hheap6]; apply Finmap.ext_lookup; intro k
    by_cases hI : k ∈ itemRows
    · have hnO : k ∉ pgOut := fun m => hdisOut k m (Finmap.mem_union.mpr (.inl hI))
      rw [Finmap.lookup_union_right hnO, Finmap.lookup_union_left hI, Finmap.lookup_union_left hI]
    · rw [Finmap.lookup_union_right hI]
      by_cases hO : k ∈ pgOut
      · rw [Finmap.lookup_union_left hO, Finmap.lookup_union_left hO]
      · rw [Finmap.lookup_union_right hO, Finmap.lookup_union_right hO, Finmap.lookup_union_right hI]
  have hs7S6 : s7.reg (sR 6) = Arena.front itemAddrs .nil := by
    have hh : (.ptr h1 : Word) = Arena.front itemAddrs .nil := itemOwned_head_eq hitems
    rw [← hh]; simp [s7, Store.put, sR_ne (by decide : (6 : Fin 10) ≠ 3), sR_ne (by decide : (6 : Fin 10) ≠ 2),
      s6, extend_sR, s5, sR_ne_pR, hs4S6]
  obtain ⟨s8, hrun8, hs8Heap0, _, hs8S⟩ :=
    sweepFromReg_runs 6 s7 hs7Heap hdisI_OutPF hitemKeys hitemNd hitemSp hs7S6
  have hs8Heap : s8.heap = pg' ∪ (pgOut ∪ frame) := by
    rw [hs8Heap0]; apply Finmap.ext_lookup; intro k
    by_cases hP : k ∈ pg'
    · have hnO : k ∉ pgOut := fun m => hdisOut_PF k m (Finmap.mem_union.mpr (.inl hP))
      rw [Finmap.lookup_union_right hnO, Finmap.lookup_union_left hP, Finmap.lookup_union_left hP]
    · rw [Finmap.lookup_union_right hP]
      by_cases hO : k ∈ pgOut
      · rw [Finmap.lookup_union_left hO, Finmap.lookup_union_left hO]
      · rw [Finmap.lookup_union_right hO, Finmap.lookup_union_right hO, Finmap.lookup_union_right hP]
  have hs8S1 : s8.reg (sR 1) = Arena.front arenaList' .nil := by
    rw [hs8S 1]; simp [s7, Store.put, sR_ne (by decide : (1 : Fin 10) ≠ 3), sR_ne (by decide : (1 : Fin 10) ≠ 2),
      s6, extend_sR, s5, sR_ne_pR, hs4S1]
  obtain ⟨s9, hrun9, hs9Heap, _, hs9S⟩ :=
    sweepFromReg_runs 1 s8 hs8Heap hdisP'_OutF hkeys' hnd' hsp' hs8S1
  have hs9S2 : s9.reg (sR 2) = .ptr rOut := by
    rw [hs9S 2, hs8S 2]; simp [s7, Store.put, sR_ne (by decide : (2 : Fin 10) ≠ 3)]
  have hs9S3 : s9.reg (sR 3) = tb6.reg (pReg 15) := by
    rw [hs9S 3, hs8S 3]; simp [s7, Store.put]
  let t := (((s9.put (pR 0) (.ptr rOut)).put (pR 1) .nil).put (pR 2) (tb6.reg (pReg 15))).put (pR 3) .nil
  have hev10 : (ops [.assignment (.copy (sR 2) (pR 0)),
      .assignment (.clear (pR 1)),
      .assignment (.copy (sR 3) (pR 2)),
      .assignment (.clear (pR 3))] : Script RepairRegs 12).exec s9 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs9S2, hs9S3, sR_ne_pR, t]
  have hrun10 := ((ops [.assignment (.copy (sR 2) (pR 0)),
      .assignment (.clear (pR 1)),
      .assignment (.copy (sR 3) (pR 2)),
      .assignment (.clear (pR 3))] : Script RepairRegs 12).sound (pR 17) hev10).1
  have hrun := Routine.seq_runs (pR 17) hrun5
    (Routine.seq_runs (pR 17) hrun6
      (Routine.seq_runs (pR 17) hrun7
        (Routine.seq_runs (pR 17) hrun8
          (Routine.seq_runs (pR 17) hrun9 hrun10))))
  have hs6Sz : s6.size ≤ s4.size + 8 * xs.length := by
    have h := hrun6.output_size
    change s6.size ≤ (s5.base (K := 14)).size + 8 * xs.length at h
    exact h
  have hs8Sz : s8.size ≤ s6.size := hrun8.output_size
  have hs9Sz : s9.size ≤ s8.size := hrun9.output_size
  exact ⟨t, pgOut, rOut, arOut,
    hrun.mono (by simp [Script.cost, ops, assign]; omega)
      (by have h5b : (s5.base (K := 14)).size = s4.size := rfl; have h7s : s7.size = s6.size := rfl; omega),
    hs9Heap, hdisOutF,
    by simp [t, Store.put, pR_ne (by decide : (0 : Fin 20) ≠ 3), pR_ne (by decide : (0 : Fin 20) ≠ 2), pR_ne (by decide : (0 : Fin 20) ≠ 1)],
    by simp [t, Store.put, pR_ne (by decide : (1 : Fin 20) ≠ 3), pR_ne (by decide : (1 : Fin 20) ≠ 2)],
    by simpa [t, Store.put, pR_ne (by decide : (2 : Fin 20) ≠ 3)] using hpgOutAt,
    by simp [t, Store.put]⟩

private theorem repairTwoSplit12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets itemRows pg' frame : Rows 12}
    {a b : RecordKeys.Item α} {xs : List (RecordKeys.Item α)} {h1 g : ℕ}
    {itemAddrs arenaList' : List ℕ}
    (s4 : Store RepairRegs 12)
    (hheap : s4.heap = itemRows ∪ (pg' ∪ frame))
    (hdisIP' : itemRows.Disjoint pg') (hdisIF : itemRows.Disjoint frame) (hdisP'F : pg'.Disjoint frame)
    (hitemKeys : itemRows.keys = itemAddrs.toFinset)
    (hkeys' : pg'.keys = arenaList'.toFinset) (hnd' : arenaList'.Nodup)
    (hsp' : Arena.SpineAt (F := 10) 10 pg' arenaList')
    (htkP'F : ∀ i r, tickets.lookup i = some r → (pg' ∪ frame).lookup i = some r)
    (hitems : ItemOwned12 childAddr tickets (itemRows ∪ (pg' ∪ frame)) xs (.ptr h1) itemAddrs)
    (hg1 : 1 ≤ g) (hglt : g < xs.length)
    (hs4R19 : s4.reg (pR 19) = .nil)
    (hs4S1 : s4.reg (sR 1) = Arena.front arenaList' .nil)
    (hs4S4 : s4.reg (sR 4) = .scalar (g : ℝ))
    (hs4S6 : s4.reg (sR 6) = .ptr h1) :
    ∃ (t : Store RepairRegs 12) (pgL pgR : Rows 12) (rL rR : ℕ) (arL arR : List ℕ),
      repairTwoSplit12.Runs s4 t (600 * xs.length + 7 * g + 4 * itemAddrs.length + 4 * arenaList'.length + 120)
        (s4.size + 8 * xs.length) ∧
      t.heap = pgL ∪ pgR ∪ frame ∧ pgL.Disjoint pgR ∧ pgL.Disjoint frame ∧ pgR.Disjoint frame ∧
      t.reg (pR 0) = .ptr rL ∧ t.reg (pR 1) = .ptr rR ∧
      PageAt12 childAddr tickets pgL (RecordKeys.Page.build a (xs.take g)).ret rL (t.reg (pR 2)) arL ∧
      PageAt12 childAddr tickets pgR (RecordKeys.Page.build b (xs.drop g)).ret rR (t.reg (pR 3)) arR := by
  have hdisI_PF : itemRows.Disjoint (pg' ∪ frame) := rows_disjoint_union_right.mpr ⟨hdisIP', hdisIF⟩
  obtain ⟨s5, h2, leftRows, rightRows, hrun5, hs5Sz, hs5Heap, hdisLR, hdisL_PF, hdisR_PF,
      hlkL, hlkR, hndL, hndR, hspL, hspR, hownL, hownR, hs5R19, hs5S1, hs5S6, hs5S7⟩ :=
    splitItems12_runs s4 hheap hdisI_PF hitemKeys hitems hg1 hglt hs4S4 hs4S6 hs4R19
  let s6 := s5.put (pR 0) (.ptr h1)
  have hev6 : (assign (.copy (sR 6) (pR 0)) : Script RepairRegs 12).exec s5 = some s6 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, hs5S6, s6]
  have hrun6 := ((assign (.copy (sR 6) (pR 0)) : Script RepairRegs 12).sound (pR 17) hev6).1
  have htkS5 : ∀ i r, tickets.lookup i = some r → (leftRows ∪ rightRows ∪ (pg' ∪ frame)).lookup i = some r := fun i r hi => by
    have hf := htkP'F i r hi
    rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim
      (fun ml => hdisL_PF i ml (Finmap.mem_of_lookup_eq_some hf))
      (fun mr => hdisR_PF i mr (Finmap.mem_of_lookup_eq_some hf)))]; exact hf
  obtain ⟨tb7, pgL, rL, arL, hrun7b, hheap7, hdisLOut, hpgLAt, htb7_0, htb7_19⟩ :=
    buildPage12_runs (fallback := a) (s6.base (K := 14)) hs5Heap htkS5 (hs5Heap ▸ hownL)
      (by simp [base_pR, s6, Store.put])
      (by simp [base_pR, s6, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 0), hs5R19])
  have hrun7 := bank14_runs hrun7b
  let s7 := tb7.extend (s6.extra (R := PageRegs) (K := 14))
  have hs7S7 : s7.reg (sR 7) = .ptr h2 := by
    rw [extend_sR]; simp [s6, Store.put, sR_ne_pR, hs5S7]
  let s8 := ((s7.put (sR 2) (.ptr rL)).put (sR 3) (tb7.reg (pReg 15))).put (pR 0) (.ptr h2)
  have hev8 : (ops [.assignment (.copy (pR 0) (sR 2)),
      .assignment (.copy (pR 15) (sR 3)),
      .assignment (.copy (sR 7) (pR 0))] : Script RepairRegs 12).exec s7 = some s8 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s7, extend_pR, htb7_0, pR_ne_sR,
      sR_ne (by decide : (7 : Fin 10) ≠ 3), sR_ne (by decide : (7 : Fin 10) ≠ 2), hs7S7, s8]
  have hrun8 := ((ops [.assignment (.copy (pR 0) (sR 2)),
      .assignment (.copy (pR 15) (sR 3)),
      .assignment (.copy (sR 7) (pR 0))] : Script RepairRegs 12).sound (pR 17) hev8).1
  have hsub7 : ∀ i r, (leftRows ∪ rightRows ∪ (pg' ∪ frame)).lookup i = some r →
      (pgL ∪ (leftRows ∪ rightRows ∪ (pg' ∪ frame))).lookup i = some r := fun i r hi => by
    rw [Finmap.lookup_union_right (fun m => hdisLOut i m (Finmap.mem_of_lookup_eq_some hi))]; exact hi
  have htkS8 : ∀ i r, tickets.lookup i = some r → (pgL ∪ (leftRows ∪ rightRows ∪ (pg' ∪ frame))).lookup i = some r :=
    fun i r hi => hsub7 i r (htkS5 i r hi)
  obtain ⟨tb9, pgR, rR, arR, hrun9b, hheap9, hdisROut, hpgRAt, htb9_0, _⟩ :=
    buildPage12_runs (fallback := b) (s8.base (K := 14)) hheap7 htkS8
      ((hs5Heap ▸ hownR).mono hsub7)
      (by simp [base_pR, s8, Store.put])
      (by simp [base_pR, s8, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 0), pR_ne_sR, s7, extend_pR, htb7_19])
  have hrun9 := bank14_runs hrun9b
  let s9 := tb9.extend (s8.extra (R := PageRegs) (K := 14))
  let s10 := (s9.put (sR 8) (.ptr rR)).put (sR 9) (tb9.reg (pReg 15))
  have hev10 : (ops [.assignment (.copy (pR 0) (sR 8)),
      .assignment (.copy (pR 15) (sR 9))] : Script RepairRegs 12).exec s9 = some s10 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s9, extend_pR, htb9_0, pR_ne_sR, s10]
  have hrun10 := ((ops [.assignment (.copy (pR 0) (sR 8)),
      .assignment (.copy (pR 15) (sR 9))] : Script RepairRegs 12).sound (pR 17) hev10).1
  have hdisRL : pgR.Disjoint pgL := fun k a b => hdisROut k a (Finmap.mem_union.mpr (.inl b))
  have hdisR_L : pgR.Disjoint leftRows := fun k a b => hdisROut k a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl b))))))
  have hdisR_R : pgR.Disjoint rightRows := fun k a b => hdisROut k a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))))
  have hdisR_P' : pgR.Disjoint pg' := fun k a b => hdisROut k a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl b))))))
  have hdisR_F : pgR.Disjoint frame := fun k a b => hdisROut k a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr b))))))
  have hdisL_L : pgL.Disjoint leftRows := fun k a b => hdisLOut k a (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl b))))
  have hdisL_R : pgL.Disjoint rightRows := fun k a b => hdisLOut k a (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr b))))
  have hdisL_P' : pgL.Disjoint pg' := fun k a b => hdisLOut k a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl b))))
  have hdisL_F : pgL.Disjoint frame := fun k a b => hdisLOut k a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr b))))
  have hs10Heap : s10.heap = leftRows ∪ (rightRows ∪ (pg' ∪ (pgL ∪ pgR ∪ frame))) := by
    change tb9.heap = _; rw [hheap9]; apply Finmap.ext_lookup; intro k
    by_cases hL : k ∈ leftRows
    · have hnR : k ∉ pgR := fun m => hdisR_L k m hL
      have hnL : k ∉ pgL := fun m => hdisL_L k m hL
      rw [Finmap.lookup_union_right hnR, Finmap.lookup_union_right hnL,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hL)), Finmap.lookup_union_left hL,
        Finmap.lookup_union_left hL]
    · rw [Finmap.lookup_union_right hL]
      by_cases hRi : k ∈ rightRows
      · have hnR : k ∉ pgR := fun m => hdisR_R k m hRi
        have hnL : k ∉ pgL := fun m => hdisL_R k m hRi
        rw [Finmap.lookup_union_right hnR, Finmap.lookup_union_right hnL,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hRi)), Finmap.lookup_union_right hL,
          Finmap.lookup_union_left hRi]
      · rw [Finmap.lookup_union_right hRi]
        by_cases hP : k ∈ pg'
        · have hnR : k ∉ pgR := fun m => hdisR_P' k m hP
          have hnL : k ∉ pgL := fun m => hdisL_P' k m hP
          have hnLR : k ∉ leftRows ∪ rightRows := fun m => (Finmap.mem_union.mp m).elim hL hRi
          rw [Finmap.lookup_union_right hnR, Finmap.lookup_union_right hnL,
            Finmap.lookup_union_right hnLR, Finmap.lookup_union_left hP, Finmap.lookup_union_left hP]
        · rw [Finmap.lookup_union_right hP]
          by_cases hPL : k ∈ pgL
          · have hnR : k ∉ pgR := fun m => hdisRL k m hPL
            rw [Finmap.lookup_union_right hnR, Finmap.lookup_union_left hPL,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hPL)), Finmap.lookup_union_left hPL]
          · by_cases hPR : k ∈ pgR
            · rw [Finmap.lookup_union_left hPR,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hPR)), Finmap.lookup_union_right hPL]
            · have hnLR : k ∉ leftRows ∪ rightRows := fun m => (Finmap.mem_union.mp m).elim hL hRi
              have hnLRP : k ∉ pgL ∪ pgR := fun m => (Finmap.mem_union.mp m).elim hPL hPR
              rw [Finmap.lookup_union_right hPR, Finmap.lookup_union_right hPL,
                Finmap.lookup_union_right hnLR, Finmap.lookup_union_right hP,
                Finmap.lookup_union_right hnLRP]
  have hdisL_rest : leftRows.Disjoint (rightRows ∪ (pg' ∪ (pgL ∪ pgR ∪ frame))) :=
    rows_disjoint_union_right.mpr ⟨hdisLR, rows_disjoint_union_right.mpr
      ⟨fun k a b => hdisL_PF k a (Finmap.mem_union.mpr (.inl b)),
        rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisL_L.symm, hdisR_L.symm⟩,
          fun k a b => hdisL_PF k a (Finmap.mem_union.mpr (.inr b))⟩⟩⟩
  have hs10S6 : s10.reg (sR 6) = Arena.front (itemAddrs.take g) .nil := by
    have hh : (.ptr h1 : Word) = Arena.front (itemAddrs.take g) .nil := itemOwned_head_eq hownL
    rw [← hh]; simp [s10, Store.put, sR_ne (by decide : (6 : Fin 10) ≠ 9), sR_ne (by decide : (6 : Fin 10) ≠ 8),
      s9, extend_sR, s8, sR_ne_pR, sR_ne (by decide : (6 : Fin 10) ≠ 3), sR_ne (by decide : (6 : Fin 10) ≠ 2),
      s7, s6, hs5S6]
  obtain ⟨s11, hrun11, hs11Heap, _, hs11S⟩ :=
    sweepFromReg_runs 6 s10 hs10Heap hdisL_rest hlkL hndL hspL hs10S6
  have hdisR_rest : rightRows.Disjoint (pg' ∪ (pgL ∪ pgR ∪ frame)) :=
    rows_disjoint_union_right.mpr ⟨fun k a b => hdisR_PF k a (Finmap.mem_union.mpr (.inl b)),
      rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisL_R.symm, hdisR_R.symm⟩,
        fun k a b => hdisR_PF k a (Finmap.mem_union.mpr (.inr b))⟩⟩
  have hs11S7 : s11.reg (sR 7) = Arena.front (itemAddrs.drop g) .nil := by
    have hh : (.ptr h2 : Word) = Arena.front (itemAddrs.drop g) .nil := itemOwned_head_eq hownR
    rw [← hh, hs11S 7]; simp [s10, Store.put, sR_ne (by decide : (7 : Fin 10) ≠ 9), sR_ne (by decide : (7 : Fin 10) ≠ 8),
      s9, extend_sR, s8, sR_ne_pR, sR_ne (by decide : (7 : Fin 10) ≠ 3), sR_ne (by decide : (7 : Fin 10) ≠ 2),
      s7, s6, hs5S7]
  obtain ⟨s12, hrun12, hs12Heap, _, hs12S⟩ :=
    sweepFromReg_runs 7 s11 hs11Heap hdisR_rest hlkR hndR hspR hs11S7
  have hdisP'_rest : pg'.Disjoint (pgL ∪ pgR ∪ frame) :=
    rows_disjoint_union_right.mpr ⟨rows_disjoint_union_right.mpr ⟨hdisL_P'.symm, hdisR_P'.symm⟩, hdisP'F⟩
  have hs12S1 : s12.reg (sR 1) = Arena.front arenaList' .nil := by
    rw [hs12S 1, hs11S 1]; simp [s10, Store.put, sR_ne (by decide : (1 : Fin 10) ≠ 9), sR_ne (by decide : (1 : Fin 10) ≠ 8),
      s9, extend_sR, s8, sR_ne_pR, sR_ne (by decide : (1 : Fin 10) ≠ 3), sR_ne (by decide : (1 : Fin 10) ≠ 2),
      s7, s6, hs5S1, hs4S1]
  obtain ⟨s13, hrun13, hs13Heap, _, hs13S⟩ :=
    sweepFromReg_runs 1 s12 hs12Heap hdisP'_rest hkeys' hnd' hsp' hs12S1
  have hs13S2 : s13.reg (sR 2) = .ptr rL := by
    rw [hs13S 2, hs12S 2, hs11S 2]; simp [s10, Store.put, sR_ne (by decide : (2 : Fin 10) ≠ 9),
      sR_ne (by decide : (2 : Fin 10) ≠ 8), s9, extend_sR, s8, sR_ne_pR, sR_ne (by decide : (2 : Fin 10) ≠ 3)]
  have hs13S3 : s13.reg (sR 3) = tb7.reg (pReg 15) := by
    rw [hs13S 3, hs12S 3, hs11S 3]; simp [s10, Store.put, sR_ne (by decide : (3 : Fin 10) ≠ 9),
      sR_ne (by decide : (3 : Fin 10) ≠ 8), s9, extend_sR, s8, sR_ne_pR]
  have hs13S8 : s13.reg (sR 8) = .ptr rR := by
    rw [hs13S 8, hs12S 8, hs11S 8]; simp [s10, Store.put, sR_ne (by decide : (8 : Fin 10) ≠ 9)]
  have hs13S9 : s13.reg (sR 9) = tb9.reg (pReg 15) := by
    rw [hs13S 9, hs12S 9, hs11S 9]; simp [s10, Store.put]
  let t := (((s13.put (pR 0) (.ptr rL)).put (pR 1) (.ptr rR)).put (pR 2) (tb7.reg (pReg 15))).put (pR 3) (tb9.reg (pReg 15))
  have hev14 : (ops [.assignment (.copy (sR 2) (pR 0)),
      .assignment (.copy (sR 8) (pR 1)),
      .assignment (.copy (sR 3) (pR 2)),
      .assignment (.copy (sR 9) (pR 3))] : Script RepairRegs 12).exec s13 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs13S2, hs13S3, hs13S8, hs13S9, sR_ne_pR, t]
  have hrun14 := ((ops [.assignment (.copy (sR 2) (pR 0)),
      .assignment (.copy (sR 8) (pR 1)),
      .assignment (.copy (sR 3) (pR 2)),
      .assignment (.copy (sR 9) (pR 3))] : Script RepairRegs 12).sound (pR 17) hev14).1
  have hrun := Routine.seq_runs (pR 17) hrun5
    (Routine.seq_runs (pR 17) hrun6
      (Routine.seq_runs (pR 17) hrun7
        (Routine.seq_runs (pR 17) hrun8
          (Routine.seq_runs (pR 17) hrun9
            (Routine.seq_runs (pR 17) hrun10
              (Routine.seq_runs (pR 17) hrun11
                (Routine.seq_runs (pR 17) hrun12
                  (Routine.seq_runs (pR 17) hrun13 hrun14))))))))
  have hlenA : itemAddrs.length = xs.length := itemOwned_length_eq hitems
  have hlenT : (xs.take g).length = g := by simp; omega
  have hlenD : (xs.drop g).length = xs.length - g := by simp
  have hlenTI : (itemAddrs.take g).length = g := by simp [hlenA]; omega
  have hlenDI : (itemAddrs.drop g).length = xs.length - g := by simp [hlenA]
  have hs7Sz : s7.size ≤ s4.size + 8 * g := by
    have h := hrun7.output_size
    change s7.size ≤ (s6.base (K := 14)).size + 8 * (xs.take g).length at h
    rw [base_size, hlenT] at h
    have h6s : s6.size = s5.size := rfl; omega
  have hs9Sz : s9.size ≤ s7.size + 8 * (xs.length - g) := by
    have h := hrun9.output_size
    change s9.size ≤ (s8.base (K := 14)).size + 8 * (xs.drop g).length at h
    rw [base_size, hlenD] at h; exact h
  have hs11Sz : s11.size ≤ s9.size := hrun11.output_size
  have hs12Sz : s12.size ≤ s11.size := hrun12.output_size
  have hs13Sz : s13.size ≤ s12.size := hrun13.output_size
  exact ⟨t, pgL, pgR, rL, rR, arL, arR,
    hrun.mono (by simp [Script.cost, ops, assign, hlenT, hlenD, hlenTI, hlenDI, hlenA]; omega)
      (by
        have h6b : (s6.base (K := 14)).size = s5.size := rfl
        have h6s : s6.size = s5.size := rfl
        have h8b : (s8.base (K := 14)).size = s7.size := rfl
        have h8s : s8.size = s7.size := rfl
        have h10s : s10.size = s9.size := rfl
        rw [hlenT, hlenD] at *; omega),
    hs13Heap, hdisRL.symm, hdisL_F, hdisR_F,
    by simp [t, Store.put, pR_ne (by decide : (0 : Fin 20) ≠ 3), pR_ne (by decide : (0 : Fin 20) ≠ 2), pR_ne (by decide : (0 : Fin 20) ≠ 1)],
    by simp [t, Store.put, pR_ne (by decide : (1 : Fin 20) ≠ 3), pR_ne (by decide : (1 : Fin 20) ≠ 2)],
    by simpa [t, Store.put, pR_ne (by decide : (2 : Fin 20) ≠ 3)] using hpgLAt,
    by simpa [t, Store.put] using hpgRAt⟩

theorem repairTwo12_runs {α : Type*} {childAddr : α → ℕ}
    {tickets pg stkRows frame : Rows 12}
    {g : ℕ} {st : RecordKeys.Store α} {focus : RecordKeys.Page.Focus α}
    {a b : RecordKeys.Item α} {aCell aLo aHi bCell bLo bHi : ℕ} {aRow bRow : Fin 12 → Word}
    {tipNd rootNd : ℕ} {tipSet : Finset ℕ}
    {stkW arenaW : Word} {stkAddrs arenaList : List ℕ}
    (s : Store RepairRegs 12)
    (hheap : s.heap = stkRows ∪ (pg ∪ frame))
    (hdisSP : stkRows.Disjoint pg) (hdisSF : stkRows.Disjoint frame) (hdisPF : pg.Disjoint frame)
    (hstkKeys : stkRows.keys = stkAddrs.toFinset)
    (htk : ∀ i r, tickets.lookup i = some r → frame.lookup i = some r)
    (hpgAt : PageAt12 childAddr tickets pg st.dir rootNd arenaW arenaList)
    (htip : PageTree childAddr tickets pg (.tip focus.entry) tipNd tipSet)
    (hstk : SeekStack childAddr tickets pg stkRows tipNd tipSet (.tip focus.entry) stkW stkAddrs focus.path rootNd arenaList.toFinset)
    (hcloseOrig : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir)
    (harity : st.arity = (pageItems st.dir).length)
    (hg1 : 1 ≤ g)
    (haLk : frame.lookup aCell = some aRow)
    (ha0 : aRow 0 = .ptr (childAddr a.data)) (ha1 : aRow 1 = .ptr aLo) (ha2 : aRow 2 = .ptr aHi)
    (haLo : KeyOwned12 tickets frame aLo a.lo) (haHi : KeyOwned12 tickets frame aHi a.hi)
    (hbLk : frame.lookup bCell = some bRow)
    (hb0 : bRow 0 = .ptr (childAddr b.data)) (hb1 : bRow 1 = .ptr bLo) (hb2 : bRow 2 = .ptr bHi)
    (hbLo : KeyOwned12 tickets frame bLo b.lo) (hbHi : KeyOwned12 tickets frame bHi b.hi)
    (r0 : s.reg (pR 0) = .ptr tipNd) (r2 : s.reg (pR 2) = stkW)
    (r15 : s.reg (pR 15) = arenaW) (r19 : s.reg (pR 19) = .nil)
    (rs0 : s.reg (sR 0) = .ptr rootNd)
    (rs2 : s.reg (sR 2) = .ptr aCell) (rs3 : s.reg (sR 3) = .ptr bCell)
    (rs4 : s.reg (sR 4) = .scalar (g : ℝ)) (rs5 : s.reg (sR 5) = .scalar (st.arity : ℝ)) :
    let n := st.arity + 1
    ∃ t : Store RepairRegs 12,
      repairTwo12.Runs s t (202 * focus.path.length + 1350 * n + 900) (s.size + 18 * n + 20) ∧
      Repaired12 childAddr tickets frame t (st.repair g focus (.two a b)).ret := by
  intro n
  let q := (RecordKeys.Page.close focus.path (RecordKeys.Page.link (.tip a) (.tip b))).ret
  have hxsLen : (pageItems q).length = n := by
    obtain ⟨pre, post, h1, h2⟩ := pageItems_close focus.path (.tip focus.entry) (RecordKeys.Page.link (.tip a) (.tip b))
    rw [hcloseOrig] at h1
    have hl1 := congrArg List.length h1
    have hl2 := congrArg List.length h2
    simp only [pageItems, RecordKeys.Page.link, List.length_append, List.length_cons, List.length_nil] at hl1 hl2
    dsimp only [q, RecordKeys.Page.link]
    omega
  have hqUnits : pageDirUnits q ≤ 10 * n := by have := pageDirUnits_eq_items q; omega
  have hcollEq : (RecordKeys.Page.collect q []).ret = pageItems q := by
    simpa using collect_eq_pageItems q []
  obtain ⟨s1, pg', root', topSet', arenaList', hrun1, hs1Sz, hs1Heap, hdisP'F,
      hkeys', hnd', hsp', htQ, hs1R19, hs1S0, hs1S1, hs1S4, hs1S5⟩ :=
    spliceTwoAndClose12_runs s hheap hdisSP hdisSF hdisPF hstkKeys htk
      hpgAt.keys hpgAt.nodup hpgAt.spine hpgAt.head htip hstk
      haLk ha0 ha1 ha2 haLo haHi hbLk hb0 hb1 hb2 hbLo hbHi
      r0 r2 r15 r19 rs0 rs2 rs3
  let s2 := s1.put (pR 0) (.ptr root')
  have hev2 : (assign (.copy (sR 0) (pR 0)) : Script RepairRegs 12).exec s1 = some s2 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, hs1S0, s2]
  have hrun2 := ((assign (.copy (sR 0) (pR 0)) : Script RepairRegs 12).sound (pR 17) hev2).1
  have htkP'F : ∀ i r, tickets.lookup i = some r → (pg' ∪ frame).lookup i = some r := fun i r hi => by
    have hf := htk i r hi
    rw [Finmap.lookup_union_right (fun m => hdisP'F i m (Finmap.mem_of_lookup_eq_some hf))]; exact hf
  obtain ⟨tb3, itemRows, itemAddrs, hrun3b, hcwLe, hheap3, hdisIP', hdisIF, hitemKeys, hitems3, hitemSp, htb3_19⟩ :=
    collectPage12_runs q root' topSet' (s2.base (K := 14)) hs1Heap hdisP'F htkP'F htQ
      (by simp [base_pR, s2, Store.put])
      (by simp [base_pR, s2, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 0), hs1R19])
  have hrun3 := bank14_runs hrun3b
  let s3 := tb3.extend (s2.extra (R := PageRegs) (K := 14))
  have hitems3Owned : ItemOwned12 childAddr tickets (itemRows ∪ (pg' ∪ frame)) (pageItems q) (s3.reg (pR 0)) itemAddrs := by
    rw [extend_pR, ← hheap3]; exact hitems3.toOwned
  have hitemLen : itemAddrs.length = n := by rw [hitems3.length, hxsLen]
  have hitemNd : itemAddrs.Nodup := hitems3.nodup
  have hhead1 : ∃ h1, s3.reg (pR 0) = .ptr h1 := by
    cases h : itemAddrs with
    | nil => rw [h] at hitemLen; simp at hitemLen
    | cons h1 _ =>
      have := hitems3.head; rw [h, Arena.front] at this
      exact ⟨h1, (extend_pR tb3 _ 0).trans this⟩
  obtain ⟨h1, hs3R0⟩ := hhead1
  rw [hs3R0] at hitems3Owned
  have hs3S1 : s3.reg (sR 1) = Arena.front arenaList' .nil := by
    rw [extend_sR]; simp [s2, Store.put, sR_ne_pR, hs1S1]
  have hs3S4 : s3.reg (sR 4) = .scalar (g : ℝ) := by
    rw [extend_sR]; simp [s2, Store.put, sR_ne_pR, hs1S4, rs4]
  have hs3S5 : s3.reg (sR 5) = .scalar (st.arity : ℝ) := by
    rw [extend_sR]; simp [s2, Store.put, sR_ne_pR, hs1S5, rs5]
  let s4 := ((s3.put (sR 6) (.ptr h1)).put (pR 1) (.scalar 2)).put (pR 1) (.scalar (2 * (g : ℝ)))
  have hev4 : (ops [.assignment (.copy (pR 0) (sR 6)),
      .assignment (.constant 2 (pR 1)),
      .assignment (.arithmetic .mul (pR 1) (sR 4) (pR 1))] : Script RepairRegs 12).exec s3 = some s4 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
      hs3R0, hs3S4, s4, sR_ne (by decide : (4 : Fin 10) ≠ 6), sR_ne_pR]
  have hrun4 := ((ops [.assignment (.copy (pR 0) (sR 6)),
      .assignment (.constant 2 (pR 1)),
      .assignment (.arithmetic .mul (pR 1) (sR 4) (pR 1))] : Script RepairRegs 12).sound (pR 17) hev4).1
  have hdisI_PF : itemRows.Disjoint (pg' ∪ frame) := rows_disjoint_union_right.mpr ⟨hdisIP', hdisIF⟩
  have hs3Sz : s3.size = s1.size + n := by
    change tb3.heap.keys.card = s1.heap.keys.card + n
    rw [hheap3, hs1Heap, rows_union_card hdisI_PF, hitemKeys, List.toFinset_card_of_nodup hitemNd, hitemLen]; omega
  have harLen' : arenaList'.length ≤ 10 * n + 20 := by
    have h1 := hpgAt.card_le
    have h2 : pageDirUnits st.dir = 10 * st.arity - 6 := by rw [pageDirUnits_eq_items, harity]
    have h3 : arenaList'.length = arenaList.length + 11 := by
      have ha : s.size = stkRows.keys.card + pg.keys.card + frame.keys.card := by
        change s.heap.keys.card = _
        rw [hheap, rows_union_card (rows_disjoint_union_right.mpr ⟨hdisSP, hdisSF⟩), rows_union_card hdisPF]; omega
      have hb : s1.size = pg'.keys.card + frame.keys.card := by
        change s1.heap.keys.card = _; rw [hs1Heap, rows_union_card hdisP'F]
      have hc : stkRows.keys.card = stkAddrs.length := by
        rw [hstkKeys, List.toFinset_card_of_nodup hstk.meta_.1]
      rw [hkeys', List.toFinset_card_of_nodup hnd'] at hb
      rw [hpgAt.keys, List.toFinset_card_of_nodup hpgAt.nodup] at ha
      omega
    rw [hpgAt.keys, List.toFinset_card_of_nodup hpgAt.nodup] at h1
    omega
  have hs4R19 : s4.reg (pR 19) = .nil := by
    simp [s4, s3, Store.put, pR_ne (by decide : (19 : Fin 20) ≠ 1), pR_ne_sR, extend_pR, htb3_19]
  have hs4R1 : s4.reg (pR 1) = .scalar (2 * (g : ℝ)) := by simp [s4, Store.put]
  have hs4S1 : s4.reg (sR 1) = Arena.front arenaList' .nil := by
    simp [s4, Store.put, sR_ne_pR, sR_ne (by decide : (1 : Fin 10) ≠ 6), hs3S1]
  have hs4S4 : s4.reg (sR 4) = .scalar (g : ℝ) := by
    simp [s4, Store.put, sR_ne_pR, sR_ne (by decide : (4 : Fin 10) ≠ 6), hs3S4]
  have hs4S5 : s4.reg (sR 5) = .scalar (st.arity : ℝ) := by
    simp [s4, Store.put, sR_ne_pR, sR_ne (by decide : (5 : Fin 10) ≠ 6), hs3S5]
  have hs4S6 : s4.reg (sR 6) = .ptr h1 := by simp [s4, Store.put, sR_ne_pR]
  have htkS4 : ∀ i r, tickets.lookup i = some r → (itemRows ∪ (pg' ∪ frame)).lookup i = some r := fun i r hi => by
    have hf := htkP'F i r hi
    rw [Finmap.lookup_union_right (fun m => hdisI_PF i m (Finmap.mem_of_lookup_eq_some hf))]; exact hf
  have h2b : (s2.base (K := 14)).size = s1.size := rfl
  have h4s : s4.size = s3.size := rfl
  by_cases hcond : st.arity < 2 * g
  · have hltR : (st.arity : ℝ) < 2 * (g : ℝ) := by exact_mod_cast hcond
    have hbrTest : (Comparison.less (sR 5) (pR 1)).target s4 = some true := by
      simp [Comparison.target, hs4S5, hs4R1, hltR]
    obtain ⟨t, pgOut, rOut, arOut, hrunBr0, htHeap, hdisOutF, ht0, ht1, htAt, ht3⟩ :=
      repairTwoOne12_runs (a := a) s4 hheap3 hdisIP' hdisIF hdisP'F hitemKeys hitemNd hitemSp
        hkeys' hnd' hsp' htkS4 hitems3Owned hs4R19 hs4S1 hs4S6
    have hrunAll := Routine.seq_runs (pR 17) hrun1
      (Routine.seq_runs (pR 17) hrun2
        (Routine.seq_runs (pR 17) hrun3
          (Routine.seq_runs (pR 17) hrun4 (Routine.branch_runs (Q := repairTwoSplit12) hbrTest hrunBr0))))
    refine ⟨t, hrunAll.mono (by simp [Script.cost, ops, assign, hxsLen, hitemLen]; omega)
      (by rw [hxsLen] at *; omega), ?_⟩
    simp only [RecordKeys.Store.repair, hcond, ↓reduceIte, RecordKeys.Store.pack, hcollEq, q]
    exact ⟨pgOut, rOut, arOut, htHeap, hdisOutF, ht0, ht1, htAt, ht3⟩
  · have hgeR : 2 * (g : ℝ) ≤ (st.arity : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hcond)
    have hbrTest : (Comparison.less (sR 5) (pR 1)).target s4 = some false := by
      simp [Comparison.target, hs4S5, hs4R1, not_lt.mpr hgeR]
    have hglt : g < (pageItems q).length := by omega
    obtain ⟨t, pgL, pgR, rL, rR, arL, arR, hrunBr0, htHeap, hdisLR, hdisLF, hdisRF, ht0, ht1, htL, htR⟩ :=
      repairTwoSplit12_runs (a := a) (b := b) s4 hheap3 hdisIP' hdisIF hdisP'F hitemKeys
        hkeys' hnd' hsp' htkP'F hitems3Owned hg1 hglt hs4R19 hs4S1 hs4S4 hs4S6
    have hrunAll := Routine.seq_runs (pR 17) hrun1
      (Routine.seq_runs (pR 17) hrun2
        (Routine.seq_runs (pR 17) hrun3
          (Routine.seq_runs (pR 17) hrun4 (Routine.branch_runs (P := repairTwoOne12) hbrTest hrunBr0))))
    refine ⟨t, hrunAll.mono (by simp [Script.cost, ops, assign, hxsLen, hitemLen]; omega)
      (by rw [hxsLen] at *; omega), ?_⟩
    simp only [RecordKeys.Store.repair, hcond, ↓reduceIte, RecordKeys.Store.pack, hcollEq, q]
    exact ⟨pgL, pgR, rL, rR, arL, arR, htHeap, hdisLR, hdisLF, hdisRF, ht0, ht1, htL, htR⟩

end DCH.Unified.Bootstrap.PolyPageRepair
