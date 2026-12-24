module

public import DCH.Unified.Bootstrap.PrimaryChunkDLL
public import DCH.IntervalTree.Rechunk
import Mathlib.Tactic

/-! Part 3a-2b of the polymorphic 12-field primary catalog: point-list copying
and splicing (`appendPtCell12`, `copyPtList12`, `splicePtList12`, `buildFragment12`)
and zero-reversal forward-order chunk packing (`allocChunk12`, `walkPtList12`,
`splitPending12`, `packPtList12`) producing a `ChunkDLL12` matching
`IntervalTree.packList h xs` bit-for-bit in `O(xs.length + 1)` time and linear space. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PrimaryChunkOps
open PointerMachine HeapFrame Merger.Physical.BridgeCode
open IntervalTree Kinetic DCH.Columns.TreeMachine
open DCH.Unified.Bootstrap.PrimaryTicket
open DCH.Unified.Bootstrap.PrimaryCallList
open DCH.Unified.Bootstrap.PrimaryRBTree
open DCH.Unified.Bootstrap.PrimaryChunkDLL
open IntervalTree.Sentinels.Symbolic.RecordKeys (Row)
open DCH.Unified.Bootstrap.PolyPage
open FingerTree.Code.Flow
open scoped Classical

/-! ### 1. Owned Point-List Copy, Splice & Fragment Builder -/

section PtBuilders

/-- Allocate a fresh owned point-ref cell (`[0] = rTk`, `[1..11] = .nil`) and append it
onto the tail of `(rHead, rTail)` via field `1`. -/
def appendPtCell12 {R : ℕ} (rTk rHead rTail rNil rCell rT0 : Fin R) : Routine R 12 :=
  let init : Script R 12 := ops [.write rCell 0 rTk, .write rCell 1 rNil]
  .seq rT0 (Barrier.allocReg rCell)
    (.seq rT0 (init.code rT0)
      (appendTail12 rHead rTail rCell rNil rT0 1))

theorem appendPtCell12_runs {R : ℕ} {rTk rHead rTail rNil rCell rT0 : Fin R}
    (hdist : [rTk, rHead, rTail, rNil, rCell, rT0].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {ptRows frame : Rows 12} {addrs : List ℕ} {acc : List Point} {p : Point}
    (hheap : s.heap = ptRows ∪ frame) (hdis : ptRows.Disjoint frame)
    (hpt : PtListOwned12 tkAddr tag ptRows addrs (s.reg rHead) (s.reg rTail) acc)
    (htk : s.reg rTk = .ptr (tkAddr (tag p))) (hnil : s.reg rNil = .nil) :
    ∃ t ptRows' g,
      (appendPtCell12 rTk rHead rTail rNil rCell rT0).Runs s t 18 (s.size + 1) ∧
      g ∉ s.heap.keys ∧
      t.heap = ptRows' ∪ frame ∧ ptRows'.Disjoint frame ∧
      ptRows'.keys.card = ptRows.keys.card + 1 ∧
      PtListOwned12 tkAddr tag ptRows' (addrs ++ [g]) (t.reg rHead) (t.reg rTail) (acc ++ [p]) ∧
      (∀ reg : Fin R, reg ≠ rHead → reg ≠ rTail → reg ≠ rCell → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨_, _, _, hTkC, _⟩, ⟨hHT, _, hHC, _⟩, ⟨_, hTC, _⟩, ⟨hZC, _⟩, _, _⟩ := hdist
  let g := s.heap.keys.sup Nat.succ
  have hgFresh : g ∉ s.heap.keys := fresh_notMem s.heap
  have hgP : g ∉ ptRows.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ m)
  have hgF : g ∉ frame.keys := fun m => hgFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
  let s1 : PointerMachine.Store R 12 := ⟨Function.update s.reg rCell (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 := Barrier.allocReg_runs s rCell
  let rowG : Fin 12 → Word := Function.update (Function.update (fun _ => .nil) 0 (.ptr (tkAddr (tag p)))) 1 .nil
  let s2 : PointerMachine.Store R 12 := ⟨s1.reg, s.heap.insert g rowG⟩
  have hins2 : s1.heap.insert g rowG = s.heap.insert g rowG := by
    apply Finmap.ext_lookup; intro x; by_cases hx : x = g
    · subst hx; simp
    · simp [s1, Finmap.lookup_insert_of_ne _ hx]
  have hs1C : s1.reg rCell = .ptr g := Function.update_self ..
  have hs1Tk : s1.reg rTk = .ptr (tkAddr (tag p)) := (Function.update_of_ne hTkC ..).trans htk
  have hs1Nil : s1.reg rNil = .nil := (Function.update_of_ne hZC ..).trans hnil
  have hs1Lk : s1.heap.lookup g = some (fun _ => .nil) := Finmap.lookup_insert _
  let initSc : Script R 12 := ops [.write rCell 0 rTk, .write rCell 1 rNil]
  have ev2 : initSc.exec s1 = some s2 := by
    simp [initSc, ops, Script.exec, Atom.exec, hs1C, hs1Tk, hs1Nil, hs1Lk, hins2, rowG, s2]
  have step2 := (initSc.sound rT0 ev2).1
  have hcost2 : initSc.cost ≤ 4 := by simp [initSc, ops, Script.cost]
  have hrhi : ∀ j : Fin 10, rowG (Fin.natAdd 2 j) = .nil := fun j => by
    have h0 : Fin.natAdd 2 j ≠ (0 : Fin 12) := by intro e; have := congrArg Fin.val e; simp at this
    have h1 : Fin.natAdd 2 j ≠ (1 : Fin 12) := by intro e; have := congrArg Fin.val e; simp at this; omega
    simp [rowG, Function.update_of_ne h1, Function.update_of_ne h0]
  have hsz1 : s1.size = s.size + 1 := by
    change (s.heap.insert g (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert g (fun _ => .nil)).keys = insert g s.heap.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgFresh]
  have hsz2 : s2.size = s.size + 1 := by
    change (s.heap.insert g rowG).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert g rowG).keys = insert g s.heap.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgFresh]
  have hs2H : s2.reg rHead = s.reg rHead := Function.update_of_ne hHC ..
  have hs2T : s2.reg rTail = s.reg rTail := Function.update_of_ne hTC ..
  have hs2Heap : s2.heap = ptRows.insert g rowG ∪ frame := by
    change s.heap.insert g rowG = _
    rw [hheap, rows_insert_union (fun m => hgF (Finmap.mem_keys.mpr m))]
  have hdis2 : (ptRows.insert g rowG).Disjoint frame :=
    rows_disjoint_insert_left hdis (fun m => hgF (Finmap.mem_keys.mpr m))
  have hcard2 : (ptRows.insert g rowG).keys.card = ptRows.keys.card + 1 := by
    have hk : (ptRows.insert g rowG).keys = insert g ptRows.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hgP]
  cases htw : s.reg rTail with
  | nil =>
    have hpt' : PtListOwned12 tkAddr tag ptRows addrs (s.reg rHead) .nil acc := htw ▸ hpt
    obtain ⟨rfl, rfl, rfl, _, _, hnew⟩ := hpt'.snoc hgP (row := rowG) (p := p) (by simp [rowG]) (by simp [rowG]) hrhi
    have step3 := appendTail12_runs_nil rHead rTail rCell rNil rT0 hHT hHC hTC 1 s2 (hs2T.trans htw) hs1Nil hs1C
    have hfull : (appendPtCell12 rTk rHead rTail rNil rCell rT0).Runs s _ _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 step3)
    have hsing : (∅ : Rows 12).insert g rowG = Finmap.singleton g rowG := by
      apply Finmap.ext_lookup; intro i; by_cases hi : i = g
      · subst hi; simp
      · rw [Finmap.lookup_insert_of_ne _ hi, rows_singleton_lookup_ne hi, Finmap.lookup_empty]
    refine ⟨_, Finmap.singleton g rowG, g,
      hfull.mono (by omega) (by rw [hsz1, hsz2]; omega), hgFresh,
      hsing ▸ hs2Heap, hsing ▸ hdis2, hsing ▸ hcard2,
      by simpa [Store.put, Function.update_of_ne hHT] using hnew,
      fun reg hH hT hC _ => by simp [s2, s1, Store.put, Function.update_of_ne hT, Function.update_of_ne hH, Function.update_of_ne hC]⟩
  | scalar x =>
    have hpt' : PtListOwned12 tkAddr tag ptRows addrs (s.reg rHead) (.scalar x) acc := htw ▸ hpt
    have hbad := hpt'.snoc hgP (row := rowG) (p := p) (by simp [rowG]) (by simp [rowG]) hrhi
    exact False.elim (by cases hbad.2.2.2.2.1)
  | ptr tPtr =>
    have hpt' : PtListOwned12 tkAddr tag ptRows addrs (s.reg rHead) (.ptr tPtr) acc := htw ▸ hpt
    obtain ⟨tRow, rdT, hnew⟩ := hpt'.snoc hgP (row := rowG) (p := p) (by simp [rowG]) (by simp [rowG]) hrhi
    have hneTG : tPtr ≠ g := fun eq => hgP (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rdT))
    have htMem2 : tPtr ∈ ptRows.insert g rowG := Finmap.mem_insert.mpr (.inr (Finmap.mem_of_lookup_eq_some rdT))
    have htNotF : tPtr ∉ frame := fun m => hdis2 tPtr htMem2 m
    have hrdS2 : s2.heap.lookup tPtr = some tRow := by
      rw [hs2Heap, Finmap.lookup_union_left htMem2, Finmap.lookup_insert_of_ne _ hneTG, rdT]
    have step3 := appendTail12_runs_ptr rHead rTail rCell rNil rT0 hTC 1 s2 (hs2T.trans htw) hs1Nil hs1C hrdS2
    have hfull : (appendPtCell12 rTk rHead rTail rNil rCell rT0).Runs s _ _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 step3)
    let p3 := (ptRows.insert g rowG).insert tPtr (Function.update tRow 1 (.ptr g))
    have hp3Card : p3.keys.card = ptRows.keys.card + 1 := by
      have hk : p3.keys = (ptRows.insert g rowG).keys := by
        ext x; simp [p3, Finmap.mem_keys]; intro eq; subst eq; exact Finmap.mem_insert.mp htMem2
      rw [hk, hcard2]
    refine ⟨_, p3, g, hfull.mono (by omega) (by rw [hsz1, hsz2]; omega), hgFresh,
      ?_, rows_disjoint_insert_left hdis2 htNotF, hp3Card,
      by simpa [Function.update_of_ne hHT, hs2H] using hnew,
      fun reg _ hT hC _ => by simp [s2, s1, Function.update_of_ne hT, Function.update_of_ne hC]⟩
    change s2.heap.insert tPtr _ = _; rw [hs2Heap, rows_insert_union htNotF]

/-- One iteration of `copyPtList12`: load `rTk := rSrc[0]`, `rSrc := rSrc[1]`,
append onto `(rHead, rTail)`, refresh `rFlag := (rSrc == rNil)`. -/
def copyPtStep12 {R : ℕ} (rSrc rHead rTail rNil rTk rCell rFlag rT0 : Fin R) : Routine R 12 :=
  let load : Script R 12 := ops [.read rSrc 0 rTk, .read rSrc 1 rSrc]
  .seq rT0 (load.code rT0)
    (.seq rT0 (appendPtCell12 rTk rHead rTail rNil rCell rT0)
      (setEqFlag12 rSrc rNil rFlag rT0))

/-- Append fresh owned copies of every point in the read-only `PointList12` at `rSrc`
onto `(rHead, rTail)`. -/
def copyPtList12 {R : ℕ} (rSrc rHead rTail rNil rTk rCell rFlag rT0 : Fin R) : Routine R 12 :=
  .seq rT0 (setEqFlag12 rSrc rNil rFlag rT0)
    (.repeatWhile (.equal rFlag rNil) rT0
      (copyPtStep12 rSrc rHead rTail rNil rTk rCell rFlag rT0))

private theorem copyPtLoop_runs {R : ℕ}
    {rSrc rHead rTail rNil rTk rCell rFlag rT0 : Fin R}
    (hdist : [rSrc, rHead, rTail, rNil, rTk, rCell, rFlag, rT0].Nodup)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ} {frame : Rows 12} (ps : List Point) :
    ∀ (s : PointerMachine.Store R 12) (ptRows : Rows 12) (addrs : List ℕ) (acc : List Point),
      s.heap = ptRows ∪ frame → ptRows.Disjoint frame →
      PtListOwned12 tkAddr tag ptRows addrs (s.reg rHead) (s.reg rTail) acc →
      PointList12 tkAddr tag frame (s.reg rSrc) ps →
      s.reg rNil = .nil →
      s.reg rFlag = (if s.reg rSrc = .nil then .scalar 1 else .nil) →
      ∃ t ptRows' addrs' work,
        (Routine.repeatWhile (.equal rFlag rNil) rT0
          (copyPtStep12 rSrc rHead rTail rNil rTk rCell rFlag rT0)).Runs s t work (s.size + ps.length) ∧
        work ≤ 29 * ps.length + 2 ∧
        t.heap = ptRows' ∪ frame ∧ ptRows'.Disjoint frame ∧
        ptRows'.keys.card = ptRows.keys.card + ps.length ∧
        PtListOwned12 tkAddr tag ptRows' addrs' (t.reg rHead) (t.reg rTail) (acc ++ ps) ∧
        (∀ reg : Fin R, reg ≠ rSrc → reg ≠ rHead → reg ≠ rTail → reg ≠ rTk →
          reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hSH, hST, hSZ, hSTk, hSC, hSFl, hS0⟩, ⟨hHT, hHZ, hHTk, hHC, hHFl, hH0⟩,
    ⟨hTZ, hTTk, hTC, hTFl, hT0⟩, ⟨hZTk, hZC, hZFl, hZ0⟩, ⟨hTkC, hTkFl, hTk0⟩, ⟨hCFl, hC0⟩, hFl0, _⟩ := hd
  have hdistApp : [rTk, rHead, rTail, rNil, rCell, rT0].Nodup := by
    simp [List.nodup_cons, Ne.symm hHTk, Ne.symm hTTk, Ne.symm hZTk, hTkC, hTk0,
      hHT, hHZ, hHC, hH0, hTZ, hTC, hT0, hZC, hZ0, hC0]
  induction ps with
  | nil =>
    intro s ptRows addrs acc hheap hdis hpt hsrc hnil hflag
    change s.reg rSrc = .nil at hsrc
    have hfl1 : s.reg rFlag = .scalar 1 := by simp [hflag, hsrc]
    have hbr : (Comparison.equal rFlag rNil).target s = some false := by
      simp [Comparison.target, hfl1, hnil]
    exact ⟨s, ptRows, addrs, 1, Routine.while_done hbr, by simp, hheap, hdis, by simp,
      by simpa using hpt, fun _ _ _ _ _ _ _ _ => rfl⟩
  | cons p rest ih =>
    intro s ptRows addrs acc hheap hdis hpt hsrc hnil hflag
    obtain ⟨ptr, row, nextW, hsrcPtr, rdF, hr0, hr1, hrestSrc⟩ := hsrc
    have hfl0 : s.reg rFlag = .nil := by rw [hflag, ite_eq_right (by rw [hsrcPtr]; intro h; cases h)]
    have hbrLoop : (Comparison.equal rFlag rNil).target s = some true := by
      simp [Comparison.target, hfl0, hnil]
    have hnotP : ptr ∉ ptRows := fun m => hdis ptr m (Finmap.mem_of_lookup_eq_some rdF)
    have hlkS : s.heap.lookup ptr = some row := by rw [hheap, Finmap.lookup_union_right hnotP, rdF]
    let loadSc : Script R 12 := ops [.read rSrc 0 rTk, .read rSrc 1 rSrc]
    let s1 := (s.put rTk (.ptr (tkAddr (tag p)))).put rSrc nextW
    have ev1 : loadSc.exec s = some s1 := by
      simp [loadSc, ops, Script.exec, Atom.exec, Store.put, hsrcPtr, hlkS, hr0, hr1,
        Function.update_of_ne hSTk, s1]
    have step1 := (loadSc.sound rT0 ev1).1
    have hcost1 : loadSc.cost ≤ 4 := by simp [loadSc, ops, Script.cost]
    have hs1Keep : ∀ reg : Fin R, reg ≠ rTk → reg ≠ rSrc → s1.reg reg = s.reg reg := fun reg h1 h2 =>
      (Function.update_of_ne h2 ..).trans (Function.update_of_ne h1 ..)
    have hs1Tk : s1.reg rTk = .ptr (tkAddr (tag p)) := by simp [s1, Store.put, Function.update_of_ne (Ne.symm hSTk)]
    have hs1Src : s1.reg rSrc = nextW := Function.update_self ..
    obtain ⟨s2, pt2, g, step2, _, hs2Heap, hdis2, hcard2, hpt2, hs2Keep⟩ :=
      appendPtCell12_runs hdistApp s1 hheap hdis
        (hs1Keep rHead hHTk (Ne.symm hSH) ▸ hs1Keep rTail hTTk (Ne.symm hST) ▸ hpt)
        hs1Tk ((hs1Keep rNil hZTk (Ne.symm hSZ)).trans hnil)
    let s3 := s2.put rFlag (if s2.reg rSrc = s2.reg rNil then .scalar 1 else .nil)
    have step3 := setEqFlag12_runs rSrc rNil rFlag rT0 s2
    have hbody : (copyPtStep12 rSrc rHead rTail rNil rTk rCell rFlag rT0).Runs s s3 _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 step3)
    have hsz2 : s2.size = s.size + 1 := by
      unfold PointerMachine.Store.size
      rw [hs2Heap, rows_union_card hdis2, hcard2, hheap, rows_union_card hdis]; omega
    have hsz3 : s3.size = s2.size := rfl
    have hs2Src : s2.reg rSrc = nextW := (hs2Keep rSrc hSH hST hSC hS0).trans hs1Src
    have hs2Nil : s2.reg rNil = .nil :=
      (hs2Keep rNil (Ne.symm hHZ) (Ne.symm hTZ) hZC hZ0).trans ((hs1Keep rNil hZTk (Ne.symm hSZ)).trans hnil)
    have hs3Src : s3.reg rSrc = nextW := (Function.update_of_ne hSFl ..).trans hs2Src
    have hs3Nil : s3.reg rNil = .nil := (Function.update_of_ne hZFl ..).trans hs2Nil
    have hs3H : s3.reg rHead = s2.reg rHead := Function.update_of_ne hHFl ..
    have hs3T : s3.reg rTail = s2.reg rTail := Function.update_of_ne hTFl ..
    have hs3Flag : s3.reg rFlag = if s3.reg rSrc = .nil then .scalar 1 else .nil := by
      rw [hs3Src]; simp only [s3, Store.put, Function.update_self, hs2Src, hs2Nil]
    have hs3Keep : ∀ reg : Fin R, reg ≠ rSrc → reg ≠ rHead → reg ≠ rTail → reg ≠ rTk →
        reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → s3.reg reg = s.reg reg := by
      intro reg hS hH hT hTk hC hFl h0
      exact (Function.update_of_ne hFl ..).trans ((hs2Keep reg hH hT hC h0).trans (hs1Keep reg hTk hS))
    obtain ⟨t, pt', addrs', wT, hrunT, hwT, htHeap, hdis', hcard', hpt', htKeep⟩ :=
      ih s3 pt2 (addrs ++ [g]) (acc ++ [p]) hs2Heap hdis2
        (hs3H.symm ▸ hs3T.symm ▸ hpt2) (hs3Src ▸ hrestSrc) hs3Nil hs3Flag
    have hbody' : (copyPtStep12 rSrc rHead rTail rNil rTk rCell rFlag rT0).Runs s s3 27 (s.size + 1) :=
      hbody.mono (by omega) (by change max s.size (max (s.size + 1) s2.size) ≤ _; rw [hsz2]; omega)
    have hloop := Routine.while_step hbrLoop hbody' hrunT
    refine ⟨t, pt', addrs', _,
      hloop.mono le_rfl (by simp only [List.length_cons]; rw [hsz3, hsz2]; omega),
      by simp only [List.length_cons]; omega, htHeap, hdis', by simp only [List.length_cons]; omega,
      by simpa [List.append_assoc] using hpt',
      fun reg hS hH hT hTk hC hFl h0 =>
        (htKeep reg hS hH hT hTk hC hFl h0).trans (hs3Keep reg hS hH hT hTk hC hFl h0)⟩

theorem copyPtList12_runs {R : ℕ}
    {rSrc rHead rTail rNil rTk rCell rFlag rT0 : Fin R}
    (hdist : [rSrc, rHead, rTail, rNil, rTk, rCell, rFlag, rT0].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {ptRows frame : Rows 12} {addrs : List ℕ} {acc ps : List Point}
    (hheap : s.heap = ptRows ∪ frame) (hdis : ptRows.Disjoint frame)
    (hpt : PtListOwned12 tkAddr tag ptRows addrs (s.reg rHead) (s.reg rTail) acc)
    (hsrc : PointList12 tkAddr tag frame (s.reg rSrc) ps) (hnil : s.reg rNil = .nil) :
    ∃ t ptRows' addrs' work,
      (copyPtList12 rSrc rHead rTail rNil rTk rCell rFlag rT0).Runs s t work (s.size + ps.length) ∧
      work ≤ 29 * ps.length + 6 ∧
      t.heap = ptRows' ∪ frame ∧ ptRows'.Disjoint frame ∧
      ptRows'.keys.card = ptRows.keys.card + ps.length ∧
      PtListOwned12 tkAddr tag ptRows' addrs' (t.reg rHead) (t.reg rTail) (acc ++ ps) ∧
      (∀ reg : Fin R, reg ≠ rSrc → reg ≠ rHead → reg ≠ rTail → reg ≠ rTk →
        reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨_, _, _, _, _, hSFl, _⟩, ⟨_, _, _, _, hHFl, _⟩, ⟨_, _, _, hTFl, _⟩, ⟨_, _, hZFl, _⟩, _⟩ := hd
  let s1 := s.put rFlag (if s.reg rSrc = s.reg rNil then .scalar 1 else .nil)
  have step1 := setEqFlag12_runs rSrc rNil rFlag rT0 s
  have hs1Keep : ∀ reg : Fin R, reg ≠ rFlag → s1.reg reg = s.reg reg := fun reg h => Function.update_of_ne h ..
  obtain ⟨t, pt', addrs', wL, hrunL, hwL, htHeap, hdis', hcard', hpt', htKeep⟩ :=
    copyPtLoop_runs hdist ps s1 ptRows addrs acc hheap hdis
      (hs1Keep rHead hHFl ▸ hs1Keep rTail hTFl ▸ hpt) (hs1Keep rSrc hSFl ▸ hsrc)
      ((hs1Keep rNil hZFl).trans hnil) (by simp [s1, Store.put, hnil, Function.update_of_ne hSFl])
  have hfull : (copyPtList12 rSrc rHead rTail rNil rTk rCell rFlag rT0).Runs s t _ _ :=
    Routine.seq_runs rT0 step1 hrunL
  exact ⟨t, pt', addrs', _,
    hfull.mono le_rfl (by change max s.size (s.size + ps.length) ≤ _; omega),
    by omega, htHeap, hdis', hcard', hpt',
    fun reg hS hH hT hTk hC hFl h0 => (htKeep reg hS hH hT hTk hC hFl h0).trans (hs1Keep reg hFl)⟩

/-- One iteration of `splicePtList12`: load `rTk := rSrc[0]`, `rSrc := rSrc[1]`;
if `rTk == rTargetTk` copy `rExp` onto `(rHead, rTail)`, else append `rTk`. -/
def splicePtStep12 {R : ℕ}
    (rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0 : Fin R) : Routine R 12 :=
  let load : Script R 12 := ops [.read rSrc 0 rTk, .read rSrc 1 rSrc]
  .seq rT0 (load.code rT0)
    (.seq rT0 (.branch (.equal rTk rTargetTk)
        (copyPtList12 rExp rHead rTail rNil rTk rCell rFlag rT0)
        (appendPtCell12 rTk rHead rTail rNil rCell rT0))
      (setEqFlag12 rSrc rNil rFlag rT0))

/-- Walk read-only `PointList12` at `rSrc`, replacing the unique occurrence of `target`
(matched via `rTargetTk = .ptr (tkAddr (tag target))`) with fresh copies of `rExp`.
Appends exact `Merger.splice target exposed ps` onto `(rHead, rTail)`. -/
def splicePtList12 {R : ℕ}
    (rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0 : Fin R) : Routine R 12 :=
  .seq rT0 (setEqFlag12 rSrc rNil rFlag rT0)
    (.repeatWhile (.equal rFlag rNil) rT0
      (splicePtStep12 rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0))

private theorem splice_of_notMem {p : Point} {fresh xs : List Point} (h : p ∉ xs) :
    Merger.splice p fresh xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hne : x ≠ p := fun eq => h (eq ▸ .head _)
    simp [Merger.splice, hne, ih fun m => h (.tail _ m)]

private theorem splice_length_le (p : Point) (fresh xs : List Point) :
    (Merger.splice p fresh xs).length ≤ xs.length + fresh.length := by
  induction xs with
  | nil => simp [Merger.splice]
  | cons x rest ih =>
    by_cases hx : x = p
    · simp [Merger.splice, hx]; omega
    · simp [Merger.splice, hx]; omega

private theorem splicePtLoop_runs {R : ℕ}
    {rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0 : Fin R}
    (hdist : [rSrc, rTargetTk, rExp, rHead, rTail, rNil, rTk, rCell, rFlag, rT0].Nodup)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ} {frame : Rows 12} {target : Point} {exposed : List Point}
    (ps : List Point) :
    ∀ (s : PointerMachine.Store R 12) (ptRows : Rows 12) (addrs : List ℕ) (acc : List Point),
      s.heap = ptRows ∪ frame → ptRows.Disjoint frame →
      PtListOwned12 tkAddr tag ptRows addrs (s.reg rHead) (s.reg rTail) acc →
      PointList12 tkAddr tag frame (s.reg rSrc) ps →
      ps.Nodup →
      (∀ x ∈ ps, x = target ↔ tkAddr (tag x) = tkAddr (tag target)) →
      (target ∈ ps → PointList12 tkAddr tag frame (s.reg rExp) exposed) →
      s.reg rTargetTk = .ptr (tkAddr (tag target)) →
      s.reg rNil = .nil →
      s.reg rFlag = (if s.reg rSrc = .nil then .scalar 1 else .nil) →
      ∃ t ptRows' addrs' work,
        (Routine.repeatWhile (.equal rFlag rNil) rT0
          (splicePtStep12 rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0)).Runs s t work
          (s.size + (Merger.splice target exposed ps).length) ∧
        work ≤ 30 * ps.length + (if target ∈ ps then 29 * exposed.length + 10 else 0) + 2 ∧
        t.heap = ptRows' ∪ frame ∧ ptRows'.Disjoint frame ∧
        ptRows'.keys.card = ptRows.keys.card + (Merger.splice target exposed ps).length ∧
        PtListOwned12 tkAddr tag ptRows' addrs' (t.reg rHead) (t.reg rTail)
          (acc ++ Merger.splice target exposed ps) ∧
        (∀ reg : Fin R, reg ≠ rSrc → reg ≠ rExp → reg ≠ rHead → reg ≠ rTail → reg ≠ rTk →
          reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hSTgt, hSE, hSH, hST, hSZ, hSTk, hSC, hSFl, hS0⟩,
    ⟨hTgtE, hTgtH, hTgtT, hTgtZ, hTgtTk, hTgtC, hTgtFl, hTgt0⟩,
    ⟨hEH, hET, hEZ, hETk, hEC, hEFl, hE0⟩,
    ⟨hHT, hHZ, hHTk, hHC, hHFl, hH0⟩,
    ⟨hTZ, hTTk, hTC, hTFl, hT0⟩,
    ⟨hZTk, hZC, hZFl, hZ0⟩, ⟨hTkC, hTkFl, hTk0⟩, ⟨hCFl, hC0⟩, hFl0, _⟩ := hd
  have hdistApp : [rTk, rHead, rTail, rNil, rCell, rT0].Nodup := by
    simp [List.nodup_cons, Ne.symm hHTk, Ne.symm hTTk, Ne.symm hZTk, hTkC, hTk0,
      hHT, hHZ, hHC, hH0, hTZ, hTC, hT0, hZC, hZ0, hC0]
  have hdistCp : [rExp, rHead, rTail, rNil, rTk, rCell, rFlag, rT0].Nodup := by
    simp [List.nodup_cons, hEH, hET, hEZ, hETk, hEC, hEFl, hE0,
      hHT, hHZ, hHTk, hHC, hHFl, hH0, hTZ, hTTk, hTC, hTFl, hT0,
      hZTk, hZC, hZFl, hZ0, hTkC, hTkFl, hTk0, hCFl, hC0, hFl0]
  induction ps with
  | nil =>
    intro s ptRows addrs acc hheap hdis hpt hsrc _ _ _ _ hnil hflag
    change s.reg rSrc = .nil at hsrc
    have hfl1 : s.reg rFlag = .scalar 1 := by simp [hflag, hsrc]
    have hbr : (Comparison.equal rFlag rNil).target s = some false := by
      simp [Comparison.target, hfl1, hnil]
    exact ⟨s, ptRows, addrs, 1, Routine.while_done hbr, by simp, hheap, hdis, by simp [Merger.splice],
      by simpa [Merger.splice] using hpt, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | cons p rest ih =>
    intro s ptRows addrs acc hheap hdis hpt hsrc hnd hinj hexp htgt hnil hflag
    obtain ⟨ptr, row, nextW, hsrcPtr, rdF, hr0, hr1, hrestSrc⟩ := hsrc
    obtain ⟨hpNotR, hndR⟩ := List.nodup_cons.mp hnd
    have hfl0 : s.reg rFlag = .nil := by rw [hflag, ite_eq_right (by rw [hsrcPtr]; intro h; cases h)]
    have hbrLoop : (Comparison.equal rFlag rNil).target s = some true := by
      simp [Comparison.target, hfl0, hnil]
    have hnotP : ptr ∉ ptRows := fun m => hdis ptr m (Finmap.mem_of_lookup_eq_some rdF)
    have hlkS : s.heap.lookup ptr = some row := by rw [hheap, Finmap.lookup_union_right hnotP, rdF]
    let loadSc : Script R 12 := ops [.read rSrc 0 rTk, .read rSrc 1 rSrc]
    let s1 := (s.put rTk (.ptr (tkAddr (tag p)))).put rSrc nextW
    have ev1 : loadSc.exec s = some s1 := by
      simp [loadSc, ops, Script.exec, Atom.exec, Store.put, hsrcPtr, hlkS, hr0, hr1,
        Function.update_of_ne hSTk, s1]
    have step1 := (loadSc.sound rT0 ev1).1
    have hcost1 : loadSc.cost ≤ 4 := by simp [loadSc, ops, Script.cost]
    have hs1Keep : ∀ reg : Fin R, reg ≠ rTk → reg ≠ rSrc → s1.reg reg = s.reg reg := fun reg h1 h2 =>
      (Function.update_of_ne h2 ..).trans (Function.update_of_ne h1 ..)
    have hs1Tk : s1.reg rTk = .ptr (tkAddr (tag p)) := by simp [s1, Store.put, Function.update_of_ne (Ne.symm hSTk)]
    have hs1Tgt : s1.reg rTargetTk = .ptr (tkAddr (tag target)) :=
      (hs1Keep rTargetTk hTgtTk (Ne.symm hSTgt)).trans htgt
    have hs1Src : s1.reg rSrc = nextW := Function.update_self ..
    have hs1Nil : s1.reg rNil = .nil := (hs1Keep rNil hZTk (Ne.symm hSZ)).trans hnil
    have hpt1 : PtListOwned12 tkAddr tag ptRows addrs (s1.reg rHead) (s1.reg rTail) acc :=
      hs1Keep rHead hHTk (Ne.symm hSH) ▸ hs1Keep rTail hTTk (Ne.symm hST) ▸ hpt
    by_cases hpEq : p = target
    · subst hpEq
      have hbrEq : (Comparison.equal rTk rTargetTk).target s1 = some true := by
        simp [Comparison.target, hs1Tk, hs1Tgt]
      have hexp1 : PointList12 tkAddr tag frame (s1.reg rExp) exposed :=
        (hs1Keep rExp hETk (Ne.symm hSE)) ▸ hexp (.head _)
      obtain ⟨s2, pt2, addrs2, w2, step2a, hw2, hs2Heap, hdis2, hcard2, hpt2, hs2Keep⟩ :=
        copyPtList12_runs hdistCp s1 hheap hdis hpt1 hexp1 hs1Nil
      have step2 := Routine.branch_runs (Q := appendPtCell12 rTk rHead rTail rNil rCell rT0) hbrEq step2a
      let s3 := s2.put rFlag (if s2.reg rSrc = s2.reg rNil then .scalar 1 else .nil)
      have step3 := setEqFlag12_runs rSrc rNil rFlag rT0 s2
      have hbody : (splicePtStep12 rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0).Runs s s3 _ _ :=
        Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 step3)
      have hsz2 : s2.size = s.size + exposed.length := by
        unfold PointerMachine.Store.size
        rw [hs2Heap, rows_union_card hdis2, hcard2, hheap, rows_union_card hdis]; omega
      have hsz3 : s3.size = s2.size := rfl
      have hs2Src : s2.reg rSrc = nextW := (hs2Keep rSrc hSE hSH hST hSTk hSC hSFl hS0).trans hs1Src
      have hs2Nil : s2.reg rNil = .nil := (hs2Keep rNil (Ne.symm hEZ) (Ne.symm hHZ) (Ne.symm hTZ) hZTk hZC hZFl hZ0).trans hs1Nil
      have hs3Src : s3.reg rSrc = nextW := (Function.update_of_ne hSFl ..).trans hs2Src
      have hs3Nil : s3.reg rNil = .nil := (Function.update_of_ne hZFl ..).trans hs2Nil
      have hs3H : s3.reg rHead = s2.reg rHead := Function.update_of_ne hHFl ..
      have hs3T : s3.reg rTail = s2.reg rTail := Function.update_of_ne hTFl ..
      have hs3Tgt : s3.reg rTargetTk = .ptr (tkAddr (tag p)) :=
        (Function.update_of_ne hTgtFl ..).trans ((hs2Keep rTargetTk hTgtE hTgtH hTgtT hTgtTk hTgtC hTgtFl hTgt0).trans hs1Tgt)
      have hs3Flag : s3.reg rFlag = if s3.reg rSrc = .nil then .scalar 1 else .nil := by
        rw [hs3Src]; simp only [s3, Store.put, Function.update_self, hs2Src, hs2Nil]
      have hs3Keep : ∀ reg : Fin R, reg ≠ rSrc → reg ≠ rExp → reg ≠ rHead → reg ≠ rTail → reg ≠ rTk →
          reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → s3.reg reg = s.reg reg := by
        intro reg hS hE hH hT hTk hC hFl h0
        exact (Function.update_of_ne hFl ..).trans ((hs2Keep reg hE hH hT hTk hC hFl h0).trans (hs1Keep reg hTk hS))
      obtain ⟨t, pt', addrs', wT, hrunT, hwT, htHeap, hdis', hcard', hpt', htKeep⟩ :=
        ih s3 pt2 addrs2 (acc ++ exposed) hs2Heap hdis2
          (hs3H.symm ▸ hs3T.symm ▸ hpt2) (hs3Src ▸ hrestSrc) hndR
          (fun x hx => hinj x (.tail _ hx)) (fun hm => False.elim (hpNotR hm)) hs3Tgt hs3Nil hs3Flag
      have hsplR : Merger.splice p exposed rest = rest := splice_of_notMem hpNotR
      have hsplAll : Merger.splice p exposed (p :: rest) = exposed ++ rest := by simp [Merger.splice]
      rw [hsplR] at hrunT hcard' hpt'
      rw [ite_eq_right hpNotR] at hwT
      have hbody' : (splicePtStep12 rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0).Runs s s3
          (29 * exposed.length + 17) (s.size + exposed.length) :=
        hbody.mono (by omega) (by change max s.size (max (max s.size (s.size + exposed.length)) s2.size) ≤ _; rw [hsz2]; omega)
      have hloop := Routine.while_step hbrLoop hbody' hrunT
      refine ⟨t, pt', addrs', _,
        hloop.mono le_rfl (by rw [hsplAll, List.length_append, hsz3, hsz2]; omega),
        by rw [ite_eq_left (List.mem_cons_self)]; simp only [List.length_cons]; omega,
        htHeap, hdis', by rw [hsplAll, List.length_append]; omega,
        by simpa [hsplAll, List.append_assoc] using hpt',
        fun reg hS hE hH hT hTk hC hFl h0 =>
          (htKeep reg hS hE hH hT hTk hC hFl h0).trans (hs3Keep reg hS hE hH hT hTk hC hFl h0)⟩
    · have hneTk : tkAddr (tag p) ≠ tkAddr (tag target) := fun eq => hpEq ((hinj p (.head _)).mpr eq)
      have hbrNe : (Comparison.equal rTk rTargetTk).target s1 = some false := by
        simp [Comparison.target, hs1Tk, hs1Tgt, hneTk]
      obtain ⟨s2, pt2, g, step2a, _, hs2Heap, hdis2, hcard2, hpt2, hs2Keep⟩ :=
        appendPtCell12_runs hdistApp s1 hheap hdis hpt1 hs1Tk hs1Nil
      have step2 := Routine.branch_runs (P := copyPtList12 rExp rHead rTail rNil rTk rCell rFlag rT0) hbrNe step2a
      let s3 := s2.put rFlag (if s2.reg rSrc = s2.reg rNil then .scalar 1 else .nil)
      have step3 := setEqFlag12_runs rSrc rNil rFlag rT0 s2
      have hbody : (splicePtStep12 rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0).Runs s s3 _ _ :=
        Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 step3)
      have hsz2 : s2.size = s.size + 1 := by
        unfold PointerMachine.Store.size
        rw [hs2Heap, rows_union_card hdis2, hcard2, hheap, rows_union_card hdis]; omega
      have hsz3 : s3.size = s2.size := rfl
      have hs2Src : s2.reg rSrc = nextW := (hs2Keep rSrc hSH hST hSC hS0).trans hs1Src
      have hs2Nil : s2.reg rNil = .nil := (hs2Keep rNil (Ne.symm hHZ) (Ne.symm hTZ) hZC hZ0).trans hs1Nil
      have hs3Src : s3.reg rSrc = nextW := (Function.update_of_ne hSFl ..).trans hs2Src
      have hs3Nil : s3.reg rNil = .nil := (Function.update_of_ne hZFl ..).trans hs2Nil
      have hs3H : s3.reg rHead = s2.reg rHead := Function.update_of_ne hHFl ..
      have hs3T : s3.reg rTail = s2.reg rTail := Function.update_of_ne hTFl ..
      have hs3Tgt : s3.reg rTargetTk = .ptr (tkAddr (tag target)) :=
        (Function.update_of_ne hTgtFl ..).trans ((hs2Keep rTargetTk hTgtH hTgtT hTgtC hTgt0).trans hs1Tgt)
      have hs3Exp : s3.reg rExp = s.reg rExp :=
        (Function.update_of_ne hEFl ..).trans ((hs2Keep rExp hEH hET hEC hE0).trans (hs1Keep rExp hETk (Ne.symm hSE)))
      have hs3Flag : s3.reg rFlag = if s3.reg rSrc = .nil then .scalar 1 else .nil := by
        rw [hs3Src]; simp only [s3, Store.put, Function.update_self, hs2Src, hs2Nil]
      have hs3Keep : ∀ reg : Fin R, reg ≠ rSrc → reg ≠ rExp → reg ≠ rHead → reg ≠ rTail → reg ≠ rTk →
          reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → s3.reg reg = s.reg reg := by
        intro reg hS _ hH hT hTk hC hFl h0
        exact (Function.update_of_ne hFl ..).trans ((hs2Keep reg hH hT hC h0).trans (hs1Keep reg hTk hS))
      obtain ⟨t, pt', addrs', wT, hrunT, hwT, htHeap, hdis', hcard', hpt', htKeep⟩ :=
        ih s3 pt2 (addrs ++ [g]) (acc ++ [p]) hs2Heap hdis2
          (hs3H.symm ▸ hs3T.symm ▸ hpt2) (hs3Src ▸ hrestSrc) hndR
          (fun x hx => hinj x (.tail _ hx)) (fun hm => hs3Exp.symm ▸ hexp (.tail _ hm)) hs3Tgt hs3Nil hs3Flag
      have hsplAll : Merger.splice target exposed (p :: rest) = p :: Merger.splice target exposed rest := by
        simp [Merger.splice, hpEq]
      have hmemIff : target ∈ p :: rest ↔ target ∈ rest := by
        simp [List.mem_cons, Ne.symm hpEq]
      have hbody' : (splicePtStep12 rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0).Runs s s3
          28 (s.size + 1) :=
        hbody.mono (by omega) (by change max s.size (max (max s.size (s.size + 1)) s2.size) ≤ _; rw [hsz2]; omega)
      have hloop := Routine.while_step hbrLoop hbody' hrunT
      refine ⟨t, pt', addrs', _,
        hloop.mono le_rfl (by rw [hsplAll, List.length_cons, hsz3, hsz2]; omega),
        by simp only [List.length_cons, hmemIff]; omega,
        htHeap, hdis', by rw [hsplAll, List.length_cons]; omega,
        by simpa [hsplAll, List.append_assoc] using hpt',
        fun reg hS hE hH hT hTk hC hFl h0 =>
          (htKeep reg hS hE hH hT hTk hC hFl h0).trans (hs3Keep reg hS hE hH hT hTk hC hFl h0)⟩

theorem splicePtList12_runs {R : ℕ}
    {rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0 : Fin R}
    (hdist : [rSrc, rTargetTk, rExp, rHead, rTail, rNil, rTk, rCell, rFlag, rT0].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {ptRows frame : Rows 12} {addrs : List ℕ} {acc ps exposed : List Point} {target : Point}
    (hheap : s.heap = ptRows ∪ frame) (hdis : ptRows.Disjoint frame)
    (hpt : PtListOwned12 tkAddr tag ptRows addrs (s.reg rHead) (s.reg rTail) acc)
    (hsrc : PointList12 tkAddr tag frame (s.reg rSrc) ps)
    (hnd : ps.Nodup)
    (hinj : ∀ x ∈ ps, x = target ↔ tkAddr (tag x) = tkAddr (tag target))
    (hexp : target ∈ ps → PointList12 tkAddr tag frame (s.reg rExp) exposed)
    (htgt : s.reg rTargetTk = .ptr (tkAddr (tag target))) (hnil : s.reg rNil = .nil) :
    ∃ t ptRows' addrs' work,
      (splicePtList12 rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0).Runs s t work
        (s.size + (Merger.splice target exposed ps).length) ∧
      work ≤ 30 * ps.length + 29 * exposed.length + 16 ∧
      t.heap = ptRows' ∪ frame ∧ ptRows'.Disjoint frame ∧
      ptRows'.keys.card = ptRows.keys.card + (Merger.splice target exposed ps).length ∧
      PtListOwned12 tkAddr tag ptRows' addrs' (t.reg rHead) (t.reg rTail)
        (acc ++ Merger.splice target exposed ps) ∧
      (∀ reg : Fin R, reg ≠ rSrc → reg ≠ rExp → reg ≠ rHead → reg ≠ rTail → reg ≠ rTk →
        reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨_, _, _, _, _, _, _, hSFl, _⟩, ⟨_, _, _, _, _, _, hTgtFl, _⟩, ⟨_, _, _, _, _, hEFl, _⟩,
    ⟨_, _, _, _, hHFl, _⟩, ⟨_, _, _, hTFl, _⟩, ⟨_, _, hZFl, _⟩, _⟩ := hd
  let s1 := s.put rFlag (if s.reg rSrc = s.reg rNil then .scalar 1 else .nil)
  have step1 := setEqFlag12_runs rSrc rNil rFlag rT0 s
  have hs1Keep : ∀ reg : Fin R, reg ≠ rFlag → s1.reg reg = s.reg reg := fun reg h => Function.update_of_ne h ..
  obtain ⟨t, pt', addrs', wL, hrunL, hwL, htHeap, hdis', hcard', hpt', htKeep⟩ :=
    splicePtLoop_runs hdist ps s1 ptRows addrs acc hheap hdis
      (hs1Keep rHead hHFl ▸ hs1Keep rTail hTFl ▸ hpt) (hs1Keep rSrc hSFl ▸ hsrc) hnd hinj
      (fun hm => hs1Keep rExp hEFl ▸ hexp hm) ((hs1Keep rTargetTk hTgtFl).trans htgt)
      ((hs1Keep rNil hZFl).trans hnil) (by simp [s1, Store.put, hnil, Function.update_of_ne hSFl])
  have hfull : (splicePtList12 rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0).Runs s t _ _ :=
    Routine.seq_runs rT0 step1 hrunL
  have hs1Sz : s1.size = s.size := rfl
  exact ⟨t, pt', addrs', _,
    hfull.mono le_rfl (by rw [hs1Sz]; omega),
    by split at hwL <;> omega, htHeap, hdis', hcard', hpt',
    fun reg hS hE hH hT hTk hC hFl h0 => (htKeep reg hS hE hH hT hTk hC hFl h0).trans (hs1Keep reg hFl)⟩

/-- Build an owned `PtListOwned12` representing the repaired window fragment
`optPts prev? ++ Merger.splice target exposed center.pts ++ optPts next?`
given pointers `rPrevCh` (`.nil` or `.ptr prev.addr`), `rCenterCh`, `rNextCh`
(`.nil` or `.ptr next.addr`), `rTargetTk`, `rExp`. -/
def buildFragment12 {R : ℕ}
    (rPrevCh rCenterCh rNextCh rTargetTk rExp rHead rTail rSrc rNil rTk rCell rFlag rT0 : Fin R) :
    Routine R 12 :=
  let clr : Script R 12 := ops [.assignment (.clear rHead), .assignment (.clear rTail)]
  let doPrev : Routine R 12 :=
    .branch (.equal rPrevCh rNil) (Routine.skip R 12)
      (.seq rT0 ((ops [.read rPrevCh 1 rSrc] : Script R 12).code rT0)
        (copyPtList12 rSrc rHead rTail rNil rTk rCell rFlag rT0))
  let doCenter : Routine R 12 :=
    .seq rT0 ((ops [.read rCenterCh 1 rSrc] : Script R 12).code rT0)
      (splicePtList12 rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0)
  let doNext : Routine R 12 :=
    .branch (.equal rNextCh rNil) (Routine.skip R 12)
      (.seq rT0 ((ops [.read rNextCh 1 rSrc] : Script R 12).code rT0)
        (copyPtList12 rSrc rHead rTail rNil rTk rCell rFlag rT0))
  .seq rT0 (clr.code rT0)
    (.seq rT0 doPrev
      (.seq rT0 doCenter doNext))

theorem buildFragment12_runs {R : ℕ}
    {rPrevCh rCenterCh rNextCh rTargetTk rExp rHead rTail rSrc rNil rTk rCell rFlag rT0 : Fin R}
    (hdist : [rPrevCh, rCenterCh, rNextCh, rTargetTk, rExp, rHead, rTail, rSrc, rNil, rTk, rCell, rFlag, rT0].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ} {frame : Rows 12}
    {prev? next? : Option ChunkEntry} {center : ChunkEntry} {exposed : List Point} {target : Point}
    (hheap : s.heap = frame)
    (hprev : match prev? with
      | none => s.reg rPrevCh = .nil
      | some a => s.reg rPrevCh = .ptr a.addr ∧
          ∃ row ptH, frame.lookup a.addr = some row ∧ row 1 = ptH ∧ PointList12 tkAddr tag frame ptH a.pts)
    (hcenter : s.reg rCenterCh = .ptr center.addr ∧
      ∃ row ptH, frame.lookup center.addr = some row ∧ row 1 = ptH ∧ PointList12 tkAddr tag frame ptH center.pts)
    (hnext : match next? with
      | none => s.reg rNextCh = .nil
      | some b => s.reg rNextCh = .ptr b.addr ∧
          ∃ row ptH, frame.lookup b.addr = some row ∧ row 1 = ptH ∧ PointList12 tkAddr tag frame ptH b.pts)
    (hnd : center.pts.Nodup)
    (hinj : ∀ x ∈ center.pts, x = target ↔ tkAddr (tag x) = tkAddr (tag target))
    (hexp : target ∈ center.pts → PointList12 tkAddr tag frame (s.reg rExp) exposed)
    (htgt : s.reg rTargetTk = .ptr (tkAddr (tag target))) (hnil : s.reg rNil = .nil) :
    let frag := prev?.toList.flatMap ChunkEntry.pts ++
      Merger.splice target exposed center.pts ++ next?.toList.flatMap ChunkEntry.pts
    ∃ t fragRows fragAddrs work,
      (buildFragment12 rPrevCh rCenterCh rNextCh rTargetTk rExp rHead rTail rSrc rNil rTk rCell rFlag rT0).Runs
        s t work (s.size + frag.length) ∧
      work ≤ 30 * (prev?.toList.flatMap ChunkEntry.pts).length +
        30 * center.pts.length + 29 * exposed.length +
        30 * (next?.toList.flatMap ChunkEntry.pts).length + 52 ∧
      t.heap = fragRows ∪ frame ∧ fragRows.Disjoint frame ∧
      PtListOwned12 tkAddr tag fragRows fragAddrs (t.reg rHead) (t.reg rTail) frag ∧
      (∀ reg : Fin R, reg ≠ rExp → reg ≠ rHead → reg ≠ rTail → reg ≠ rSrc →
        reg ≠ rTk → reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨_, _, _, _, hPrH, hPrT, hPrS, hPrZ, hPrTk, hPrC, hPrFl, hPr0⟩,
    ⟨_, _, _, hCH, hCT, hCS, hCZ, hCTk, hCC, hCFl, hC0⟩,
    ⟨_, _, hNH, hNT, hNS, hNZ, hNTk, hNC, hNFl, hN0⟩,
    ⟨hTgtE, hTgtH, hTgtT, hTgtS, hTgtZ, hTgtTk, hTgtC, hTgtFl, hTgt0⟩,
    ⟨hEH, hET, hES, hEZ, hETk, hEC, hEFl, hE0⟩,
    ⟨hHT, hHS, hHZ, hHTk, hHC, hHFl, hH0⟩,
    ⟨hTS, hTZ, hTTk, hTC, hTFl, hT0⟩,
    ⟨hSZ, hSTk, hSC, hSFl, hS0⟩,
    ⟨hZTk, hZC, hZFl, hZ0⟩, ⟨hTkC, hTkFl, hTk0⟩, ⟨hCFl2, hC02⟩, hFl0, _⟩ := hd
  have hdistCp : [rSrc, rHead, rTail, rNil, rTk, rCell, rFlag, rT0].Nodup := by
    simp [List.nodup_cons, Ne.symm hHS, Ne.symm hTS, hSZ, hSTk, hSC, hSFl, hS0,
      hHT, hHZ, hHTk, hHC, hHFl, hH0, hTZ, hTTk, hTC, hTFl, hT0,
      hZTk, hZC, hZFl, hZ0, hTkC, hTkFl, hTk0, hCFl2, hC02, hFl0]
  have hdistSp : [rSrc, rTargetTk, rExp, rHead, rTail, rNil, rTk, rCell, rFlag, rT0].Nodup := by
    simp [List.nodup_cons, Ne.symm hTgtS, Ne.symm hES, Ne.symm hHS, Ne.symm hTS, hSZ, hSTk, hSC, hSFl, hS0,
      hTgtE, hTgtH, hTgtT, hTgtZ, hTgtTk, hTgtC, hTgtFl, hTgt0,
      hEH, hET, hEZ, hETk, hEC, hEFl, hE0,
      hHT, hHZ, hHTk, hHC, hHFl, hH0, hTZ, hTTk, hTC, hTFl, hT0,
      hZTk, hZC, hZFl, hZ0, hTkC, hTkFl, hTk0, hCFl2, hC02, hFl0]
  let pPts := prev?.toList.flatMap ChunkEntry.pts
  let cPts := Merger.splice target exposed center.pts
  let nPts := next?.toList.flatMap ChunkEntry.pts
  let clrSc : Script R 12 := ops [.assignment (.clear rHead), .assignment (.clear rTail)]
  let s1 := (s.put rHead .nil).put rTail .nil
  have ev1 : clrSc.exec s = some s1 := rfl
  have step1 := (clrSc.sound rT0 ev1).1
  have hcost1 : clrSc.cost ≤ 4 := by simp [clrSc, ops, Script.cost]
  have hs1Keep : ∀ reg : Fin R, reg ≠ rHead → reg ≠ rTail → s1.reg reg = s.reg reg := fun reg h1 h2 =>
    (Function.update_of_ne h2 ..).trans (Function.update_of_ne h1 ..)
  have hs1Heap : s1.heap = (∅ : Rows 12) ∪ frame := by change s.heap = _; simpa using hheap
  have hs1Sz : s1.size = s.size := rfl
  have hs1Nil : s1.reg rNil = .nil := (hs1Keep rNil (Ne.symm hHZ) (Ne.symm hTZ)).trans hnil
  have hs1Pt0 : PtListOwned12 tkAddr tag ∅ [] (s1.reg rHead) (s1.reg rTail) [] :=
    ⟨rfl, by simp [s1, Store.put, Function.update_of_ne hHT], by simp [s1, Store.put]⟩
  have hstep2 : ∃ s2 pt2 addrs2 w2,
      (Routine.branch (.equal rPrevCh rNil) (Routine.skip R 12)
        (.seq rT0 ((ops [.read rPrevCh 1 rSrc] : Script R 12).code rT0)
          (copyPtList12 rSrc rHead rTail rNil rTk rCell rFlag rT0))).Runs s1 s2 w2 (s.size + pPts.length) ∧
      w2 ≤ 29 * pPts.length + 12 ∧
      s2.heap = pt2 ∪ frame ∧ pt2.Disjoint frame ∧
      pt2.keys.card = pPts.length ∧
      PtListOwned12 tkAddr tag pt2 addrs2 (s2.reg rHead) (s2.reg rTail) pPts ∧
      (∀ reg : Fin R, reg ≠ rHead → reg ≠ rTail → reg ≠ rSrc → reg ≠ rTk →
        reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → s2.reg reg = s1.reg reg) := by
    cases prev? with
    | none =>
      have hpr1 : s1.reg rPrevCh = .nil := (hs1Keep rPrevCh hPrH hPrT).trans hprev
      have hbr : (Comparison.equal rPrevCh rNil).target s1 = some true := by simp [Comparison.target, hpr1, hs1Nil]
      have hrun := Routine.branch_runs
        (Q := .seq rT0 ((ops [.read rPrevCh 1 rSrc] : Script R 12).code rT0)
          (copyPtList12 rSrc rHead rTail rNil rTk rCell rFlag rT0)) hbr (Routine.skip_runs s1)
      exact ⟨s1, ∅, [], _, hrun.mono le_rfl (by rw [hs1Sz]; omega), by simp, hs1Heap,
        fun _ h _ => Finmap.notMem_empty h, by simp [pPts], hs1Pt0, fun _ _ _ _ _ _ _ _ => rfl⟩
    | some a =>
      obtain ⟨hprPtr, rowA, ptHA, rdA, hrA1, hptA⟩ := hprev
      have hpr1 : s1.reg rPrevCh = .ptr a.addr := (hs1Keep rPrevCh hPrH hPrT).trans hprPtr
      have hbr : (Comparison.equal rPrevCh rNil).target s1 = some false := by simp [Comparison.target, hpr1, hs1Nil]
      let s1a := s1.put rSrc ptHA
      have evA : (ops [.read rPrevCh 1 rSrc] : Script R 12).exec s1 = some s1a := by
        have hlk : s1.heap.lookup a.addr = some rowA := by change s.heap.lookup a.addr = _; rw [hheap]; exact rdA
        simp [ops, Script.exec, Atom.exec, hpr1, hlk, hrA1, s1a]
      have rA := ((ops [.read rPrevCh 1 rSrc] : Script R 12).sound rT0 evA).1
      have hcostA : (ops [.read rPrevCh 1 rSrc] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
      have hs1aH : s1a.reg rHead = s1.reg rHead := Function.update_of_ne hHS ..
      have hs1aT : s1a.reg rTail = s1.reg rTail := Function.update_of_ne hTS ..
      obtain ⟨s2, pt2, addrs2, wCp, rCp, hwCp, hs2Heap, hdis2, hcard2, hpt2, hs2Keep⟩ :=
        copyPtList12_runs hdistCp s1a hs1Heap (fun _ h _ => Finmap.notMem_empty h)
          (hs1aH.symm ▸ hs1aT.symm ▸ hs1Pt0)
          (by simpa [s1a, Store.put] using hptA) ((Function.update_of_ne (Ne.symm hSZ) ..).trans hs1Nil)
      have hrun := Routine.branch_runs (P := Routine.skip R 12) hbr (Routine.seq_runs rT0 rA rCp)
      have hs1aSz : s1a.size = s.size := rfl
      refine ⟨s2, pt2, addrs2, _,
        hrun.mono le_rfl (by rw [hs1Sz, hs1aSz]; simp [pPts]),
        by simp only [pPts, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega,
        hs2Heap, hdis2, by simpa [pPts] using hcard2, by simpa [pPts] using hpt2,
        fun reg hH hT hS hTk hC hFl h0 => (hs2Keep reg hS hH hT hTk hC hFl h0).trans (Function.update_of_ne hS ..)⟩
  obtain ⟨s2, pt2, addrs2, w2, step2, hw2, hs2Heap, hdis2, hcard2, hpt2, hs2Keep⟩ := hstep2
  have hsz2 : s2.size = s.size + pPts.length := by
    unfold PointerMachine.Store.size
    rw [hs2Heap, rows_union_card hdis2, hcard2, hheap]; omega
  obtain ⟨hcPtr, rowC, ptHC, rdC, hrC1, hptC⟩ := hcenter
  have hs2Cen : s2.reg rCenterCh = .ptr center.addr :=
    (hs2Keep rCenterCh hCH hCT hCS hCTk hCC hCFl hC0).trans ((hs1Keep rCenterCh hCH hCT).trans hcPtr)
  have hs2NotC : center.addr ∉ pt2 := fun m => hdis2 center.addr m (Finmap.mem_of_lookup_eq_some rdC)
  have hs2LkC : s2.heap.lookup center.addr = some rowC := by rw [hs2Heap, Finmap.lookup_union_right hs2NotC, rdC]
  let s2a := s2.put rSrc ptHC
  have evC : (ops [.read rCenterCh 1 rSrc] : Script R 12).exec s2 = some s2a := by
    simp [ops, Script.exec, Atom.exec, hs2Cen, hs2LkC, hrC1, s2a]
  have rC1 := ((ops [.read rCenterCh 1 rSrc] : Script R 12).sound rT0 evC).1
  have hcostC1 : (ops [.read rCenterCh 1 rSrc] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  have hs2aKeep : ∀ reg : Fin R, reg ≠ rSrc → s2a.reg reg = s2.reg reg := fun reg h => Function.update_of_ne h ..
  have hs2aExp : s2a.reg rExp = s.reg rExp :=
    (hs2aKeep rExp hES).trans ((hs2Keep rExp hEH hET hES hETk hEC hEFl hE0).trans (hs1Keep rExp hEH hET))
  have hs2aTgt : s2a.reg rTargetTk = .ptr (tkAddr (tag target)) :=
    (hs2aKeep rTargetTk hTgtS).trans ((hs2Keep rTargetTk hTgtH hTgtT hTgtS hTgtTk hTgtC hTgtFl hTgt0).trans
      ((hs1Keep rTargetTk hTgtH hTgtT).trans htgt))
  have hs2aNil : s2a.reg rNil = .nil :=
    (hs2aKeep rNil (Ne.symm hSZ)).trans ((hs2Keep rNil (Ne.symm hHZ) (Ne.symm hTZ) (Ne.symm hSZ) hZTk hZC hZFl hZ0).trans hs1Nil)
  obtain ⟨s3, pt3, addrs3, w3a, rC2, hw3a, hs3Heap, hdis3, hcard3, hpt3, hs3Keep⟩ :=
    splicePtList12_runs hdistSp s2a hs2Heap hdis2
      (hs2aKeep rHead hHS ▸ hs2aKeep rTail hTS ▸ hpt2)
      (by simpa [s2a, Store.put] using hptC) hnd hinj (fun hm => hs2aExp.symm ▸ hexp hm) hs2aTgt hs2aNil
  have step3 : (Routine.seq rT0 ((ops [.read rCenterCh 1 rSrc] : Script R 12).code rT0)
      (splicePtList12 rSrc rTargetTk rExp rHead rTail rNil rTk rCell rFlag rT0)).Runs s2 s3 _ _ :=
    Routine.seq_runs rT0 rC1 rC2
  have hsz3 : s3.size = s.size + pPts.length + cPts.length := by
    unfold PointerMachine.Store.size
    rw [hs3Heap, rows_union_card hdis3, hcard3, hcard2, hheap]; dsimp only [cPts]; omega
  have hs3Nil : s3.reg rNil = .nil :=
    (hs3Keep rNil (Ne.symm hSZ) (Ne.symm hEZ) (Ne.symm hHZ) (Ne.symm hTZ) hZTk hZC hZFl hZ0).trans hs2aNil
  have hstep4 : ∃ s4 pt4 addrs4 w4,
      (Routine.branch (.equal rNextCh rNil) (Routine.skip R 12)
        (.seq rT0 ((ops [.read rNextCh 1 rSrc] : Script R 12).code rT0)
          (copyPtList12 rSrc rHead rTail rNil rTk rCell rFlag rT0))).Runs s3 s4 w4
        (s.size + pPts.length + cPts.length + nPts.length) ∧
      w4 ≤ 29 * nPts.length + 12 ∧
      s4.heap = pt4 ∪ frame ∧ pt4.Disjoint frame ∧
      PtListOwned12 tkAddr tag pt4 addrs4 (s4.reg rHead) (s4.reg rTail) (pPts ++ cPts ++ nPts) ∧
      (∀ reg : Fin R, reg ≠ rHead → reg ≠ rTail → reg ≠ rSrc → reg ≠ rTk →
        reg ≠ rCell → reg ≠ rFlag → reg ≠ rT0 → s4.reg reg = s3.reg reg) := by
    cases next? with
    | none =>
      have hn3 : s3.reg rNextCh = .nil :=
        (hs3Keep rNextCh hNS (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
          exact hdist.2.2.1.2.1) hNH hNT hNTk hNC hNFl hN0).trans
          ((hs2aKeep rNextCh hNS).trans ((hs2Keep rNextCh hNH hNT hNS hNTk hNC hNFl hN0).trans
            ((hs1Keep rNextCh hNH hNT).trans hnext)))
      have hbr : (Comparison.equal rNextCh rNil).target s3 = some true := by simp [Comparison.target, hn3, hs3Nil]
      have hrun := Routine.branch_runs
        (Q := .seq rT0 ((ops [.read rNextCh 1 rSrc] : Script R 12).code rT0)
          (copyPtList12 rSrc rHead rTail rNil rTk rCell rFlag rT0)) hbr (Routine.skip_runs s3)
      exact ⟨s3, pt3, addrs3, _, hrun.mono le_rfl (by rw [hsz3]; omega), by simp, hs3Heap, hdis3,
        by simpa [nPts] using hpt3, fun _ _ _ _ _ _ _ _ => rfl⟩
    | some b =>
      obtain ⟨hnPtr, rowB, ptHB, rdB, hrB1, hptB⟩ := hnext
      have hn3 : s3.reg rNextCh = .ptr b.addr :=
        (hs3Keep rNextCh hNS (by
          simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
          exact hdist.2.2.1.2.1) hNH hNT hNTk hNC hNFl hN0).trans
          ((hs2aKeep rNextCh hNS).trans ((hs2Keep rNextCh hNH hNT hNS hNTk hNC hNFl hN0).trans
            ((hs1Keep rNextCh hNH hNT).trans hnPtr)))
      have hbr : (Comparison.equal rNextCh rNil).target s3 = some false := by simp [Comparison.target, hn3, hs3Nil]
      have hnotB : b.addr ∉ pt3 := fun m => hdis3 b.addr m (Finmap.mem_of_lookup_eq_some rdB)
      have hlkB : s3.heap.lookup b.addr = some rowB := by rw [hs3Heap, Finmap.lookup_union_right hnotB, rdB]
      let s3a := s3.put rSrc ptHB
      have evB : (ops [.read rNextCh 1 rSrc] : Script R 12).exec s3 = some s3a := by
        simp [ops, Script.exec, Atom.exec, hn3, hlkB, hrB1, s3a]
      have rB := ((ops [.read rNextCh 1 rSrc] : Script R 12).sound rT0 evB).1
      have hcostB : (ops [.read rNextCh 1 rSrc] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
      have hs3aH : s3a.reg rHead = s3.reg rHead := Function.update_of_ne hHS ..
      have hs3aT : s3a.reg rTail = s3.reg rTail := Function.update_of_ne hTS ..
      obtain ⟨s4, pt4, addrs4, wCp, rCp, hwCp, hs4Heap, hdis4, _, hpt4, hs4Keep⟩ :=
        copyPtList12_runs hdistCp s3a hs3Heap hdis3
          (hs3aH.symm ▸ hs3aT.symm ▸ hpt3)
          (by simpa [s3a, Store.put] using hptB) ((Function.update_of_ne (Ne.symm hSZ) ..).trans hs3Nil)
      have hrun := Routine.branch_runs (P := Routine.skip R 12) hbr (Routine.seq_runs rT0 rB rCp)
      have hs3aSz : s3a.size = s3.size := rfl
      refine ⟨s4, pt4, addrs4, _,
        hrun.mono le_rfl (by rw [hs3aSz, hsz3]; simp [nPts]),
        by simp only [nPts, Option.toList_some, List.flatMap_cons, List.flatMap_nil, List.append_nil]; omega,
        hs4Heap, hdis4, by simpa [nPts, List.append_assoc] using hpt4,
        fun reg hH hT hS hTk hC hFl h0 => (hs4Keep reg hS hH hT hTk hC hFl h0).trans (Function.update_of_ne hS ..)⟩
  obtain ⟨s4, pt4, addrs4, w4, step4, hw4, hs4Heap, hdis4, hpt4, hs4Keep⟩ := hstep4
  have hfull : (buildFragment12 rPrevCh rCenterCh rNextCh rTargetTk rExp rHead rTail rSrc rNil rTk rCell rFlag rT0).Runs
      s s4 _ _ :=
    Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 (Routine.seq_runs rT0 step3 step4))
  have hs2aSz : s2a.size = s2.size := rfl
  refine ⟨s4, pt4, addrs4, _,
    hfull.mono le_rfl (by
      rw [hs2aSz, hsz2]; dsimp only [pPts, cPts, nPts]; simp only [List.length_append]; omega),
    by dsimp only [pPts, cPts, nPts] at hw2 hw4 ⊢; omega, hs4Heap, hdis4, hpt4, ?_⟩
  intro reg hE hH hT hS hTk hC hFl h0
  rw [hs4Keep reg hH hT hS hTk hC hFl h0, hs3Keep reg hS hE hH hT hTk hC hFl h0,
    hs2aKeep reg hS, hs2Keep reg hH hT hS hTk hC hFl h0, hs1Keep reg hH hT]

end PtBuilders

/-! ### 2. Forward-Order Chunk Packing (`packPtList12`) -/

section ChunkPacking

/-- 18-register injective bank for `packPtList12`. -/
structure PackRegs (R : ℕ) where
  reg : Fin 18 → Fin R
  inj : Function.Injective reg

namespace PackRegs
variable {R : ℕ} (g : PackRegs R)
def rSrc     : Fin R := g.reg 0
def rH       : Fin R := g.reg 1
def rTwoH    : Fin R := g.reg 2
def rDoneH   : Fin R := g.reg 3
def rDoneT   : Fin R := g.reg 4
def rPendH   : Fin R := g.reg 5
def rPendT   : Fin R := g.reg 6
def rPendCnt : Fin R := g.reg 7
def rNil     : Fin R := g.reg 8
def rTk      : Fin R := g.reg 9
def rCell    : Fin R := g.reg 10
def rFirstTk : Fin R := g.reg 11
def rLastTk  : Fin R := g.reg 12
def rKey     : Fin R := g.reg 13
def rWalk    : Fin R := g.reg 14
def rSteps   : Fin R := g.reg 15
def rFlag    : Fin R := g.reg 16
def rT0      : Fin R := g.reg 17

theorem ne {i j : Fin 18} (h : i ≠ j) : g.reg i ≠ g.reg j := fun eq => h (g.inj eq)
end PackRegs

/-- Allocate one chunk record for the non-empty owned point list `(rChPtH, rChPtT)`
and append it onto the tail of `(rDoneH, rDoneT)`. Reads `first`, `last`, and
`last.1` from `rChPtH[0]`, `rChPtT[0]`, and `rLastTk[0]` (inside `tickets`). -/
def allocChunk12 {R : ℕ}
    (rChPtH rChPtT rDoneH rDoneT rNil rCell rFirstTk rLastTk rKey rT0 : Fin R) : Routine R 12 :=
  let prep : Script R 12 := ops [.read rChPtH 0 rFirstTk, .read rChPtT 0 rLastTk, .read rLastTk 0 rKey]
  let fill : Script R 12 := ops [
    .write rCell 0 rKey, .write rCell 1 rChPtH,
    .write rCell 2 rFirstTk, .write rCell 3 rLastTk,
    .write rCell 4 rDoneT, .write rCell 5 rNil]
  .seq rT0 (prep.code rT0)
    (.seq rT0 (Barrier.allocReg rCell)
      (.seq rT0 (fill.code rT0)
        (appendTail12 rDoneH rDoneT rCell rNil rT0 5)))

theorem allocChunk12_runs {R : ℕ}
    {rChPtH rChPtT rDoneH rDoneT rNil rCell rFirstTk rLastTk rKey rT0 : Fin R}
    (hdist : [rChPtH, rChPtT, rDoneH, rDoneT, rNil, rCell, rFirstTk, rLastTk, rKey, rT0].Nodup)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chRows ptRows ptNew frame : Rows 12} {es : List ChunkEntry}
    {ptAddrs : List ℕ} {pts : List Point} (hne : pts ≠ [])
    (hheap : s.heap = chRows ∪ ptRows ∪ ptNew ∪ frame)
    (hdisCP : chRows.Disjoint ptRows) (hdisCN : chRows.Disjoint ptNew) (hdisPN : ptRows.Disjoint ptNew)
    (hdisCF : (chRows ∪ ptRows ∪ ptNew).Disjoint frame)
    (hdll : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil (s.reg rDoneH) (s.reg rDoneT) es)
    (hptNew : PtListOwned12 tkAddr tag ptNew ptAddrs (s.reg rChPtH) (s.reg rChPtT) pts)
    (htkLast : PointAt12 frame (tkAddr (tag (pts.getLast hne))) (Row.ofPoint tag (pts.getLast hne)))
    (hnil : s.reg rNil = .nil) :
    ∃ t chRows' cAddr,
      (allocChunk12 rChPtH rChPtT rDoneH rDoneT rNil rCell rFirstTk rLastTk rKey rT0).Runs s t 32 (s.size + 1) ∧
      cAddr ∉ s.heap.keys ∧
      t.heap = chRows' ∪ (ptRows ∪ ptNew) ∪ frame ∧
      chRows'.Disjoint (ptRows ∪ ptNew) ∧
      (chRows' ∪ (ptRows ∪ ptNew)).Disjoint frame ∧
      chRows'.keys.card = chRows.keys.card + 1 ∧
      ChunkDLL12 tkAddr tag chRows' (ptRows ∪ ptNew) .nil .nil (t.reg rDoneH) (t.reg rDoneT)
        (es ++ [⟨cAddr, pts, hne⟩]) ∧
      (∀ reg : Fin R, reg ≠ rDoneH → reg ≠ rDoneT → reg ≠ rCell → reg ≠ rFirstTk →
        reg ≠ rLastTk → reg ≠ rKey → reg ≠ rT0 → t.reg reg = s.reg reg) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hdist
  obtain ⟨⟨_, _, _, _, hPHC, hPHF, hPHL, hPHK, _⟩, ⟨_, _, _, hPTC, hPTF, hPTL, hPTK, _⟩,
    ⟨hDT, _, hDHC, hDHF, hDHL, hDHK, _⟩, ⟨_, hDTC, hDTF, hDTL, hDTK, _⟩,
    ⟨hZC, hZF, hZL, hZK, _⟩, ⟨hCF, hCL, hCK, _⟩, ⟨hFL, hFK, _⟩, ⟨hLK, _⟩, _, _⟩ := hdist
  -- Extract first and last point cells from `hptNew.ends`
  rcases hptNew.ends with ⟨_, habs, _⟩ |
    ⟨aF, pF, rF, aL, pL, rL, hheadP, htailP, hpF, hpL, rdF, rF0, rdL, rL0, _, _, _⟩
  · exact False.elim (hne habs)
  have hpFeq : pF = pts.head hne := by
    cases pts with
    | nil => exact False.elim (hne rfl)
    | cons x xs => simp at hpF; exact hpF.symm
  have hpLeq : pL = pts.getLast hne := by
    have h1 : pts.getLast? = some (pts.getLast hne) := List.getLast?_eq_some_getLast hne
    rw [hpL] at h1; exact Option.some.inj h1
  subst hpFeq; subst hpLeq
  have haFMemN : aF ∈ ptNew := Finmap.mem_of_lookup_eq_some rdF
  have haLMemN : aL ∈ ptNew := Finmap.mem_of_lookup_eq_some rdL
  have hnotCP_F : aF ∉ chRows ∪ ptRows := fun m => (Finmap.mem_union.mp m).elim (fun h => hdisCN aF h haFMemN) (fun h => hdisPN aF h haFMemN)
  have hnotCP_L : aL ∉ chRows ∪ ptRows := fun m => (Finmap.mem_union.mp m).elim (fun h => hdisCN aL h haLMemN) (fun h => hdisPN aL h haLMemN)
  have hlkFS : s.heap.lookup aF = some rF := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haFMemN)),
      Finmap.lookup_union_right hnotCP_F, rdF]
  have hlkLS : s.heap.lookup aL = some rL := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haLMemN)),
      Finmap.lookup_union_right hnotCP_L, rdL]
  obtain ⟨tkRow, rdTkF, htk0, _⟩ := htkLast
  have htkNotOwn : tkAddr (tag (pts.getLast hne)) ∉ chRows ∪ ptRows ∪ ptNew := fun m =>
    hdisCF _ m (Finmap.mem_of_lookup_eq_some rdTkF)
  have hlkTkS : s.heap.lookup (tkAddr (tag (pts.getLast hne))) = some tkRow := by
    rw [hheap, Finmap.lookup_union_right htkNotOwn, rdTkF]
  -- Step 1: prep reads
  let prepSc : Script R 12 := ops [.read rChPtH 0 rFirstTk, .read rChPtT 0 rLastTk, .read rLastTk 0 rKey]
  let s1 := ((s.put rFirstTk (.ptr (tkAddr (tag (pts.head hne))))).put rLastTk (.ptr (tkAddr (tag (pts.getLast hne))))).put
    rKey (.scalar (pts.getLast hne).1)
  have ev1 : prepSc.exec s = some s1 := by
    simp [prepSc, ops, Script.exec, Atom.exec, Store.put, hheadP, htailP, hlkFS, rF0,
      Function.update_of_ne hPTF, hlkLS, rL0, hlkTkS, htk0, Row.ofPoint, s1]
  have step1 := (prepSc.sound rT0 ev1).1
  have hcost1 : prepSc.cost ≤ 6 := by simp [prepSc, ops, Script.cost]
  -- Step 2: allocate chunk node `cAddr`
  let cAddr := s.heap.keys.sup Nat.succ
  have hcFresh : cAddr ∉ s.heap.keys := fresh_notMem s.heap
  have hcNotCh : cAddr ∉ chRows.keys := fun m => hcFresh (by
    rw [hheap, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ m)))
  have hcNotPt : cAddr ∉ ptRows.keys := fun m => hcFresh (by
    rw [hheap, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ m)))
  have hcNotNew : cAddr ∉ ptNew.keys := fun m => hcFresh (by
    rw [hheap, Finmap.keys_union, Finmap.keys_union]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have hcNotF : cAddr ∉ frame.keys := fun m => hcFresh (by
    rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ m)
  let s2 : PointerMachine.Store R 12 := ⟨Function.update s1.reg rCell (.ptr cAddr), s1.heap.insert cAddr (fun _ => .nil)⟩
  have step2 := Barrier.allocReg_runs s1 rCell
  -- Step 3: fill chunk record fields 0..5
  let rowC : Fin 12 → Word :=
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ => .nil) 0 (.scalar (pts.getLast hne).1)) 1 (s.reg rChPtH))
      2 (.ptr (tkAddr (tag (pts.head hne))))) 3 (.ptr (tkAddr (tag (pts.getLast hne)))))
      4 (s.reg rDoneT)) 5 .nil
  let s3 : PointerMachine.Store R 12 := ⟨s2.reg, s.heap.insert cAddr rowC⟩
  have hins3 : s2.heap.insert cAddr rowC = s.heap.insert cAddr rowC := by
    apply Finmap.ext_lookup; intro x; by_cases hx : x = cAddr
    · subst hx; simp
    · simp [s2, s1, Store.put, Finmap.lookup_insert_of_ne _ hx]
  have hs2Keep : ∀ reg : Fin R, reg ≠ rCell → reg ≠ rFirstTk → reg ≠ rLastTk → reg ≠ rKey →
      s2.reg reg = s.reg reg := fun reg hC hF hL hK => by
    simp [s2, s1, Store.put, Function.update_of_ne hC, Function.update_of_ne hK,
      Function.update_of_ne hL, Function.update_of_ne hF]
  have hs2C : s2.reg rCell = .ptr cAddr := Function.update_self ..
  have hs2K : s2.reg rKey = .scalar (pts.getLast hne).1 := by simp [s2, s1, Store.put, Function.update_of_ne (Ne.symm hCK)]
  have hs2L : s2.reg rLastTk = .ptr (tkAddr (tag (pts.getLast hne))) := by
    simp [s2, s1, Store.put, Function.update_of_ne (Ne.symm hCL), Function.update_of_ne hLK]
  have hs2F : s2.reg rFirstTk = .ptr (tkAddr (tag (pts.head hne))) := by
    simp [s2, s1, Store.put, Function.update_of_ne (Ne.symm hCF), Function.update_of_ne hFK, Function.update_of_ne hFL]
  have hs2PtH : s2.reg rChPtH = s.reg rChPtH := hs2Keep rChPtH hPHC hPHF hPHL hPHK
  have hs2DoneH : s2.reg rDoneH = s.reg rDoneH := hs2Keep rDoneH hDHC hDHF hDHL hDHK
  have hs2DoneT : s2.reg rDoneT = s.reg rDoneT := hs2Keep rDoneT hDTC hDTF hDTL hDTK
  have hs2Nil : s2.reg rNil = .nil := (hs2Keep rNil hZC hZF hZL hZK).trans hnil
  have hs2Lk : s2.heap.lookup cAddr = some (fun _ => .nil) := Finmap.lookup_insert _
  let fillSc : Script R 12 := ops [
    .write rCell 0 rKey, .write rCell 1 rChPtH,
    .write rCell 2 rFirstTk, .write rCell 3 rLastTk,
    .write rCell 4 rDoneT, .write rCell 5 rNil]
  have ev3 : fillSc.exec s2 = some s3 := by
    simp [fillSc, ops, Script.exec, Atom.exec, hs2C, hs2K, hs2PtH, hs2F, hs2L, hs2DoneT, hs2Nil, hs2Lk, hins3, rowC, s3]
  have step3 := (fillSc.sound rT0 ev3).1
  have hcost3 : fillSc.cost ≤ 12 := by simp [fillSc, ops, Script.cost]
  let eNew : ChunkEntry := ⟨cAddr, pts, hne⟩
  have hnode : ChunkNode12 tkAddr tag ptNew rowC (s.reg rDoneT) .nil eNew := by
    refine ⟨by simp [rowC, eNew, ChunkEntry.key, ChunkEntry.last],
      ⟨s.reg rChPtH, s.reg rChPtT, ptAddrs, by simp [rowC], hptNew⟩,
      by simp [rowC, eNew, ChunkEntry.first], by simp [rowC, eNew, ChunkEntry.last],
      by simp [rowC], by simp [rowC], fun j => ?_⟩
    have h0 : Fin.natAdd 6 j ≠ (0 : Fin 12) := by intro e; have := congrArg Fin.val e; simp at this
    have h1 : Fin.natAdd 6 j ≠ (1 : Fin 12) := by intro e; have := congrArg Fin.val e; simp at this
    have h2 : Fin.natAdd 6 j ≠ (2 : Fin 12) := by intro e; have := congrArg Fin.val e; simp at this
    have h3 : Fin.natAdd 6 j ≠ (3 : Fin 12) := by intro e; have := congrArg Fin.val e; simp at this
    have h4 : Fin.natAdd 6 j ≠ (4 : Fin 12) := by intro e; have := congrArg Fin.val e; simp at this
    have h5 : Fin.natAdd 6 j ≠ (5 : Fin 12) := by intro e; have := congrArg Fin.val e; simp at this
    dsimp only [rowC]
    rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3,
      Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h0]
  have hs1Sz : s1.size = s.size := rfl
  have hsz2 : s2.size = s.size + 1 := by
    change (s.heap.insert cAddr (fun _ => .nil)).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert cAddr (fun _ => .nil)).keys = insert cAddr s.heap.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hcFresh]
  have hsz3 : s3.size = s.size + 1 := by
    change (s.heap.insert cAddr rowC).keys.card = s.heap.keys.card + 1
    have hk : (s.heap.insert cAddr rowC).keys = insert cAddr s.heap.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hcFresh]
  have hdisC2_PN : (chRows.insert cAddr rowC).Disjoint (ptRows ∪ ptNew) :=
    rows_disjoint_insert_left (rows_disjoint_union_right.mpr ⟨hdisCP, hdisCN⟩)
      (fun m => (Finmap.mem_union.mp m).elim (fun h => hcNotPt (Finmap.mem_keys.mpr h)) (fun h => hcNotNew (Finmap.mem_keys.mpr h)))
  have hdisC2_F : (chRows.insert cAddr rowC ∪ (ptRows ∪ ptNew)).Disjoint frame := by
    refine rows_disjoint_union_left.mpr ⟨rows_disjoint_insert_left ?_ (fun m => hcNotF (Finmap.mem_keys.mpr m)), ?_⟩
    · exact fun i h1 h2 => hdisCF i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2
    · exact rows_disjoint_union_left.mpr
        ⟨fun i h1 h2 => hdisCF i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2,
         fun i h1 h2 => hdisCF i (Finmap.mem_union.mpr (.inr h1)) h2⟩
  have hs3Heap : s3.heap = chRows.insert cAddr rowC ∪ (ptRows ∪ ptNew) ∪ frame := by
    change s.heap.insert cAddr rowC = _
    rw [hheap, rows_union_assoc chRows ptRows ptNew,
      rows_insert_union (fun m => hcNotF (Finmap.mem_keys.mpr m)),
      rows_insert_union (fun m => (Finmap.mem_union.mp m).elim (fun h => hcNotPt (Finmap.mem_keys.mpr h)) (fun h => hcNotNew (Finmap.mem_keys.mpr h)))]
  have hcardC2 : (chRows.insert cAddr rowC).keys.card = chRows.keys.card + 1 := by
    have hk : (chRows.insert cAddr rowC).keys = insert cAddr chRows.keys := by ext x; simp [Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem hcNotCh]
  -- Step 4: append onto `(rDoneH, rDoneT)` via field 5
  cases htw : s.reg rDoneT with
  | nil =>
    have hdll' : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil (s.reg rDoneH) .nil es := htw ▸ hdll
    obtain ⟨rfl, rfl, rfl, _, _, hnew⟩ := hdll'.snoc hcNotCh hdisPN (htw ▸ hnode)
    have step4 := appendTail12_runs_nil rDoneH rDoneT rCell rNil rT0 hDT hDHC hDTC 5 s3 (hs2DoneT.trans htw) hs2Nil hs2C
    have hfull : (allocChunk12 rChPtH rChPtT rDoneH rDoneT rNil rCell rFirstTk rLastTk rKey rT0).Runs s _ _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 (Routine.seq_runs rT0 step3 step4))
    have hsing : (∅ : Rows 12).insert cAddr rowC = Finmap.singleton cAddr rowC := by
      apply Finmap.ext_lookup; intro i; by_cases hi : i = cAddr
      · subst hi; simp
      · rw [Finmap.lookup_insert_of_ne _ hi, rows_singleton_lookup_ne hi, Finmap.lookup_empty]
    refine ⟨_, Finmap.singleton cAddr rowC, cAddr,
      hfull.mono (by omega) (by rw [hs1Sz, hsz2, hsz3]; omega), hcFresh,
      hsing ▸ hs3Heap, hsing ▸ hdisC2_PN, hsing ▸ hdisC2_F, hsing ▸ hcardC2,
      by simpa [Store.put, Function.update_of_ne hDT] using hnew,
      fun reg hDH hDT' hC hF hL hK _ => by
        simp only [Store.put, Function.update_of_ne hDT', Function.update_of_ne hDH]; exact hs2Keep reg hC hF hL hK⟩
  | scalar x =>
    have hdll' : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil (s.reg rDoneH) (.scalar x) es := htw ▸ hdll
    have hbad := hdll'.snoc hcNotCh hdisPN (htw ▸ hnode)
    exact False.elim (by cases hbad.2.2.2.2.1)
  | ptr tPtr =>
    have hdll' : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil (s.reg rDoneH) (.ptr tPtr) es := htw ▸ hdll
    obtain ⟨tRow, rdT, hnew⟩ := hdll'.snoc hcNotCh hdisPN (htw ▸ hnode)
    have hneTC : tPtr ≠ cAddr := fun eq => hcNotCh (eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rdT))
    have htMem2 : tPtr ∈ chRows.insert cAddr rowC := Finmap.mem_insert.mpr (.inr (Finmap.mem_of_lookup_eq_some rdT))
    have htNotPN : tPtr ∉ ptRows ∪ ptNew := fun m => hdisC2_PN tPtr htMem2 m
    have htNotF : tPtr ∉ frame := fun m => hdisC2_F tPtr (Finmap.mem_union.mpr (.inl htMem2)) m
    have hrdS3 : s3.heap.lookup tPtr = some tRow := by
      rw [hs3Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl htMem2)),
        Finmap.lookup_union_left htMem2, Finmap.lookup_insert_of_ne _ hneTC, rdT]
    have step4 := appendTail12_runs_ptr rDoneH rDoneT rCell rNil rT0 hDTC 5 s3 (hs2DoneT.trans htw) hs2Nil hs2C hrdS3
    have hfull : (allocChunk12 rChPtH rChPtT rDoneH rDoneT rNil rCell rFirstTk rLastTk rKey rT0).Runs s _ _ _ :=
      Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 (Routine.seq_runs rT0 step3 step4))
    let ch3 := (chRows.insert cAddr rowC).insert tPtr (Function.update tRow 5 (.ptr cAddr))
    have hcard3 : ch3.keys.card = chRows.keys.card + 1 := by
      have hk : ch3.keys = (chRows.insert cAddr rowC).keys := by
        ext x; simp [ch3, Finmap.mem_keys]; intro eq; subst eq; exact Finmap.mem_insert.mp htMem2
      rw [hk, hcardC2]
    refine ⟨_, ch3, cAddr, hfull.mono (by omega) (by rw [hs1Sz, hsz2, hsz3]; omega), hcFresh,
      ?_, rows_disjoint_insert_left hdisC2_PN htNotPN,
      rows_disjoint_union_left.mpr ⟨rows_disjoint_insert_left (fun i h1 h2 => hdisC2_F i (Finmap.mem_union.mpr (.inl h1)) h2) htNotF,
        fun i h1 h2 => hdisC2_F i (Finmap.mem_union.mpr (.inr h1)) h2⟩,
      hcard3, by simpa [s3, Function.update_of_ne hDT, hs2DoneH] using hnew,
      fun reg _ hDT' hC hF hL hK _ => (Function.update_of_ne hDT' ..).trans (hs2Keep reg hC hF hL hK)⟩
    change s3.heap.insert tPtr _ = _
    rw [hs3Heap, rows_insert_union htNotF, rows_insert_union htNotPN]

/-- One step of `walkPtList12`: `rWalk := rWalk[1]`, `rSteps := rSteps - 1`, refresh `rFlag := (rSteps == 0)`. -/
def walkStep12 {R : ℕ} (rWalk rSteps rFlag rT0 : Fin R) : Routine R 12 :=
  let stepSc : Script R 12 := ops [
    .read rWalk 1 rWalk,
    .assignment (.constant 1 rT0),
    .assignment (.arithmetic .sub rSteps rT0 rSteps),
    .assignment (.constant 0 rT0)]
  .seq rT0 (stepSc.code rT0) (setEqFlag12 rSteps rT0 rFlag rT0)

/-- Walk `k` steps along field `1` starting from `rWalk = Arena.front addrs .nil` (`k < addrs.length`),
leaving `rWalk = .ptr aMid` where `addrs[k]? = some aMid`. Zero heap change. -/
def walkPtList12 {R : ℕ} (rWalk rSteps rNil rFlag rT0 : Fin R) : Routine R 12 :=
  .seq rT0 ((ops [.assignment (.constant 0 rT0)] : Script R 12).code rT0)
    (.seq rT0 (setEqFlag12 rSteps rT0 rFlag rT0)
      (.repeatWhile (.equal rFlag rNil) rT0 (walkStep12 rWalk rSteps rFlag rT0)))

private theorem walkPtLoop_runs {R : ℕ} {rWalk rSteps rNil rFlag rT0 : Fin R}
    (hdist : [rWalk, rSteps, rNil, rFlag, rT0].Nodup)
    (k : ℕ) :
    ∀ (addrs : List ℕ) (s : PointerMachine.Store R 12),
      k < addrs.length →
      Arena.SpineAt 1 s.heap addrs →
      s.reg rWalk = Arena.front addrs .nil →
      s.reg rSteps = .scalar (k : ℝ) →
      s.reg rNil = .nil →
      s.reg rFlag = (if k = 0 then .scalar 1 else .nil) →
      ∃ u work,
        (Routine.repeatWhile (.equal rFlag rNil) rT0 (walkStep12 rWalk rSteps rFlag rT0)).Runs s u work s.size ∧
        work ≤ 16 * k + 2 ∧
        u.heap = s.heap ∧
        (∃ aMid, addrs[k]? = some aMid ∧ u.reg rWalk = .ptr aMid) ∧
        (∀ reg : Fin R, reg ≠ rWalk → reg ≠ rSteps → reg ≠ rFlag → reg ≠ rT0 → u.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨hWS, hWZ, hWFl, hW0⟩, ⟨hSZ, hSFl, hS0⟩, ⟨hZFl, hZ0⟩, hFl0, _⟩ := hd
  induction k with
  | zero =>
    intro addrs s hlt _ hwk _ hnil hflag
    cases addrs with
    | nil => simp at hlt
    | cons a rest =>
      have hfl1 : s.reg rFlag = .scalar 1 := by simp [hflag]
      have hbr : (Comparison.equal rFlag rNil).target s = some false := by
        simp [Comparison.target, hfl1, hnil]
      exact ⟨s, 1, Routine.while_done hbr, by simp, rfl, ⟨a, rfl, hwk⟩, fun _ _ _ _ _ => rfl⟩
  | succ k ih =>
    intro addrs s hlt hsp hwk hst hnil hflag
    cases addrs with
    | nil => simp at hlt
    | cons a rest =>
      obtain ⟨⟨row, rd, hlink⟩, hspR⟩ := hsp
      have hfl0 : s.reg rFlag = .nil := by simp [hflag]
      have hbrLoop : (Comparison.equal rFlag rNil).target s = some true := by
        simp [Comparison.target, hfl0, hnil]
      let stepSc : Script R 12 := ops [
        .read rWalk 1 rWalk,
        .assignment (.constant 1 rT0),
        .assignment (.arithmetic .sub rSteps rT0 rSteps),
        .assignment (.constant 0 rT0)]
      let s1 : PointerMachine.Store R 12 :=
        (((s.put rWalk (Arena.front rest .nil)).put rT0 (.scalar 1)).put rSteps (.scalar (k : ℝ))).put rT0 (.scalar 0)
      have ev1 : stepSc.exec s = some s1 := by
        have hwkPtr : s.reg rWalk = .ptr a := hwk
        simp [stepSc, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
          hwkPtr, rd, hlink, Function.update_of_ne (Ne.symm hWS), Function.update_of_ne hS0, hst, s1]
      have step1 := (stepSc.sound rT0 ev1).1
      have hcost1 : stepSc.cost ≤ 8 := by simp [stepSc, ops, Script.cost]
      let s2 := s1.put rFlag (if s1.reg rSteps = s1.reg rT0 then .scalar 1 else .nil)
      have step2 := setEqFlag12_runs rSteps rT0 rFlag rT0 s1
      have hbody : (walkStep12 rWalk rSteps rFlag rT0).Runs s s2 _ _ :=
        Routine.seq_runs rT0 step1 step2
      have hs1St : s1.reg rSteps = .scalar (k : ℝ) := by simp [s1, Store.put, Function.update_of_ne hS0]
      have hs10 : s1.reg rT0 = .scalar 0 := Function.update_self ..
      have hs2Keep : ∀ reg : Fin R, reg ≠ rWalk → reg ≠ rSteps → reg ≠ rFlag → reg ≠ rT0 → s2.reg reg = s.reg reg := by
        intro reg hW hS hFl h0
        simp [s2, s1, Store.put, Function.update_of_ne hFl, Function.update_of_ne h0,
          Function.update_of_ne hS, Function.update_of_ne hW]
      have hs2Wk : s2.reg rWalk = Arena.front rest .nil := by
        simp [s2, s1, Store.put, Function.update_of_ne hWFl, Function.update_of_ne hW0, Function.update_of_ne hWS]
      have hs2St : s2.reg rSteps = .scalar (k : ℝ) := (Function.update_of_ne hSFl ..).trans hs1St
      have hs2Nil : s2.reg rNil = .nil := (hs2Keep rNil (Ne.symm hWZ) (Ne.symm hSZ) hZFl hZ0).trans hnil
      have hs2Flag : s2.reg rFlag = if k = 0 then .scalar 1 else .nil := by
        simp only [s2, Store.put, Function.update_self, hs1St, hs10, Word.scalar.injEq, Nat.cast_eq_zero]
      have hltR : k < rest.length := by simp at hlt; omega
      obtain ⟨u, wT, hrunT, hwT, huHeap, ⟨aMid, hmid, huWk⟩, huKeep⟩ :=
        ih rest s2 hltR hspR hs2Wk hs2St hs2Nil hs2Flag
      have hbody' : (walkStep12 rWalk rSteps rFlag rT0).Runs s s2 12 s.size :=
        hbody.mono (by omega) (by change max s.size s.size ≤ s.size; omega)
      have hloop := Routine.while_step hbrLoop hbody' hrunT
      exact ⟨u, _, hloop.mono le_rfl (by change max (max s.size s.size) (max s.size s.size) ≤ s.size; omega),
        by omega, huHeap, ⟨aMid, hmid, huWk⟩,
        fun reg hW hS hFl h0 => (huKeep reg hW hS hFl h0).trans (hs2Keep reg hW hS hFl h0)⟩

theorem walkPtList12_runs {R : ℕ} {rWalk rSteps rNil rFlag rT0 : Fin R}
    (hdist : [rWalk, rSteps, rNil, rFlag, rT0].Nodup)
    (k : ℕ) {addrs : List ℕ} (s : PointerMachine.Store R 12)
    (hlt : k < addrs.length) (hsp : Arena.SpineAt 1 s.heap addrs)
    (hwk : s.reg rWalk = Arena.front addrs .nil)
    (hst : s.reg rSteps = .scalar (k : ℝ)) (hnil : s.reg rNil = .nil) :
    ∃ u work,
      (walkPtList12 rWalk rSteps rNil rFlag rT0).Runs s u work s.size ∧
      work ≤ 16 * k + 10 ∧
      u.heap = s.heap ∧
      (∃ aMid, addrs[k]? = some aMid ∧ u.reg rWalk = .ptr aMid) ∧
      (∀ reg : Fin R, reg ≠ rWalk → reg ≠ rSteps → reg ≠ rFlag → reg ≠ rT0 → u.reg reg = s.reg reg) := by
  have hd := hdist
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨_, _, hWFl, hW0⟩, ⟨_, hSFl, hS0⟩, ⟨hZFl, hZ0⟩, _, _⟩ := hd
  let s1 := s.put rT0 (.scalar 0)
  have ev1 : (ops [.assignment (.constant 0 rT0)] : Script R 12).exec s = some s1 := rfl
  have step1 := ((ops [.assignment (.constant 0 rT0)] : Script R 12).sound rT0 ev1).1
  have hcost1 : (ops [.assignment (.constant 0 rT0)] : Script R 12).cost ≤ 2 := by simp [ops, Script.cost]
  let s2 := s1.put rFlag (if s1.reg rSteps = s1.reg rT0 then .scalar 1 else .nil)
  have step2 := setEqFlag12_runs rSteps rT0 rFlag rT0 s1
  have hs1St : s1.reg rSteps = .scalar (k : ℝ) := (Function.update_of_ne hS0 ..).trans hst
  have hs10 : s1.reg rT0 = .scalar 0 := Function.update_self ..
  have hs2Keep : ∀ reg : Fin R, reg ≠ rFlag → reg ≠ rT0 → s2.reg reg = s.reg reg := fun reg hFl h0 =>
    (Function.update_of_ne hFl ..).trans (Function.update_of_ne h0 ..)
  have hs2Flag : s2.reg rFlag = if k = 0 then .scalar 1 else .nil := by
    simp only [s2, Store.put, Function.update_self, hs1St, hs10, Word.scalar.injEq, Nat.cast_eq_zero]
  obtain ⟨u, wL, hrunL, hwL, huHeap, hmid, huKeep⟩ :=
    walkPtLoop_runs hdist k addrs s2 hlt hsp ((hs2Keep rWalk hWFl hW0).trans hwk)
      ((hs2Keep rSteps hSFl hS0).trans hst) ((hs2Keep rNil hZFl hZ0).trans hnil) hs2Flag
  have hfull : (walkPtList12 rWalk rSteps rNil rFlag rT0).Runs s u _ _ :=
    Routine.seq_runs rT0 step1 (Routine.seq_runs rT0 step2 hrunL)
  exact ⟨u, _, hfull.mono le_rfl (by change max s.size (max s.size s.size) ≤ s.size; omega),
    by omega, huHeap, hmid,
    fun reg hW hS hFl h0 => (huKeep reg hW hS hFl h0).trans (hs2Keep reg hFl h0)⟩

/-- Split a full pending `PtListOwned12` of length `2 * h` (`h ≥ 1`):
walk `h - 1` steps to `aMid`, sever `aMid[1] := .nil`, emit the first `h` points
as a new chunk on `(rDoneH, rDoneT)`, and keep the remaining `h` points in `(rPendH, rPendT)`. -/
def splitPending12 {R : ℕ} (g : PackRegs R) : Routine R 12 :=
  let prep : Script R 12 := ops [
    .assignment (.copy g.rPendH g.rWalk),
    .assignment (.constant 1 g.rT0),
    .assignment (.arithmetic .sub g.rH g.rT0 g.rSteps)]
  let cut : Script R 12 := ops [
    .read g.rWalk 1 g.rSteps,
    .write g.rWalk 1 g.rNil]
  let post : Script R 12 := ops [
    .assignment (.copy g.rSteps g.rPendH),
    .assignment (.copy g.rH g.rPendCnt)]
  .seq g.rT0 (prep.code g.rT0)
    (.seq g.rT0 (walkPtList12 g.rWalk g.rSteps g.rNil g.rFlag g.rT0)
      (.seq g.rT0 (cut.code g.rT0)
        (.seq g.rT0 (allocChunk12 g.rPendH g.rWalk g.rDoneH g.rDoneT g.rNil g.rCell g.rFirstTk g.rLastTk g.rKey g.rT0)
          (post.code g.rT0))))

theorem splitPending12_runs {R : ℕ} (g : PackRegs R)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chRows ptRows pendRows frame : Rows 12} {es : List ChunkEntry}
    {pendAddrs : List ℕ} {pendPts : List Point} {h : ℕ} (hpos : 0 < h)
    (hlen : pendPts.length = 2 * h)
    (hheap : s.heap = chRows ∪ ptRows ∪ pendRows ∪ frame)
    (hdisCP : chRows.Disjoint ptRows) (hdisCN : chRows.Disjoint pendRows) (hdisPN : ptRows.Disjoint pendRows)
    (hdisCF : (chRows ∪ ptRows ∪ pendRows).Disjoint frame)
    (hdll : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil (s.reg g.rDoneH) (s.reg g.rDoneT) es)
    (hpend : PtListOwned12 tkAddr tag pendRows pendAddrs (s.reg g.rPendH) (s.reg g.rPendT) pendPts)
    (htkAll : ∀ p ∈ pendPts, PointAt12 frame (tkAddr (tag p)) (Row.ofPoint tag p))
    (hHreg : s.reg g.rH = .scalar (h : ℝ)) (hnil : s.reg g.rNil = .nil) :
    have hne : pendPts.take h ≠ [] := fun e => by have := congrArg List.length e; simp [hlen] at this; omega
    ∃ t chRows' ptRows' pendRows' pendAddrs' cAddr work,
      (splitPending12 g).Runs s t work (s.size + 1) ∧
      work ≤ 16 * h + 66 ∧
      t.heap = chRows' ∪ ptRows' ∪ pendRows' ∪ frame ∧
      chRows'.Disjoint ptRows' ∧ chRows'.Disjoint pendRows' ∧ ptRows'.Disjoint pendRows' ∧
      (chRows' ∪ ptRows' ∪ pendRows').Disjoint frame ∧
      chRows'.keys.card = chRows.keys.card + 1 ∧
      ptRows'.keys.card + pendRows'.keys.card = ptRows.keys.card + pendRows.keys.card ∧
      ChunkDLL12 tkAddr tag chRows' ptRows' .nil .nil (t.reg g.rDoneH) (t.reg g.rDoneT)
        (es ++ [⟨cAddr, pendPts.take h, hne⟩]) ∧
      PtListOwned12 tkAddr tag pendRows' pendAddrs' (t.reg g.rPendH) (t.reg g.rPendT) (pendPts.drop h) ∧
      t.reg g.rPendCnt = .scalar (h : ℝ) ∧
      (∀ reg : Fin R, (∀ i ∈ ([3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17] : List (Fin 18)), reg ≠ g.reg i) →
        t.reg reg = s.reg reg) := by
  intro hne
  have hsubEq : (h : ℝ) - 1 = ((h - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hpos]; simp
  let prepSc : Script R 12 := ops [
    .assignment (.copy g.rPendH g.rWalk),
    .assignment (.constant 1 g.rT0),
    .assignment (.arithmetic .sub g.rH g.rT0 g.rSteps)]
  let s1 := ((s.put g.rWalk (s.reg g.rPendH)).put g.rT0 (.scalar 1)).put g.rSteps (.scalar ((h - 1 : ℕ) : ℝ))
  have ev1 : prepSc.exec s = some s1 := by
    have h1 : Function.update (Function.update s.reg g.rWalk (s.reg g.rPendH)) g.rT0 (.scalar 1) g.rH = .scalar (h : ℝ) := by
      simp only [PackRegs.rH, PackRegs.rT0, PackRegs.rWalk,
        Function.update_of_ne (g.ne (by decide : (1 : Fin 18) ≠ 17)),
        Function.update_of_ne (g.ne (by decide : (1 : Fin 18) ≠ 14))]
      exact hHreg
    simp only [prepSc, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, Option.bind_some,
      Function.update_self, h1, Arithmetic.eval, hsubEq]
    rfl
  have step1 := (prepSc.sound g.rT0 ev1).1
  have hcost1 : prepSc.cost ≤ 6 := by simp [prepSc, ops, Script.cost]
  obtain ⟨_, _, hlenA⟩ := hpend.keys_eq
  obtain ⟨hspPend, hfrontPend⟩ := hpend.arenaSpine
  have hspS1 : Arena.SpineAt 1 s1.heap pendAddrs := by
    refine spineAt_mono hspPend fun i hi => ?_
    have hmN : i ∈ pendRows := Finmap.mem_keys.mp (hpend.keys_eq.1.symm ▸ List.mem_toFinset.mpr hi)
    have hnotCP : i ∉ chRows ∪ ptRows := fun m => (Finmap.mem_union.mp m).elim (fun h => hdisCN i h hmN) (fun h => hdisPN i h hmN)
    change s.heap.lookup i = pendRows.lookup i
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hmN)), Finmap.lookup_union_right hnotCP]
  have hdistWk : [g.rWalk, g.rSteps, g.rNil, g.rFlag, g.rT0].Nodup := by
    simp [List.nodup_cons, PackRegs.rWalk, PackRegs.rSteps, PackRegs.rNil, PackRegs.rFlag, PackRegs.rT0,
      g.ne (by decide : (14 : Fin 18) ≠ 15), g.ne (by decide : (14 : Fin 18) ≠ 8),
      g.ne (by decide : (14 : Fin 18) ≠ 16), g.ne (by decide : (14 : Fin 18) ≠ 17),
      g.ne (by decide : (15 : Fin 18) ≠ 8), g.ne (by decide : (15 : Fin 18) ≠ 16),
      g.ne (by decide : (15 : Fin 18) ≠ 17), g.ne (by decide : (8 : Fin 18) ≠ 16),
      g.ne (by decide : (8 : Fin 18) ≠ 17), g.ne (by decide : (16 : Fin 18) ≠ 17)]
  have hs1Wk : s1.reg g.rWalk = Arena.front pendAddrs .nil := by
    simp [s1, Store.put, PackRegs.rWalk, PackRegs.rSteps, PackRegs.rT0,
      Function.update_of_ne (g.ne (by decide : (14 : Fin 18) ≠ 15)),
      Function.update_of_ne (g.ne (by decide : (14 : Fin 18) ≠ 17)), hfrontPend]
  have hs1St : s1.reg g.rSteps = .scalar ((h - 1 : ℕ) : ℝ) := Function.update_self ..
  have hs1Nil : s1.reg g.rNil = .nil := by
    simp only [s1, Store.put, PackRegs.rWalk, PackRegs.rSteps, PackRegs.rT0, PackRegs.rNil,
      Function.update_of_ne (g.ne (by decide : (8 : Fin 18) ≠ 15)),
      Function.update_of_ne (g.ne (by decide : (8 : Fin 18) ≠ 17)),
      Function.update_of_ne (g.ne (by decide : (8 : Fin 18) ≠ 14))]
    exact hnil
  obtain ⟨s2, wWk, step2, hwWk, hs2HeapEq, ⟨aMid, haMid, hs2Wk⟩, hs2Keep⟩ :=
    walkPtList12_runs hdistWk (h - 1) s1 (by omega) hspS1 hs1Wk hs1St hs1Nil
  obtain ⟨aMid', rMid, aNext, ptL, ptR, haMid', haNext, hrdMid, hrMid1, hpartPend, hdisLR, hptL, hptR⟩ :=
    hpend.split_at (h - 1) (by omega)
  obtain rfl : aMid = aMid' := Option.some.inj (haMid.symm.trans haMid')
  rename_i aMid
  have htakeEq : h - 1 + 1 = h := by omega
  rw [htakeEq] at hptL hptR
  have haMidMemN : aMid ∈ pendRows := Finmap.mem_of_lookup_eq_some hrdMid
  have haMidNotCP : aMid ∉ chRows ∪ ptRows := fun m =>
    (Finmap.mem_union.mp m).elim (fun h => hdisCN aMid h haMidMemN) (fun h => hdisPN aMid h haMidMemN)
  have haMidNotF : aMid ∉ frame := fun m => hdisCF aMid (Finmap.mem_union.mpr (.inr haMidMemN)) m
  have hlkMidS2 : s2.heap.lookup aMid = some rMid := by
    rw [hs2HeapEq]; change s.heap.lookup aMid = some rMid
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr haMidMemN)),
      Finmap.lookup_union_right haMidNotCP, hrdMid]
  have hs2Nil : s2.reg g.rNil = .nil :=
    (hs2Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hs1Nil
  let cutSc : Script R 12 := ops [.read g.rWalk 1 g.rSteps, .write g.rWalk 1 g.rNil]
  let s3 : PointerMachine.Store R 12 := ⟨Function.update s2.reg g.rSteps (.ptr aNext), s2.heap.insert aMid (Function.update rMid 1 .nil)⟩
  have ev3 : cutSc.exec s2 = some s3 := by
    have h1 : Function.update s2.reg g.rSteps (.ptr aNext) g.rWalk = .ptr aMid :=
      (Function.update_of_ne (g.ne (by decide : (14 : Fin 18) ≠ 15)) ..).trans hs2Wk
    have h2 : Function.update s2.reg g.rSteps (.ptr aNext) g.rNil = .nil :=
      (Function.update_of_ne (g.ne (by decide : (8 : Fin 18) ≠ 15)) ..).trans hs2Nil
    simp [cutSc, ops, Script.exec, Atom.exec, Store.put, hs2Wk, hlkMidS2, hrMid1, h1, h2, s3]
  have step3 := (cutSc.sound g.rT0 ev3).1
  have hcost3 : cutSc.cost ≤ 4 := by simp [cutSc, ops, Script.cost]
  -- Partition `s3.heap = chRows ∪ ptRows ∪ ptL ∪ (ptR ∪ frame)` for `allocChunk12`
  have hpendSubKeys : ∀ {x}, x ∈ ptL ∪ ptR ↔ x ∈ pendRows := fun {x} => by
    have : (ptL ∪ ptR).keys = pendRows.keys := by
      rw [← hpartPend]; ext i; simp [Finmap.mem_keys]; intro eq; subst eq; exact haMidMemN
    rw [← Finmap.mem_keys, ← Finmap.mem_keys, this]
  have hdisCL : chRows.Disjoint ptL := fun i h1 h2 => hdisCN i h1 (hpendSubKeys.mp (Finmap.mem_union.mpr (.inl h2)))
  have hdisCR : chRows.Disjoint ptR := fun i h1 h2 => hdisCN i h1 (hpendSubKeys.mp (Finmap.mem_union.mpr (.inr h2)))
  have hdisPL : ptRows.Disjoint ptL := fun i h1 h2 => hdisPN i h1 (hpendSubKeys.mp (Finmap.mem_union.mpr (.inl h2)))
  have hdisPR : ptRows.Disjoint ptR := fun i h1 h2 => hdisPN i h1 (hpendSubKeys.mp (Finmap.mem_union.mpr (.inr h2)))
  have hdisLF : ptL.Disjoint frame := fun i h1 h2 => hdisCF i (Finmap.mem_union.mpr (.inr (hpendSubKeys.mp (Finmap.mem_union.mpr (.inl h1))))) h2
  have hdisRF : ptR.Disjoint frame := fun i h1 h2 => hdisCF i (Finmap.mem_union.mpr (.inr (hpendSubKeys.mp (Finmap.mem_union.mpr (.inr h1))))) h2
  have hdisCPL_RF : (chRows ∪ ptRows ∪ ptL).Disjoint (ptR ∪ frame) :=
    rows_disjoint_union_right.mpr
      ⟨rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr ⟨hdisCR, hdisPR⟩, hdisLR⟩,
       rows_disjoint_union_left.mpr ⟨rows_disjoint_union_left.mpr
         ⟨fun i h1 h2 => hdisCF i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2,
          fun i h1 h2 => hdisCF i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2⟩, hdisLF⟩⟩
  have hs3Heap : s3.heap = chRows ∪ ptRows ∪ ptL ∪ (ptR ∪ frame) := by
    change s2.heap.insert aMid (Function.update rMid 1 .nil) = _
    rw [hs2HeapEq]; change s.heap.insert aMid (Function.update rMid 1 .nil) = _
    rw [hheap, rows_insert_union haMidNotF]
    have hinsR : (chRows ∪ ptRows ∪ pendRows).insert aMid (Function.update rMid 1 .nil) =
        chRows ∪ ptRows ∪ (ptL ∪ ptR) := by
      rw [← hpartPend]
      apply Finmap.ext_lookup; intro i
      by_cases hi : i = aMid
      · subst hi; rw [Finmap.lookup_insert, Finmap.lookup_union_right haMidNotCP, Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ hi]
        by_cases hcp : i ∈ chRows ∪ ptRows
        · rw [Finmap.lookup_union_left hcp, Finmap.lookup_union_left hcp]
        · rw [Finmap.lookup_union_right hcp, Finmap.lookup_union_right hcp, Finmap.lookup_insert_of_ne _ hi]
    rw [hinsR, ← rows_union_assoc (chRows ∪ ptRows) ptL ptR, rows_union_assoc (chRows ∪ ptRows ∪ ptL) ptR frame]
  have hsz3 : s3.size = s.size := by
    change (s2.heap.insert aMid (Function.update rMid 1 .nil)).keys.card = s.heap.keys.card
    have hk : (s2.heap.insert aMid (Function.update rMid 1 .nil)).keys = s2.heap.keys := by
      ext x; simp [Finmap.mem_keys]; intro eq; subst eq; exact Finmap.mem_of_lookup_eq_some hlkMidS2
    rw [hk, hs2HeapEq]; rfl
  have hdistAl : [g.rPendH, g.rWalk, g.rDoneH, g.rDoneT, g.rNil, g.rCell, g.rFirstTk, g.rLastTk, g.rKey, g.rT0].Nodup := by
    refine List.Nodup.map g.inj (by decide : ([5, 14, 3, 4, 8, 10, 11, 12, 13, 17] : List (Fin 18)).Nodup)
  have hs3KeepS : ∀ reg : Fin R, reg ≠ g.rWalk → reg ≠ g.rSteps → reg ≠ g.rFlag → reg ≠ g.rT0 → s3.reg reg = s.reg reg := by
    intro reg hW hS hFl h0
    rw [show s3.reg reg = s2.reg reg from Function.update_of_ne hS .., hs2Keep reg hW hS hFl h0]
    simp [s1, Store.put, Function.update_of_ne hS, Function.update_of_ne h0, Function.update_of_ne hW]
  have hs3PendH : s3.reg g.rPendH = s.reg g.rPendH := hs3KeepS g.rPendH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs3Wk : s3.reg g.rWalk = .ptr aMid := (Function.update_of_ne (g.ne (by decide)) ..).trans hs2Wk
  have hs3DoneH : s3.reg g.rDoneH = s.reg g.rDoneH := hs3KeepS g.rDoneH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs3DoneT : s3.reg g.rDoneT = s.reg g.rDoneT := hs3KeepS g.rDoneT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs3Nil : s3.reg g.rNil = .nil := (Function.update_of_ne (g.ne (by decide)) ..).trans hs2Nil
  have hlastMem : (pendPts.take h).getLast hne ∈ pendPts := List.take_subset h pendPts (List.getLast_mem hne)
  have htkLastRF : PointAt12 (ptR ∪ frame) (tkAddr (tag ((pendPts.take h).getLast hne)))
      (Row.ofPoint tag ((pendPts.take h).getLast hne)) := by
    obtain ⟨tkRow, rdTk, hrest⟩ := htkAll _ hlastMem
    have hnotR : tkAddr (tag ((pendPts.take h).getLast hne)) ∉ ptR := fun m =>
      hdisRF _ m (Finmap.mem_of_lookup_eq_some rdTk)
    exact ⟨tkRow, by rw [Finmap.lookup_union_right hnotR, rdTk], hrest⟩
  obtain ⟨s4, ch4, cAddr, step4, _, hs4Heap, hdis4PN, hdis4RF, hcard4, hdll4, hs4Keep⟩ :=
    allocChunk12_runs hdistAl s3 hne hs3Heap hdisCP hdisCL hdisPL hdisCPL_RF
      (hs3DoneH.symm ▸ hs3DoneT.symm ▸ hdll) (hs3PendH.symm ▸ hs3Wk.symm ▸ hptL) htkLastRF hs3Nil
  -- Step 5: `rPendH := rSteps`, `rPendCnt := rH`
  have hs4St : s4.reg g.rSteps = .ptr aNext :=
    (hs4Keep g.rSteps (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans (Function.update_self ..)
  have hs4H : s4.reg g.rH = .scalar (h : ℝ) :=
    (hs4Keep g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs3KeepS g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hHreg)
  let postSc : Script R 12 := ops [.assignment (.copy g.rSteps g.rPendH), .assignment (.copy g.rH g.rPendCnt)]
  let s5 := (s4.put g.rPendH (.ptr aNext)).put g.rPendCnt (.scalar (h : ℝ))
  have ev5 : postSc.exec s4 = some s5 := by
    have h1 : Function.update s4.reg g.rPendH (.ptr aNext) g.rH = .scalar (h : ℝ) :=
      (Function.update_of_ne (g.ne (by decide : (1 : Fin 18) ≠ 5)) ..).trans hs4H
    simp [postSc, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs4St, h1, s5]
  have step5 := (postSc.sound g.rT0 ev5).1
  have hcost5 : postSc.cost ≤ 4 := by simp [postSc, ops, Script.cost]
  have hfull : (splitPending12 g).Runs s s5 _ _ :=
    Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2
      (Routine.seq_runs g.rT0 step3 (Routine.seq_runs g.rT0 step4 step5)))
  have hsz4 : s4.size = s.size + 1 := by
    unfold PointerMachine.Store.size
    rw [hs4Heap, rows_union_card hdis4RF, rows_union_card hdis4PN, hcard4,
      rows_union_card hdisPL, rows_union_card hdisRF, hheap, rows_union_card hdisCF,
      rows_union_card (rows_disjoint_union_left.mpr ⟨hdisCN, hdisPN⟩), rows_union_card hdisCP]
    have hLRcard : ptL.keys.card + ptR.keys.card = pendRows.keys.card := by
      rw [← rows_union_card hdisLR]
      congr 1; ext i; exact hpendSubKeys
    omega
  have hdisCh4_R : ch4.Disjoint ptR := fun i h1 h2 => hdis4RF i (Finmap.mem_union.mpr (.inl h1)) (Finmap.mem_union.mpr (.inl h2))
  have hdisPL_R : (ptRows ∪ ptL).Disjoint ptR := rows_disjoint_union_left.mpr ⟨hdisPR, hdisLR⟩
  have hdisAll_F : (ch4 ∪ (ptRows ∪ ptL) ∪ ptR).Disjoint frame :=
    rows_disjoint_union_left.mpr
      ⟨fun i h1 h2 => hdis4RF i h1 (Finmap.mem_union.mpr (.inr h2)), hdisRF⟩
  have hs5Heap : s5.heap = ch4 ∪ (ptRows ∪ ptL) ∪ ptR ∪ frame := by
    change s4.heap = _; rw [hs4Heap, rows_union_assoc (ch4 ∪ (ptRows ∪ ptL)) ptR frame]
  have hptSumCard : (ptRows ∪ ptL).keys.card + ptR.keys.card = ptRows.keys.card + pendRows.keys.card := by
    rw [rows_union_card hdisPL]
    have hLRcard : ptL.keys.card + ptR.keys.card = pendRows.keys.card := by
      rw [← rows_union_card hdisLR]; congr 1; ext i; exact hpendSubKeys
    omega
  have hs5DoneH : s5.reg g.rDoneH = s4.reg g.rDoneH := by
    simp [s5, Store.put, PackRegs.rDoneH, PackRegs.rPendCnt, PackRegs.rPendH,
      Function.update_of_ne (g.ne (by decide : (3 : Fin 18) ≠ 7)),
      Function.update_of_ne (g.ne (by decide : (3 : Fin 18) ≠ 5))]
  have hs5DoneT : s5.reg g.rDoneT = s4.reg g.rDoneT := by
    simp [s5, Store.put, PackRegs.rDoneT, PackRegs.rPendCnt, PackRegs.rPendH,
      Function.update_of_ne (g.ne (by decide : (4 : Fin 18) ≠ 7)),
      Function.update_of_ne (g.ne (by decide : (4 : Fin 18) ≠ 5))]
  have hs5PendH : s5.reg g.rPendH = .ptr aNext := by
    simp [s5, Store.put, PackRegs.rPendH, PackRegs.rPendCnt,
      Function.update_of_ne (g.ne (by decide : (5 : Fin 18) ≠ 7))]
  have hs5PendT : s5.reg g.rPendT = s.reg g.rPendT := by
    simp only [s5, Store.put, PackRegs.rPendT, PackRegs.rPendCnt, PackRegs.rPendH,
      Function.update_of_ne (g.ne (by decide : (6 : Fin 18) ≠ 7)),
      Function.update_of_ne (g.ne (by decide : (6 : Fin 18) ≠ 5))]
    exact (hs4Keep g.rPendT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
      (hs3KeepS g.rPendT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)))
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size = s.size := by change s2.heap.keys.card = s.heap.keys.card; rw [hs2HeapEq]; rfl
  refine ⟨s5, ch4, ptRows ∪ ptL, ptR, pendAddrs.drop h, cAddr, _,
    hfull.mono le_rfl (by rw [hs1Sz, hs2Sz, hsz3, hsz4]; omega),
    by omega, hs5Heap, hdis4PN, hdisCh4_R, hdisPL_R, hdisAll_F, hcard4, hptSumCard,
    hs5DoneH.symm ▸ hs5DoneT.symm ▸ hdll4, hs5PendH.symm ▸ hs5PendT.symm ▸ hptR, Function.update_self .., ?_⟩
  intro reg hnot
  have hn : ∀ i : Fin 18, i ∈ ([3, 4, 5, 7, 10, 11, 12, 13, 14, 15, 16, 17] : List (Fin 18)) → reg ≠ g.reg i := hnot
  simp only [s5, Store.put, PackRegs.rPendCnt, PackRegs.rPendH,
    Function.update_of_ne (hn 7 (by decide)), Function.update_of_ne (hn 5 (by decide))]
  rw [hs4Keep reg (hn 3 (by decide)) (hn 4 (by decide)) (hn 10 (by decide)) (hn 11 (by decide))
    (hn 12 (by decide)) (hn 13 (by decide)) (hn 17 (by decide))]
  exact hs3KeepS reg (hn 14 (by decide)) (hn 15 (by decide)) (hn 16 (by decide)) (hn 17 (by decide))

private theorem reverse_take_drop_2h {α : Type*} {xs : List α} {h : ℕ} (hlen : xs.length = 2 * h) :
    xs.reverse.take h = (xs.drop h).reverse ∧ xs.reverse.drop h = (xs.take h).reverse := by
  have heq : xs.reverse = (xs.drop h).reverse ++ (xs.take h).reverse := by
    rw [← List.reverse_append, List.take_append_drop]
  have hdLen : (xs.drop h).reverse.length = h := by simp [hlen]; omega
  rw [heq, List.take_left' hdLen, List.drop_left' hdLen]; exact ⟨rfl, rfl⟩

/-- One iteration of `packPtList12`: pop one point from `rSrc`, append to pending list,
increment `rPendCnt`, split if `rPendCnt == rTwoH`, refresh `rFlag := (rSrc == rNil)`. -/
def packStep12 {R : ℕ} (g : PackRegs R) : Routine R 12 :=
  let pop : Script R 12 := ops [.read g.rSrc 0 g.rTk, .read g.rSrc 1 g.rSrc]
  let inc : Script R 12 := ops [.assignment (.constant 1 g.rT0), .assignment (.arithmetic .add g.rPendCnt g.rT0 g.rPendCnt)]
  .seq g.rT0 (pop.code g.rT0)
    (.seq g.rT0 (appendPtCell12 g.rTk g.rPendH g.rPendT g.rNil g.rCell g.rT0)
      (.seq g.rT0 (inc.code g.rT0)
        (.seq g.rT0 (.branch (.equal g.rPendCnt g.rTwoH) (splitPending12 g) (Routine.skip R 12))
          (setEqFlag12 g.rSrc g.rNil g.rFlag g.rT0))))

/-- Forward-order `Chunks.push h` packer: reads `PointList12` at `g.rSrc` (`g.rH = .scalar h`,
`g.rNil = .nil`) and builds a `ChunkDLL12` at `(g.rDoneH, g.rDoneT)` whose chunk point-lists
equal `IntervalTree.packList h xs` identically, in `O(xs.length + 1)` time and `≤ 2 * xs.length + 1` rows. -/
def packPtList12 {R : ℕ} (g : PackRegs R) : Routine R 12 :=
  let init : Script R 12 := ops [
    .assignment (.arithmetic .add g.rH g.rH g.rTwoH),
    .assignment (.clear g.rDoneH), .assignment (.clear g.rDoneT),
    .assignment (.clear g.rPendH), .assignment (.clear g.rPendT),
    .assignment (.constant 0 g.rPendCnt)]
  let flush : Routine R 12 :=
    .branch (.equal g.rPendH g.rNil) (Routine.skip R 12)
      (allocChunk12 g.rPendH g.rPendT g.rDoneH g.rDoneT g.rNil g.rCell g.rFirstTk g.rLastTk g.rKey g.rT0)
  .seq g.rT0 (init.code g.rT0)
    (.seq g.rT0 (setEqFlag12 g.rSrc g.rNil g.rFlag g.rT0)
      (.seq g.rT0 (.repeatWhile (.equal g.rFlag g.rNil) g.rT0 (packStep12 g))
        flush))

private theorem packStep12_runs {R : ℕ} (g : PackRegs R)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {chRows ptRows pendRows frame : Rows 12} {es : List ChunkEntry}
    {pendAddrs : List ℕ} {st : Chunks Point} {h : ℕ} (hpos : 0 < h)
    (hvalid : st.Valid h)
    (hesEq : es.map ChunkEntry.pts = st.doneRev.reverse)
    {p : Point} {rest : List Point}
    (hheap : s.heap = chRows ∪ ptRows ∪ pendRows ∪ frame)
    (hdisCP : chRows.Disjoint ptRows) (hdisCN : chRows.Disjoint pendRows) (hdisPN : ptRows.Disjoint pendRows)
    (hdisCF : (chRows ∪ ptRows ∪ pendRows).Disjoint frame)
    (hdll : ChunkDLL12 tkAddr tag chRows ptRows .nil .nil (s.reg g.rDoneH) (s.reg g.rDoneT) es)
    (hpend : PtListOwned12 tkAddr tag pendRows pendAddrs (s.reg g.rPendH) (s.reg g.rPendT) st.pendingRev.reverse)
    (hsrc : PointList12 tkAddr tag frame (s.reg g.rSrc) (p :: rest))
    (htkAll : ∀ q ∈ st.pendingRev.reverse ++ [p], PointAt12 frame (tkAddr (tag q)) (Row.ofPoint tag q))
    (hHreg : s.reg g.rH = .scalar (h : ℝ))
    (hTwoH : s.reg g.rTwoH = .scalar ((2 * h : ℕ) : ℝ))
    (hCnt : s.reg g.rPendCnt = .scalar (st.count : ℝ))
    (hnil : s.reg g.rNil = .nil) :
    let st' := st.push h p
    ∃ s' chRows' ptRows' pendRows' es' pendAddrs' work,
      (packStep12 g).Runs s s' work (s.size + 2) ∧
      work + 18 * st'.count ≤ 18 * st.count + 120 ∧
      s'.heap = chRows' ∪ ptRows' ∪ pendRows' ∪ frame ∧
      chRows'.Disjoint ptRows' ∧ chRows'.Disjoint pendRows' ∧ ptRows'.Disjoint pendRows' ∧
      (chRows' ∪ ptRows' ∪ pendRows').Disjoint frame ∧
      chRows'.keys.card + ptRows'.keys.card + pendRows'.keys.card ≤
        chRows.keys.card + ptRows.keys.card + pendRows.keys.card + 2 ∧
      es'.map ChunkEntry.pts = st'.doneRev.reverse ∧
      ChunkDLL12 tkAddr tag chRows' ptRows' .nil .nil (s'.reg g.rDoneH) (s'.reg g.rDoneT) es' ∧
      PtListOwned12 tkAddr tag pendRows' pendAddrs' (s'.reg g.rPendH) (s'.reg g.rPendT) st'.pendingRev.reverse ∧
      PointList12 tkAddr tag frame (s'.reg g.rSrc) rest ∧
      s'.reg g.rH = .scalar (h : ℝ) ∧ s'.reg g.rTwoH = .scalar ((2 * h : ℕ) : ℝ) ∧
      s'.reg g.rPendCnt = .scalar (st'.count : ℝ) ∧ s'.reg g.rNil = .nil ∧
      s'.reg g.rFlag = (if s'.reg g.rSrc = .nil then .scalar 1 else .nil) ∧
      (∀ reg : Fin R, (∀ i : Fin 18, reg ≠ g.reg i) → s'.reg reg = s.reg reg) := by
  dsimp only
  obtain ⟨ptr, row, nextW, hsrcPtr, rdF, hr0, hr1, hrestSrc⟩ := hsrc
  have hnotOwn : ptr ∉ chRows ∪ ptRows ∪ pendRows := fun m => hdisCF ptr m (Finmap.mem_of_lookup_eq_some rdF)
  have hlkS : s.heap.lookup ptr = some row := by rw [hheap, Finmap.lookup_union_right hnotOwn, rdF]
  -- Step 1: pop `rTk := rSrc[0]`, `rSrc := rSrc[1]`
  let popSc : Script R 12 := ops [.read g.rSrc 0 g.rTk, .read g.rSrc 1 g.rSrc]
  let s1 := (s.put g.rTk (.ptr (tkAddr (tag p)))).put g.rSrc nextW
  have ev1 : popSc.exec s = some s1 := by
    have h1 : Function.update s.reg g.rTk (.ptr (tkAddr (tag p))) g.rSrc = .ptr ptr :=
      (Function.update_of_ne (g.ne (by decide : (0 : Fin 18) ≠ 9)) ..).trans hsrcPtr
    simp [popSc, ops, Script.exec, Atom.exec, Store.put, hsrcPtr, hlkS, hr0, h1, hr1, s1]
  have step1 := (popSc.sound g.rT0 ev1).1
  have hcost1 : popSc.cost ≤ 4 := by simp [popSc, ops, Script.cost]
  have hs1Keep : ∀ reg : Fin R, reg ≠ g.rTk → reg ≠ g.rSrc → s1.reg reg = s.reg reg := fun reg h1 h2 =>
    (Function.update_of_ne h2 ..).trans (Function.update_of_ne h1 ..)
  -- Step 2: append cell onto `pendRows`
  let framePend := chRows ∪ ptRows ∪ frame
  have hdisPend_FP : pendRows.Disjoint framePend :=
    rows_disjoint_union_right.mpr
      ⟨rows_disjoint_union_right.mpr ⟨rows_disjoint_comm hdisCN, rows_disjoint_comm hdisPN⟩,
       fun i h1 h2 => hdisCF i (Finmap.mem_union.mpr (.inr h1)) h2⟩
  have hs1Heap : s1.heap = pendRows ∪ framePend := by
    change s.heap = _; rw [hheap]
    apply Finmap.ext_lookup; intro i
    by_cases hp : i ∈ pendRows
    · have hnotCP : i ∉ chRows ∪ ptRows := fun m => (Finmap.mem_union.mp m).elim (fun h => hdisCN i h hp) (fun h => hdisPN i h hp)
      rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hp)), Finmap.lookup_union_right hnotCP,
        Finmap.lookup_union_left hp]
    · rw [Finmap.lookup_union_right hp]
      by_cases hcp : i ∈ chRows ∪ ptRows
      · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcp)), Finmap.lookup_union_left hcp,
          Finmap.lookup_union_left hcp]
      · rw [Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hcp hp),
          Finmap.lookup_union_right hcp]
  have hdistApp : [g.rTk, g.rPendH, g.rPendT, g.rNil, g.rCell, g.rT0].Nodup :=
    List.Nodup.map g.inj (by decide : ([9, 5, 6, 8, 10, 17] : List (Fin 18)).Nodup)
  have hs1Tk : s1.reg g.rTk = .ptr (tkAddr (tag p)) := by
    simp [s1, Store.put, PackRegs.rTk, PackRegs.rSrc, Function.update_of_ne (g.ne (by decide : (9 : Fin 18) ≠ 0))]
  have hs1Nil : s1.reg g.rNil = .nil := (hs1Keep g.rNil (g.ne (by decide)) (g.ne (by decide))).trans hnil
  obtain ⟨s2, pend2, gPt, step2, _, hs2HeapP, hdis2FP, hcard2P, hpend2, hs2Keep⟩ :=
    appendPtCell12_runs hdistApp s1 hs1Heap hdisPend_FP
      (hs1Keep g.rPendH (g.ne (by decide)) (g.ne (by decide)) ▸ hs1Keep g.rPendT (g.ne (by decide)) (g.ne (by decide)) ▸ hpend)
      hs1Tk hs1Nil
  have hdisCN2 : chRows.Disjoint pend2 := fun i h1 h2 => hdis2FP i h2 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1))))
  have hdisPN2 : ptRows.Disjoint pend2 := fun i h1 h2 => hdis2FP i h2 (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1))))
  have hdisCF2 : (chRows ∪ ptRows ∪ pend2).Disjoint frame :=
    rows_disjoint_union_left.mpr
      ⟨rows_disjoint_union_left.mpr
         ⟨fun i h1 h2 => hdisCF i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl h1)))) h2,
          fun i h1 h2 => hdisCF i (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr h1)))) h2⟩,
       fun i h1 h2 => hdis2FP i h1 (Finmap.mem_union.mpr (.inr h2))⟩
  have hs2Heap : s2.heap = chRows ∪ ptRows ∪ pend2 ∪ frame := by
    rw [hs2HeapP]; apply Finmap.ext_lookup; intro i
    by_cases hp : i ∈ pend2
    · have hnotCP : i ∉ chRows ∪ ptRows := fun m => (Finmap.mem_union.mp m).elim (fun h => hdisCN2 i h hp) (fun h => hdisPN2 i h hp)
      rw [Finmap.lookup_union_left hp, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hp)),
        Finmap.lookup_union_right hnotCP]
    · rw [Finmap.lookup_union_right hp]
      by_cases hcp : i ∈ chRows ∪ ptRows
      · rw [Finmap.lookup_union_left hcp, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hcp)),
          Finmap.lookup_union_left hcp]
      · rw [Finmap.lookup_union_right hcp, Finmap.lookup_union_right (fun m => (Finmap.mem_union.mp m).elim hcp hp)]
  have hsz2 : s2.size = s.size + 1 := by
    unfold PointerMachine.Store.size
    rw [hs2HeapP, rows_union_card hdis2FP, hcard2P, show s.heap = pendRows ∪ framePend from hs1Heap,
      rows_union_card hdisPend_FP]; omega
  -- Step 3: increment `rPendCnt`
  have hs2Cnt : s2.reg g.rPendCnt = .scalar (st.count : ℝ) :=
    (hs2Keep g.rPendCnt (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans
      ((hs1Keep g.rPendCnt (g.ne (by decide)) (g.ne (by decide))).trans hCnt)
  let incSc : Script R 12 := ops [.assignment (.constant 1 g.rT0), .assignment (.arithmetic .add g.rPendCnt g.rT0 g.rPendCnt)]
  let s3 := (s2.put g.rT0 (.scalar 1)).put g.rPendCnt (.scalar ((st.count + 1 : ℕ) : ℝ))
  have haddEq : (st.count : ℝ) + 1 = ((st.count + 1 : ℕ) : ℝ) := by push_cast; ring
  have ev3 : incSc.exec s2 = some s3 := by
    simp only [incSc, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      Option.bind_some, Function.update_self]
    rw [show Function.update s2.reg g.rT0 (.scalar 1) g.rPendCnt = .scalar (st.count : ℝ) from
      (Function.update_of_ne (g.ne (by decide : (7 : Fin 18) ≠ 17)) ..).trans hs2Cnt]
    simp only [Arithmetic.eval, haddEq]; rfl
  have step3 := (incSc.sound g.rT0 ev3).1
  have hcost3 : incSc.cost ≤ 4 := by simp [incSc, ops, Script.cost]
  have hs3Keep : ∀ reg : Fin R, reg ≠ g.rSrc → reg ≠ g.rPendH → reg ≠ g.rPendT → reg ≠ g.rPendCnt →
      reg ≠ g.rTk → reg ≠ g.rCell → reg ≠ g.rT0 → s3.reg reg = s.reg reg := by
    intro reg hS hPH hPT hPC hTk hC h0
    simp only [s3, Store.put, Function.update_of_ne hPC, Function.update_of_ne h0]
    exact (hs2Keep reg hPH hPT hC h0).trans (hs1Keep reg hTk hS)
  have hs3Src : s3.reg g.rSrc = nextW := by
    have h1 : s3.reg g.rSrc = s2.reg g.rSrc := by
      simp only [s3, Store.put, PackRegs.rSrc, PackRegs.rPendCnt, PackRegs.rT0,
        Function.update_of_ne (g.ne (by decide : (0 : Fin 18) ≠ 7)),
        Function.update_of_ne (g.ne (by decide : (0 : Fin 18) ≠ 17))]
    rw [h1]
    exact (hs2Keep g.rSrc (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans (Function.update_self ..)
  have hs3PendH : s3.reg g.rPendH = s2.reg g.rPendH := by
    simp [s3, Store.put, PackRegs.rPendH, PackRegs.rPendCnt, PackRegs.rT0,
      Function.update_of_ne (g.ne (by decide : (5 : Fin 18) ≠ 7)),
      Function.update_of_ne (g.ne (by decide : (5 : Fin 18) ≠ 17))]
  have hs3PendT : s3.reg g.rPendT = s2.reg g.rPendT := by
    simp [s3, Store.put, PackRegs.rPendT, PackRegs.rPendCnt, PackRegs.rT0,
      Function.update_of_ne (g.ne (by decide : (6 : Fin 18) ≠ 7)),
      Function.update_of_ne (g.ne (by decide : (6 : Fin 18) ≠ 17))]
  have hs3TwoH : s3.reg g.rTwoH = .scalar ((2 * h : ℕ) : ℝ) :=
    (hs3Keep g.rTwoH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hTwoH
  have hs3H : s3.reg g.rH = .scalar (h : ℝ) :=
    (hs3Keep g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hHreg
  have hs3Nil : s3.reg g.rNil = .nil :=
    (hs3Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hnil
  have hs3DoneH : s3.reg g.rDoneH = s.reg g.rDoneH :=
    hs3Keep g.rDoneH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs3DoneT : s3.reg g.rDoneT = s.reg g.rDoneT :=
    hs3Keep g.rDoneT (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
      (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
  have hs3Cnt : s3.reg g.rPendCnt = .scalar ((st.count + 1 : ℕ) : ℝ) := Function.update_self ..
  -- Step 4: branch on `rPendCnt == rTwoH`
  by_cases hfull : st.count + 1 = 2 * h
  · have hbrSp : (Comparison.equal g.rPendCnt g.rTwoH).target s3 = some true := by
      simp [Comparison.target, hs3Cnt, hs3TwoH, hfull]
    have hlen2 : (st.pendingRev.reverse ++ [p]).length = 2 * h := by
      simp [hvalid.1.symm, hfull]
    obtain ⟨s4, ch4, pt4, pend4, pendAddrs4, cAddr, wSp, step4a, hwSp, hs4Heap,
      hdis4CP, hdis4CN, hdis4PN, hdis4CF, hcard4C, hcard4P, hdll4, hpend4, hs4Cnt, hs4Keep⟩ :=
      splitPending12_runs g s3 hpos hlen2 hs2Heap hdisCP hdisCN2 hdisPN2 hdisCF2
        (hs3DoneH.symm ▸ hs3DoneT.symm ▸ hdll) (hs3PendH.symm ▸ hs3PendT.symm ▸ hpend2)
        htkAll hs3H hs3Nil
    have step4 := Routine.branch_runs (Q := Routine.skip R 12) hbrSp step4a
    let s5 := s4.put g.rFlag (if s4.reg g.rSrc = s4.reg g.rNil then .scalar 1 else .nil)
    have step5 := setEqFlag12_runs g.rSrc g.rNil g.rFlag g.rT0 s4
    have hrun : (packStep12 g).Runs s s5 _ _ :=
      Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2
        (Routine.seq_runs g.rT0 step3 (Routine.seq_runs g.rT0 step4 step5)))
    have hsz4 : s4.size ≤ s.size + 2 := by
      unfold PointerMachine.Store.size
      rw [hs4Heap, rows_union_card hdis4CF,
        rows_union_card (rows_disjoint_union_left.mpr ⟨hdis4CN, hdis4PN⟩), rows_union_card hdis4CP,
        hheap, rows_union_card hdisCF,
        rows_union_card (rows_disjoint_union_left.mpr ⟨hdisCN, hdisPN⟩), rows_union_card hdisCP]
      omega
    have hbufLen : (p :: st.pendingRev).length = 2 * h := by simp [hvalid.1.symm, hfull]
    obtain ⟨htake, hdrop⟩ := reverse_take_drop_2h hbufLen
    have hrevCons : (p :: st.pendingRev).reverse = st.pendingRev.reverse ++ [p] := List.reverse_cons
    rw [hrevCons] at htake hdrop
    have hs4Src : s4.reg g.rSrc = nextW :=
      (hs4Keep g.rSrc fun i hi => by fin_cases i <;> simp at hi <;> exact g.ne (by decide)).trans hs3Src
    have hs4H : s4.reg g.rH = .scalar (h : ℝ) :=
      (hs4Keep g.rH fun i hi => by fin_cases i <;> simp at hi <;> exact g.ne (by decide)).trans hs3H
    have hs4TwoH : s4.reg g.rTwoH = .scalar ((2 * h : ℕ) : ℝ) :=
      (hs4Keep g.rTwoH fun i hi => by fin_cases i <;> simp at hi <;> exact g.ne (by decide)).trans hs3TwoH
    have hs4Nil : s4.reg g.rNil = .nil :=
      (hs4Keep g.rNil fun i hi => by fin_cases i <;> simp at hi <;> exact g.ne (by decide)).trans hs3Nil
    have hs5Src : s5.reg g.rSrc = nextW := (Function.update_of_ne (g.ne (by decide)) ..).trans hs4Src
    have hs5Nil : s5.reg g.rNil = .nil := (Function.update_of_ne (g.ne (by decide)) ..).trans hs4Nil
    have hs5DoneH : s5.reg g.rDoneH = s4.reg g.rDoneH := Function.update_of_ne (g.ne (by decide)) ..
    have hs5DoneT : s5.reg g.rDoneT = s4.reg g.rDoneT := Function.update_of_ne (g.ne (by decide)) ..
    have hs5PendH : s5.reg g.rPendH = s4.reg g.rPendH := Function.update_of_ne (g.ne (by decide)) ..
    have hs5PendT : s5.reg g.rPendT = s4.reg g.rPendT := Function.update_of_ne (g.ne (by decide)) ..
    have hs5Flag : s5.reg g.rFlag = if s5.reg g.rSrc = .nil then .scalar 1 else .nil := by
      rw [hs5Src]; simp only [s5, Store.put, Function.update_self, hs4Src, hs4Nil]
    refine ⟨s5, ch4, pt4, pend4, _, pendAddrs4, _,
      hrun.mono le_rfl (by change max s.size (max (s.size + 1) (max s2.size (max (max s2.size (s2.size + 1)) s4.size))) ≤ _; rw [hsz2]; omega),
      by simp only [Chunks.push, ite_eq_left hfull]; omega,
      hs4Heap, hdis4CP, hdis4CN, hdis4PN, hdis4CF, by omega,
      by simp only [Chunks.push, ite_eq_left hfull, List.map_append, List.map_singleton, List.reverse_cons, hesEq, htake],
      hs5DoneH.symm ▸ hs5DoneT.symm ▸ hdll4,
      by simp only [Chunks.push, ite_eq_left hfull, ← hdrop]; exact hs5PendH.symm ▸ hs5PendT.symm ▸ hpend4,
      hs5Src.symm ▸ hrestSrc,
      (Function.update_of_ne (g.ne (by decide)) ..).trans hs4H,
      (Function.update_of_ne (g.ne (by decide)) ..).trans hs4TwoH,
      by simp only [Chunks.push, ite_eq_left hfull]; exact (Function.update_of_ne (g.ne (by decide)) ..).trans hs4Cnt,
      hs5Nil, hs5Flag, ?_⟩
    intro reg hall
    exact (Function.update_of_ne (hall 16) ..).trans
      ((hs4Keep reg fun i _ => hall i).trans
        (hs3Keep reg (hall 0) (hall 5) (hall 6) (hall 7) (hall 9) (hall 10) (hall 17)))
  · have hfullR : ((st.count + 1 : ℕ) : ℝ) ≠ ((2 * h : ℕ) : ℝ) := fun eq => hfull (Nat.cast_injective eq)
    have hbrSkip : (Comparison.equal g.rPendCnt g.rTwoH).target s3 = some false := by
      simp only [Comparison.target, hs3Cnt, hs3TwoH, Word.scalar.injEq, hfullR, decide_false]
    have step4 := Routine.branch_runs (P := splitPending12 g) hbrSkip (Routine.skip_runs s3)
    let s5 := s3.put g.rFlag (if s3.reg g.rSrc = s3.reg g.rNil then .scalar 1 else .nil)
    have step5 := setEqFlag12_runs g.rSrc g.rNil g.rFlag g.rT0 s3
    have hrun : (packStep12 g).Runs s s5 _ _ :=
      Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2
        (Routine.seq_runs g.rT0 step3 (Routine.seq_runs g.rT0 step4 step5)))
    have hs5Src : s5.reg g.rSrc = nextW := (Function.update_of_ne (g.ne (by decide)) ..).trans hs3Src
    have hs5Nil : s5.reg g.rNil = .nil := (Function.update_of_ne (g.ne (by decide)) ..).trans hs3Nil
    have hs5DoneH : s5.reg g.rDoneH = s.reg g.rDoneH := (Function.update_of_ne (g.ne (by decide)) ..).trans hs3DoneH
    have hs5DoneT : s5.reg g.rDoneT = s.reg g.rDoneT := (Function.update_of_ne (g.ne (by decide)) ..).trans hs3DoneT
    have hs5PendH : s5.reg g.rPendH = s2.reg g.rPendH := (Function.update_of_ne (g.ne (by decide)) ..).trans hs3PendH
    have hs5PendT : s5.reg g.rPendT = s2.reg g.rPendT := (Function.update_of_ne (g.ne (by decide)) ..).trans hs3PendT
    have hs5Flag : s5.reg g.rFlag = if s5.reg g.rSrc = .nil then .scalar 1 else .nil := by
      rw [hs5Src]; simp only [s5, Store.put, Function.update_self, hs3Src, hs3Nil]
    have hs1Sz : s1.size = s.size := rfl
    have hs3Sz : s3.size = s2.size := rfl
    refine ⟨s5, chRows, ptRows, pend2, es, pendAddrs ++ [gPt], _,
      hrun.mono le_rfl (by rw [hs1Sz, hs3Sz, hsz2]; omega),
      by simp only [Chunks.push, ite_eq_right hfull]; omega,
      hs2Heap, hdisCP, hdisCN2, hdisPN2, hdisCF2, by omega,
      by simp only [Chunks.push, ite_eq_right hfull]; exact hesEq,
      hs5DoneH.symm ▸ hs5DoneT.symm ▸ hdll,
      by simp only [Chunks.push, ite_eq_right hfull, List.reverse_cons]; exact hs5PendH.symm ▸ hs5PendT.symm ▸ hpend2,
      hs5Src.symm ▸ hrestSrc,
      (Function.update_of_ne (g.ne (by decide)) ..).trans hs3H,
      (Function.update_of_ne (g.ne (by decide)) ..).trans hs3TwoH,
      by simp only [Chunks.push, ite_eq_right hfull]; exact (Function.update_of_ne (g.ne (by decide)) ..).trans hs3Cnt,
      hs5Nil, hs5Flag, ?_⟩
    intro reg hall
    exact (Function.update_of_ne (hall 16) ..).trans
      (hs3Keep reg (hall 0) (hall 5) (hall 6) (hall 7) (hall 9) (hall 10) (hall 17))

private theorem packLoop_runs {R : ℕ} (g : PackRegs R)
    {tkAddr : ℕ → ℕ} {tag : Point → ℕ} {frame : Rows 12} {h : ℕ} (hpos : 0 < h)
    (xs : List Point) :
    ∀ (s : PointerMachine.Store R 12) (chRows ptRows pendRows : Rows 12) (es : List ChunkEntry)
      (pendAddrs : List ℕ) (st : Chunks Point),
      st.Valid h →
      es.map ChunkEntry.pts = st.doneRev.reverse →
      s.heap = chRows ∪ ptRows ∪ pendRows ∪ frame →
      chRows.Disjoint ptRows → chRows.Disjoint pendRows → ptRows.Disjoint pendRows →
      (chRows ∪ ptRows ∪ pendRows).Disjoint frame →
      ChunkDLL12 tkAddr tag chRows ptRows .nil .nil (s.reg g.rDoneH) (s.reg g.rDoneT) es →
      PtListOwned12 tkAddr tag pendRows pendAddrs (s.reg g.rPendH) (s.reg g.rPendT) st.pendingRev.reverse →
      PointList12 tkAddr tag frame (s.reg g.rSrc) xs →
      (∀ q ∈ st.pendingRev.reverse ++ xs, PointAt12 frame (tkAddr (tag q)) (Row.ofPoint tag q)) →
      s.reg g.rH = .scalar (h : ℝ) → s.reg g.rTwoH = .scalar ((2 * h : ℕ) : ℝ) →
      s.reg g.rPendCnt = .scalar (st.count : ℝ) → s.reg g.rNil = .nil →
      s.reg g.rFlag = (if s.reg g.rSrc = .nil then .scalar 1 else .nil) →
      let stF := xs.foldl (Chunks.push h) st
      ∃ t chRows' ptRows' pendRows' es' pendAddrs' work,
        (Routine.repeatWhile (.equal g.rFlag g.rNil) g.rT0 (packStep12 g)).Runs s t work (s.size + 2 * xs.length) ∧
        work + 18 * stF.count ≤ 122 * xs.length + 18 * st.count + 2 ∧
        t.heap = chRows' ∪ ptRows' ∪ pendRows' ∪ frame ∧
        chRows'.Disjoint ptRows' ∧ chRows'.Disjoint pendRows' ∧ ptRows'.Disjoint pendRows' ∧
        (chRows' ∪ ptRows' ∪ pendRows').Disjoint frame ∧
        es'.map ChunkEntry.pts = stF.doneRev.reverse ∧
        ChunkDLL12 tkAddr tag chRows' ptRows' .nil .nil (t.reg g.rDoneH) (t.reg g.rDoneT) es' ∧
        PtListOwned12 tkAddr tag pendRows' pendAddrs' (t.reg g.rPendH) (t.reg g.rPendT) stF.pendingRev.reverse ∧
        t.reg g.rH = .scalar (h : ℝ) ∧ t.reg g.rNil = .nil ∧
        (∀ reg : Fin R, (∀ i : Fin 18, reg ≠ g.reg i) → t.reg reg = s.reg reg) := by
  induction xs with
  | nil =>
    intro s chRows ptRows pendRows es pendAddrs st _ hesEq hheap hdisCP hdisCN hdisPN hdisCF
      hdll hpend hsrc _ hHreg _ _ hnil hflag
    change s.reg g.rSrc = .nil at hsrc
    have hfl1 : s.reg g.rFlag = .scalar 1 := by simp [hflag, hsrc]
    have hbr : (Comparison.equal g.rFlag g.rNil).target s = some false := by
      simp [Comparison.target, hfl1, hnil]
    exact ⟨s, chRows, ptRows, pendRows, es, pendAddrs, 1, Routine.while_done hbr, by simp; omega,
      hheap, hdisCP, hdisCN, hdisPN, hdisCF, hesEq, hdll, hpend, hHreg, hnil, fun _ _ => rfl⟩
  | cons p rest ih =>
    intro s chRows ptRows pendRows es pendAddrs st hvalid hesEq hheap hdisCP hdisCN hdisPN hdisCF
      hdll hpend hsrc htkAll hHreg hTwoH hCnt hnil hflag
    have hsrcNe : s.reg g.rSrc ≠ .nil := by
      obtain ⟨ptr, _, _, hp, _⟩ := hsrc; rw [hp]; intro e; cases e
    have hfl0 : s.reg g.rFlag = .nil := by rw [hflag, ite_eq_right hsrcNe]
    have hbrLoop : (Comparison.equal g.rFlag g.rNil).target s = some true := by
      simp [Comparison.target, hfl0, hnil]
    have htkStep : ∀ q ∈ st.pendingRev.reverse ++ [p], PointAt12 frame (tkAddr (tag q)) (Row.ofPoint tag q) := by
      intro q hq; apply htkAll
      rcases List.mem_append.mp hq with h1 | h2
      · exact List.mem_append_left _ h1
      · rw [List.mem_singleton.mp h2]; exact List.mem_append_right _ (.head _)
    obtain ⟨s', ch', pt', pend', es', pendAddrs', w1, step1, hw1, hs'Heap,
      hdisCP', hdisCN', hdisPN', hdisCF', hcard', hesEq', hdll', hpend', hsrc', hH', hTwoH', hCnt', hnil', hflag', hs'Keep⟩ :=
      packStep12_runs g s hpos hvalid hesEq hheap hdisCP hdisCN hdisPN hdisCF hdll hpend hsrc htkStep hHreg hTwoH hCnt hnil
    have hval' : (st.push h p).Valid h := (Chunks.push_valid h hpos st hvalid p).1
    have htkRest : ∀ q ∈ (st.push h p).pendingRev.reverse ++ rest, PointAt12 frame (tkAddr (tag q)) (Row.ofPoint tag q) := by
      intro q hq; apply htkAll
      rcases List.mem_append.mp hq with h1 | h2
      · have hsub : q ∈ st.pendingRev.reverse ++ [p] := by
          unfold Chunks.push at h1
          split at h1
          · have hmem : q ∈ (p :: st.pendingRev).take h := List.mem_reverse.mp h1
            have hmem2 : q ∈ p :: st.pendingRev := List.take_subset h _ hmem
            simpa [List.reverse_cons] using List.mem_reverse.mpr hmem2
          · simpa [List.reverse_cons] using h1
        rcases List.mem_append.mp hsub with hL | hR
        · exact List.mem_append_left _ hL
        · rw [List.mem_singleton.mp hR]; exact List.mem_append_right _ (.head _)
      · exact List.mem_append_right _ (.tail _ h2)
    have hs'Size : s'.size ≤ s.size + 2 := by
      unfold PointerMachine.Store.size
      rw [hs'Heap, rows_union_card hdisCF', rows_union_card (rows_disjoint_union_left.mpr ⟨hdisCN', hdisPN'⟩),
        rows_union_card hdisCP', hheap, rows_union_card hdisCF,
        rows_union_card (rows_disjoint_union_left.mpr ⟨hdisCN, hdisPN⟩), rows_union_card hdisCP]; omega
    obtain ⟨t, chF, ptF, pendF, esF, pendAddrsF, wT, hrunT, hwT, htHeap,
      hdisCPF, hdisCNF, hdisPNF, hdisCFF, hesF, hdllF, hpendF, hHF, hnilF, htKeep⟩ :=
      ih s' ch' pt' pend' es' pendAddrs' (st.push h p) hval' hesEq' hs'Heap hdisCP' hdisCN' hdisPN' hdisCF'
        hdll' hpend' hsrc' htkRest hH' hTwoH' hCnt' hnil' hflag'
    have hloop := Routine.while_step hbrLoop step1 hrunT
    refine ⟨t, chF, ptF, pendF, esF, pendAddrsF, _,
      hloop.mono le_rfl (by simp only [List.length_cons]; omega),
      by simp only [List.length_cons, List.foldl_cons] at *; omega,
      htHeap, hdisCPF, hdisCNF, hdisPNF, hdisCFF, hesF, hdllF, hpendF, hHF, hnilF,
      fun reg hall => (htKeep reg hall).trans (hs'Keep reg hall)⟩

theorem packPtList12_runs {R : ℕ} (g : PackRegs R)
    (s : PointerMachine.Store R 12) {tkAddr : ℕ → ℕ} {tag : Point → ℕ}
    {frame : Rows 12} {xs : List Point} {h : ℕ} (hpos : 0 < h)
    (hheap : s.heap = frame)
    (hsrc : PointList12 tkAddr tag frame (s.reg g.rSrc) xs)
    (htkAll : ∀ q ∈ xs, PointAt12 frame (tkAddr (tag q)) (Row.ofPoint tag q))
    (hHreg : s.reg g.rH = .scalar (h : ℝ)) (hnil : s.reg g.rNil = .nil) :
    ∃ t chRows ptRows es work,
      (packPtList12 g).Runs s t work (s.size + 2 * xs.length + 1) ∧
      work ≤ 122 * xs.length + 52 ∧
      t.heap = (chRows ∪ ptRows) ∪ frame ∧
      chRows.Disjoint ptRows ∧ (chRows ∪ ptRows).Disjoint frame ∧
      es.map ChunkEntry.pts = packList h xs ∧
      ChunkDLL12 tkAddr tag chRows ptRows .nil .nil (t.reg g.rDoneH) (t.reg g.rDoneT) es ∧
      t.reg g.rH = .scalar (h : ℝ) ∧ t.reg g.rNil = .nil ∧
      (∀ reg : Fin R, (∀ i : Fin 18, reg ≠ g.reg i) → t.reg reg = s.reg reg) := by
  have h2hEq : (h : ℝ) + (h : ℝ) = ((2 * h : ℕ) : ℝ) := by push_cast; ring
  let initSc : Script R 12 := ops [
    .assignment (.arithmetic .add g.rH g.rH g.rTwoH),
    .assignment (.clear g.rDoneH), .assignment (.clear g.rDoneT),
    .assignment (.clear g.rPendH), .assignment (.clear g.rPendT),
    .assignment (.constant 0 g.rPendCnt)]
  let s1 := (((((s.put g.rTwoH (.scalar ((2 * h : ℕ) : ℝ))).put g.rDoneH .nil).put g.rDoneT .nil).put
    g.rPendH .nil).put g.rPendT .nil).put g.rPendCnt (.scalar 0)
  have ev1 : initSc.exec s = some s1 := by
    simp [initSc, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put, hHreg, h2hEq, s1]
  have step1 := (initSc.sound g.rT0 ev1).1
  have hcost1 : initSc.cost ≤ 12 := by simp [initSc, ops, Script.cost]
  let s2 := s1.put g.rFlag (if s1.reg g.rSrc = s1.reg g.rNil then .scalar 1 else .nil)
  have step2 := setEqFlag12_runs g.rSrc g.rNil g.rFlag g.rT0 s1
  have hs2Keep : ∀ reg : Fin R, (∀ i ∈ ([2, 3, 4, 5, 6, 7, 16] : List (Fin 18)), reg ≠ g.reg i) → s2.reg reg = s.reg reg := by
    intro reg hn
    simp [s2, s1, Store.put, PackRegs.rFlag, PackRegs.rPendCnt, PackRegs.rPendT, PackRegs.rPendH,
      PackRegs.rDoneT, PackRegs.rDoneH, PackRegs.rTwoH,
      Function.update_of_ne (hn 16 (by decide)), Function.update_of_ne (hn 7 (by decide)),
      Function.update_of_ne (hn 6 (by decide)), Function.update_of_ne (hn 5 (by decide)),
      Function.update_of_ne (hn 4 (by decide)), Function.update_of_ne (hn 3 (by decide)),
      Function.update_of_ne (hn 2 (by decide))]
  have hs2Src : s2.reg g.rSrc = s.reg g.rSrc := hs2Keep g.rSrc fun i hi => by fin_cases i <;> simp at hi <;> exact g.ne (by decide)
  have hs2H : s2.reg g.rH = .scalar (h : ℝ) := (hs2Keep g.rH fun i hi => by fin_cases i <;> simp at hi <;> exact g.ne (by decide)).trans hHreg
  have hs2Nil : s2.reg g.rNil = .nil := (hs2Keep g.rNil fun i hi => by fin_cases i <;> simp at hi <;> exact g.ne (by decide)).trans hnil
  have hs1Src : s1.reg g.rSrc = s.reg g.rSrc := by
    simp [s1, Store.put, PackRegs.rSrc, PackRegs.rPendCnt, PackRegs.rPendT, PackRegs.rPendH,
      PackRegs.rDoneT, PackRegs.rDoneH, PackRegs.rTwoH,
      Function.update_of_ne (g.ne (by decide : (0 : Fin 18) ≠ 7)), Function.update_of_ne (g.ne (by decide : (0 : Fin 18) ≠ 6)),
      Function.update_of_ne (g.ne (by decide : (0 : Fin 18) ≠ 5)), Function.update_of_ne (g.ne (by decide : (0 : Fin 18) ≠ 4)),
      Function.update_of_ne (g.ne (by decide : (0 : Fin 18) ≠ 3)), Function.update_of_ne (g.ne (by decide : (0 : Fin 18) ≠ 2))]
  have hs1Nil : s1.reg g.rNil = .nil := by
    simp only [s1, Store.put, PackRegs.rNil, PackRegs.rPendCnt, PackRegs.rPendT, PackRegs.rPendH,
      PackRegs.rDoneT, PackRegs.rDoneH, PackRegs.rTwoH,
      Function.update_of_ne (g.ne (by decide : (8 : Fin 18) ≠ 7)), Function.update_of_ne (g.ne (by decide : (8 : Fin 18) ≠ 6)),
      Function.update_of_ne (g.ne (by decide : (8 : Fin 18) ≠ 5)), Function.update_of_ne (g.ne (by decide : (8 : Fin 18) ≠ 4)),
      Function.update_of_ne (g.ne (by decide : (8 : Fin 18) ≠ 3)), Function.update_of_ne (g.ne (by decide : (8 : Fin 18) ≠ 2))]
    exact hnil
  have hs2Flag : s2.reg g.rFlag = if s2.reg g.rSrc = .nil then .scalar 1 else .nil := by
    rw [hs2Src]; simp only [s2, Store.put, Function.update_self, hs1Src, hs1Nil]
  have hs2TwoH : s2.reg g.rTwoH = .scalar ((2 * h : ℕ) : ℝ) := by
    simp [s2, s1, Store.put, PackRegs.rFlag, PackRegs.rPendCnt, PackRegs.rPendT, PackRegs.rPendH,
      PackRegs.rDoneT, PackRegs.rDoneH, PackRegs.rTwoH,
      Function.update_of_ne (g.ne (by decide : (2 : Fin 18) ≠ 16)), Function.update_of_ne (g.ne (by decide : (2 : Fin 18) ≠ 7)),
      Function.update_of_ne (g.ne (by decide : (2 : Fin 18) ≠ 6)), Function.update_of_ne (g.ne (by decide : (2 : Fin 18) ≠ 5)),
      Function.update_of_ne (g.ne (by decide : (2 : Fin 18) ≠ 4)), Function.update_of_ne (g.ne (by decide : (2 : Fin 18) ≠ 3))]
  have hs2DoneH : s2.reg g.rDoneH = .nil := by
    simp [s2, s1, Store.put, PackRegs.rFlag, PackRegs.rPendCnt, PackRegs.rPendT, PackRegs.rPendH,
      PackRegs.rDoneT, PackRegs.rDoneH,
      Function.update_of_ne (g.ne (by decide : (3 : Fin 18) ≠ 16)), Function.update_of_ne (g.ne (by decide : (3 : Fin 18) ≠ 7)),
      Function.update_of_ne (g.ne (by decide : (3 : Fin 18) ≠ 6)), Function.update_of_ne (g.ne (by decide : (3 : Fin 18) ≠ 5)),
      Function.update_of_ne (g.ne (by decide : (3 : Fin 18) ≠ 4))]
  have hs2DoneT : s2.reg g.rDoneT = .nil := by
    simp [s2, s1, Store.put, PackRegs.rFlag, PackRegs.rPendCnt, PackRegs.rPendT, PackRegs.rPendH, PackRegs.rDoneT,
      Function.update_of_ne (g.ne (by decide : (4 : Fin 18) ≠ 16)), Function.update_of_ne (g.ne (by decide : (4 : Fin 18) ≠ 7)),
      Function.update_of_ne (g.ne (by decide : (4 : Fin 18) ≠ 6)), Function.update_of_ne (g.ne (by decide : (4 : Fin 18) ≠ 5))]
  have hs2PendH : s2.reg g.rPendH = .nil := by
    simp [s2, s1, Store.put, PackRegs.rFlag, PackRegs.rPendCnt, PackRegs.rPendT, PackRegs.rPendH,
      Function.update_of_ne (g.ne (by decide : (5 : Fin 18) ≠ 16)), Function.update_of_ne (g.ne (by decide : (5 : Fin 18) ≠ 7)),
      Function.update_of_ne (g.ne (by decide : (5 : Fin 18) ≠ 6))]
  have hs2PendT : s2.reg g.rPendT = .nil := by
    simp [s2, s1, Store.put, PackRegs.rFlag, PackRegs.rPendCnt, PackRegs.rPendT,
      Function.update_of_ne (g.ne (by decide : (6 : Fin 18) ≠ 16)), Function.update_of_ne (g.ne (by decide : (6 : Fin 18) ≠ 7))]
  have hs2Cnt : s2.reg g.rPendCnt = .scalar 0 := by
    simp [s2, s1, Store.put, PackRegs.rFlag, PackRegs.rPendCnt, Function.update_of_ne (g.ne (by decide : (7 : Fin 18) ≠ 16))]
  have hval0 : (Chunks.empty : Chunks Point).Valid h := by simp [Chunks.Valid, Chunks.empty]; omega
  have hs2Heap : s2.heap = (∅ : Rows 12) ∪ ∅ ∪ ∅ ∪ frame := by change s.heap = _; simpa using hheap
  obtain ⟨s3, ch3, pt3, pend3, es3, pendAddrs3, wL, step3, hwL, hs3Heap,
    hdisCP3, hdisCN3, hdisPN3, hdisCF3, hes3, hdll3, hpend3, hs3H, hs3Nil, hs3Keep⟩ :=
    packLoop_runs g hpos xs s2 ∅ ∅ ∅ [] [] Chunks.empty hval0 rfl
      hs2Heap (fun _ h _ => Finmap.notMem_empty h) (fun _ h _ => Finmap.notMem_empty h)
      (fun _ h _ => Finmap.notMem_empty h) (fun _ h _ => Finmap.notMem_empty (by simpa using h))
      ⟨rfl, rfl, hs2DoneH, hs2DoneT⟩ ⟨rfl, hs2PendH, hs2PendT⟩ (hs2Src.symm ▸ hsrc)
      (by simpa [Chunks.empty] using htkAll) hs2H hs2TwoH (by simpa [Chunks.empty] using hs2Cnt) hs2Nil hs2Flag
  set stF := xs.foldl (Chunks.push h) Chunks.empty
  have hvalF : stF.Valid h ∧ stF.contents = xs := by
    have go : ∀ (st : Chunks Point) (ys : List Point), st.Valid h →
        (ys.foldl (Chunks.push h) st).Valid h ∧ (ys.foldl (Chunks.push h) st).contents = st.contents ++ ys := by
      intro st ys
      induction ys generalizing st with
      | nil => intro hv; exact ⟨hv, by simp⟩
      | cons y ys ih =>
        intro hv
        obtain ⟨hv1, hc1⟩ := Chunks.push_valid h hpos st hv y
        obtain ⟨hv2, hc2⟩ := ih _ hv1
        exact ⟨hv2, by simpa [hc1, List.append_assoc] using hc2⟩
    have h0 := go Chunks.empty xs hval0
    refine ⟨h0.1, ?_⟩
    have h0c : stF.contents = (Chunks.empty : Chunks Point).contents ++ xs := h0.2
    simpa [Chunks.contents, Chunks.empty] using h0c
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size = s.size := rfl
  have hs3SizeLe : s3.size ≤ s.size + 2 * xs.length := by
    have hstSz := step3.output_size; change s3.size ≤ s2.size + 2 * xs.length at hstSz; exact hstSz
  rcases hpend3.ends with ⟨_, hpEmp, hpendEmp, hphNil, _⟩ |
    ⟨_, pF, _, _, _, _, hphPtr, _, hpHead, _, _, _, _, _, _, _, _⟩
  · have hcnt0 : stF.count = 0 := by rw [hvalF.1.1, List.length_eq_zero_iff.mpr (List.reverse_eq_nil_iff.mp hpEmp)]
    have hbrSkip : (Comparison.equal g.rPendH g.rNil).target s3 = some true := by
      simp [Comparison.target, hphNil, hs3Nil]
    have step4 := Routine.branch_runs
      (Q := allocChunk12 g.rPendH g.rPendT g.rDoneH g.rDoneT g.rNil g.rCell g.rFirstTk g.rLastTk g.rKey g.rT0)
      hbrSkip (Routine.skip_runs s3)
    have hfull : (packPtList12 g).Runs s s3 _ _ :=
      Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2 (Routine.seq_runs g.rT0 step3 step4))
    refine ⟨s3, ch3, pt3, es3, _,
      hfull.mono le_rfl (by rw [hs1Sz, hs2Sz]; omega),
      by simp [Chunks.empty] at hwL; omega,
      by simpa [hpendEmp] using hs3Heap, hdisCP3,
      by simpa [hpendEmp] using hdisCF3, ?_, hdll3, hs3H, hs3Nil,
      fun reg hall => (hs3Keep reg hall).trans (hs2Keep reg fun i _ => hall i)⟩
    simp only [packList, Chunks.finish]
    rw [show xs.foldl (Chunks.push h) Chunks.empty = stF from rfl, ite_eq_left hcnt0]; exact hes3
  · have hneP : stF.pendingRev.reverse ≠ [] := fun eq => by rw [eq] at hpHead; cases hpHead
    have hcntNe : stF.count ≠ 0 := by
      rw [hvalF.1.1]; intro h0; exact hneP (by rw [List.length_eq_zero_iff.mp h0]; rfl)
    have hbrAl : (Comparison.equal g.rPendH g.rNil).target s3 = some false := by
      simp [Comparison.target, hphPtr, hs3Nil]
    have hlastMemXs : stF.pendingRev.reverse.getLast hneP ∈ xs := by
      rw [← hvalF.2]; exact List.mem_append_right _ (List.getLast_mem hneP)
    have hdistAl : [g.rPendH, g.rPendT, g.rDoneH, g.rDoneT, g.rNil, g.rCell, g.rFirstTk, g.rLastTk, g.rKey, g.rT0].Nodup :=
      List.Nodup.map g.inj (by decide : ([5, 6, 3, 4, 8, 10, 11, 12, 13, 17] : List (Fin 18)).Nodup)
    obtain ⟨s4, ch4, cAddr, step4a, _, hs4Heap, hdis4PN, hdis4F, _, hdll4, hs4Keep⟩ :=
      allocChunk12_runs hdistAl s3 hneP hs3Heap hdisCP3 hdisCN3 hdisPN3 hdisCF3 hdll3 hpend3
        (htkAll _ hlastMemXs) hs3Nil
    have step4 := Routine.branch_runs (P := Routine.skip R 12) hbrAl step4a
    have hfull : (packPtList12 g).Runs s s4 _ _ :=
      Routine.seq_runs g.rT0 step1 (Routine.seq_runs g.rT0 step2 (Routine.seq_runs g.rT0 step3 step4))
    refine ⟨s4, ch4, pt3 ∪ pend3, es3 ++ [⟨cAddr, stF.pendingRev.reverse, hneP⟩], _,
      hfull.mono le_rfl (by change max s.size (max s.size (max (s.size + 2 * xs.length) (max s3.size (s3.size + 1)))) ≤ _; omega),
      by simp [Chunks.empty] at hwL; omega,
      hs4Heap, hdis4PN, hdis4F, ?_, hdll4,
      (hs4Keep g.rH (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hs3H,
      (hs4Keep g.rNil (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))
        (g.ne (by decide)) (g.ne (by decide)) (g.ne (by decide))).trans hs3Nil,
      fun reg hall => (hs4Keep reg (hall 3) (hall 4) (hall 10) (hall 11) (hall 12) (hall 13) (hall 17)).trans
        ((hs3Keep reg hall).trans (hs2Keep reg fun i _ => hall i))⟩
    simp only [List.map_append, List.map_singleton, hes3, packList, Chunks.finish]
    rw [show xs.foldl (Chunks.push h) Chunks.empty = stF from rfl, ite_eq_right hcntNe]

end ChunkPacking

end DCH.Unified.Bootstrap.PrimaryChunkOps
