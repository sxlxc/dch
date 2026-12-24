module

public import DCH.Unified.PhysSecondary
public import DCH.Hull.ChartMutableIndex
public import DCH.Parametric.SecondaryHeader
public import DCH.Parametric.SecondaryPublish
public import DCH.Parametric.SecondaryClear
public import DCH.Machine.GrowingFields
public import DCH.Machine.StableFields
import all Batteries.Recycling.RBTree.Basic
import Mathlib.Tactic

/-! Physical secondary-heap instantiation for the concrete base (`baseHeap`) at
uniform field width `F = 12`.

1. `mutableBaseRaw : ChartIndex.Index baseHeap` queries `v.root` directly via
   `MutableQueries.lookup`, so `derefIndex mutableBaseRaw` has the exact
   bridge-header semantics.
2. `baseSecondary : PhysSecondary baseHeap mutableBaseRaw` wraps the proved
   6-field routines (`SecondaryHeader.create`, `SecondaryHeader.edit false`,
   `SecondaryHeader.edit true`, `SecondaryHeader.clear`) cleanly to `F = 12`,
   preserving `a[3]`, `a[5]`, `a[10]`, `a[11]` and any arbitrary disjoint caller
   `frame` with zero assumptions on `frame`'s contents. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Outer
open PointerMachine HeapFrame RecordFields Protection Parametric Incremental
open Parametric.SecondaryHeader Primal.Physical ChartIndex Unified
open Incremental.NeighborPayload (timeTest endpointTest)
open VerticalFold (SmallReply smallPort)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open FingerTree.Code.Flow FingerTree.Code.Link
open Incremental.ResidentBase (Image emptyImage)
open scoped Classical

/-! ### Part 1: Direct root query index (`mutableBaseRaw`) -/

def mutableBaseRaw : ChartIndex.Index baseHeap where
  kv := 13
  kc := 13
  vertical := MutableQueries.lookup timeTest
  contact := MutableQueries.lookup (endpointTest true)
  price := ChartIndex.mutablePrice
  positive := by decide
  At h w _ B := ∃ (read : Word → Merger.Neighbors) (t : Columns.TreeMachine.Tree),
    w = Columns.TreeMachine.root t ∧ MutableQueries.Rep read t h B
  mono := by
    rintro h k w b B ⟨read, t, ptr, rep⟩ keep
    have same : ∀ i ∈ h.keys, k.lookup i = h.lookup i := by
      intro i hi
      obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hi
      exact (keep i row rd).trans rd.symm
    have option : ∀ {word : Word} {o : Option Point},
        NeighborPayload.AtOption h word o → NeighborPayload.AtOption k word o := by
      intro word o known
      cases o with
      | none => exact known
      | some p =>
        obtain ⟨i, row, wp, rd, coords⟩ := known
        exact ⟨i, row, wp, keep i row rd, coords⟩
    refine ⟨read, t, ptr,
      rep.stored.mono (fun i hi => same _ (rep.stored.live hi)), rep.geometry, ?_⟩
    apply RBTree.RBNode.All_def.mpr
    intro z hz
    obtain ⟨i, l, up, word, hit, lo, hi⟩ := RBTree.RBNode.All_def.mp rep.payloads z hz
    exact ⟨i, l, up, word, keep _ _ hit, option lo, option hi⟩
  vertical_runs := by
    rintro b B n s q valid ⟨read, t, ptr, rep⟩ num den
    obtain ⟨u, ans, go, rest⟩ := MutableQueries.vertical_runs s rep ptr q num den
    have lg := Rebuild.logBudget_mono (show B.card ≤ n from valid.2.2.2.1)
    have pos : 1 ≤ logBudget n := Nat.le_add_right 1 _
    have cap := Nat.mul_le_mul_left (MutableQueries.rate timeTest)
      (show 2 * logBudget B.card + 1 ≤ 3 * logBudget n by omega)
    refine ⟨u, ans, go.mono ?_ (Nat.le_add_right ..), rest⟩
    unfold ChartIndex.mutablePrice
    nlinarith only [cap, pos, Nat.zero_le (MutableQueries.rate (endpointTest true) * logBudget n)]
  contact_runs := by
    rintro b B n s q valid ⟨read, t, ptr, rep⟩ x y
    obtain ⟨u, go, heap, out⟩ := MutableQueries.contact_path s rep ptr q x y
    have model : Incremental.Rep b.chain B := valid.2.2.2.2.1
    have agree := rep.geometry.contact_agrees model q
    have compare := rep.geometry.contact_time_compare model q
    rw [agree] at out
    refine ⟨u, go.mono ?_ le_rfl, heap, out⟩
    change _ ≤ ChartIndex.mutablePrice * ((Incremental.contact b.chain q).time + 1)
    unfold ChartIndex.mutablePrice
    nlinarith only [Nat.mul_le_mul_left (MutableQueries.rate (endpointTest true)) compare,
      Nat.zero_le (MutableQueries.rate timeTest),
      Nat.zero_le (MutableQueries.rate (endpointTest true)),
      Nat.zero_le (MutableQueries.rate timeTest * (Incremental.contact b.chain q).time),
      Nat.zero_le (Incremental.contact b.chain q).time]

/-! ### Part 2: Machine determinism, plain routines, and exact key tracking for `AddPointMachine` -/

private theorem trace_det {M : PointerMachine} {a b₁ b₂ : M.State} {k₁ k₂ p₁ p₂}
    (w1 : Trace M a b₁ k₁ p₁) (h1 : M.code b₁.pc = .halt)
    (w2 : Trace M a b₂ k₂ p₂) (h2 : M.code b₂.pc = .halt) : b₁ = b₂ := by
  induction w1 generalizing k₂ p₂ with
  | refl a =>
    have aux : ∀ {x y : M.State} {n m}, Trace M x y n m → x = a → a = y := by
      intro x y n m tr hx
      induction tr with
      | refl _ => exact hx.symm
      | step st _ _ => subst hx; simp [PointerMachine.step, h1] at st
      | weaken _ _ _ ih => exact ih hx
    exact aux w2 rfl
  | @step a c d _ _ st _ ih =>
    have aux : ∀ {x y : M.State} {n m}, Trace M x y n m →
        M.code y.pc = .halt → x = a → ∃ n' m', Trace M c y n' m' := by
      intro x y n m tr hy hx
      induction tr with
      | refl x => subst hx; simp [PointerMachine.step, hy] at st
      | step st' rest _ =>
        subst hx
        have eq := Option.some.inj (st.symm.trans st')
        subst eq
        exact ⟨_, _, rest⟩
      | weaken _ _ _ ih' => exact ih' hy hx
    obtain ⟨_, _, rest2⟩ := aux w2 h2 rfl
    exact ih h1 rest2
  | weaken _ _ _ ih => exact ih h1 w2

theorem runs_det {P : Routine R F} {s t₁ t₂ : Store R F} {k₁ k₂ p₁ p₂}
    (r1 : P.Runs s t₁ k₁ p₁) (r2 : P.Runs s t₂ k₂ p₂) : t₁ = t₂ := by
  obtain ⟨j1, h1, w1⟩ := r1
  obtain ⟨j2, h2, w2⟩ := r2
  have eq := trace_det w1 h1 w2 h2
  cases t₁; cases t₂
  simp only [Routine.state, PointerMachine.State.mk.injEq] at eq
  exact congrArg₂ Store.mk eq.2.1 eq.2.2

/-- A routine with neither `.alloc` nor `.release` preserves `s.heap.keys`. -/
def PlainRoutine (P : Routine R F) : Prop :=
  RecordFields.Growing P ∧ RecordFields.Stable P

theorem PlainRoutine.plain {P : Routine R F} (h : PlainRoutine P) (pc : Fin P.labels) :
    Arena.Plain (P.code pc) := by
  have hg := h.1 pc
  have hs := h.2 pc
  cases op : P.code pc <;> simp_all [Arena.Plain, RecordFields.Allowed]

theorem PlainRoutine.script (C : Merger.Physical.BridgeCode.Script R F) (r : Fin R) :
    PlainRoutine (C.code r) :=
  ⟨RecordFields.script_effect true C r, RecordFields.script_stable C r⟩

theorem PlainRoutine.skip (R F : ℕ) : PlainRoutine (Routine.skip R F) :=
  ⟨fun _ => trivial, fun _ => trivial⟩

theorem PlainRoutine.seq {P Q : Routine R F} (h1 : PlainRoutine P) (h2 : PlainRoutine Q) (r : Fin R) :
    PlainRoutine (Routine.seq r P Q) :=
  ⟨h1.1.seq h2.1 r, h1.2.seq h2.2 r⟩

theorem PlainRoutine.branch {P Q : Routine R F} (h1 : PlainRoutine P) (h2 : PlainRoutine Q)
    (c : Comparison R) :
    PlainRoutine (Routine.branch c P Q) :=
  ⟨h1.1.branch h2.1 c, h1.2.branch h2.2 c⟩

theorem PlainRoutine.loop {P : Routine R F} (h : PlainRoutine P)
    (c : Comparison R) (r : Fin R) :
    PlainRoutine (Routine.repeatWhile c r P) :=
  ⟨h.1.loop c r, h.2.loop c r⟩

theorem PlainRoutine.bank {P : Routine R F} (h : PlainRoutine P) (M : ℕ) :
    PlainRoutine (P.bank M) :=
  ⟨h.1.bank M, h.2.bank M⟩

theorem PlainRoutine.runs_keys {P : Routine R F} (h : PlainRoutine P)
    {s t : Store R F} {k p} (run : P.Runs s t k p) : t.heap.keys = s.heap.keys := by
  obtain ⟨j, _, walk⟩ := run
  have aux : ∀ {a b : P.machine.State} {n c}, Trace P.machine a b n c → b.heap.keys = a.heap.keys := by
    intro a b n c tr
    induction tr with
    | refl _ => rfl
    | @step a b _ _ _ st _ ih => exact ih.trans (Arena.ordinary_keys st (h.plain a.pc))
    | weaken _ _ _ ih => exact ih
  exact aux walk

private theorem splice_plain : PlainRoutine Columns.TreeMachine.splice := by
  have jd : PlainRoutine Columns.TreeMachine.joinDescent := (PlainRoutine.script _ _).loop _ _
  have jl : PlainRoutine Columns.TreeMachine.joinLoop := (PlainRoutine.script _ _).loop _ _
  have jr : PlainRoutine Columns.TreeMachine.joinReturn := (PlainRoutine.script _ _).seq jl _
  exact (PlainRoutine.script _ _).seq (jd.seq jr _) _

private theorem eraseReturn_plain : PlainRoutine Columns.TreeMachine.eraseReturn :=
  (PlainRoutine.script _ _).seq ((PlainRoutine.script _ _).loop _ _) _

private theorem unwind_plain : PlainRoutine Columns.TreeMachine.unwind :=
  (PlainRoutine.script _ _).seq ((PlainRoutine.script _ _).loop _ _) _

private theorem descent_plain : PlainRoutine Columns.TreeMachine.descent :=
  (PlainRoutine.script _ _).loop _ _

private theorem separate_names_card {t : Columns.TreeMachine.Tree} (sep : Columns.TreeMachine.Separate t) :
    (Columns.TreeMachine.names t).card = t.size := by
  induction t with
  | nil => simp [Columns.TreeMachine.names, RBTree.RBNode.size]
  | node c l v r il ir =>
    obtain ⟨hl, hr, hdis, sl, sr⟩ := sep
    rw [Columns.TreeMachine.names,
      Finset.card_insert_of_notMem (by simp [hl, hr]),
      Finset.card_union_of_disjoint hdis, il sl, ir sr]
    simp [RBTree.RBNode.size]

private def stackSize : List Columns.TreeMachine.Crumb → ℕ
  | [] => 0
  | f :: fs => 1 + f.sibling.size + stackSize fs

private theorem locate_size {β : Type} [LinearOrder β] (key : Word → β) (k : β)
    (t : Columns.TreeMachine.Tree) (fs : List Columns.TreeMachine.Crumb) :
    let z := Columns.TreeMachine.locate key k t fs
    stackSize z.2 + z.1.size = stackSize fs + t.size := by
  induction t generalizing fs with
  | nil => simp [Columns.TreeMachine.locate]
  | node c l v r il ir =>
    simp only [Columns.TreeMachine.locate]
    split
    · rfl
    split
    · rw [il]; simp [stackSize, RBTree.RBNode.size]; omega
    · rw [ir]; simp [stackSize, RBTree.RBNode.size]; omega

private theorem repair_size (f : Columns.TreeMachine.Crumb) (t : Columns.TreeMachine.Tree) :
    (f.repair t).size = 1 + f.sibling.size + t.size := by
  have hlen : ∀ u : Columns.TreeMachine.Tree, u.size = u.toList.length := fun u => RBTree.RBNode.size_eq
  rw [hlen, hlen, hlen]
  unfold Columns.TreeMachine.Crumb.repair Columns.TreeMachine.Crumb.join Columns.TreeMachine.balanced
  cases hc : f.color <;> cases hd : f.dir <;>
    simp [Columns.TreeMachine.node, RBTree.RBNode.toList_node,
      RBTree.RBNode.balance1_toList, RBTree.RBNode.balance2_toList] <;> omega

private theorem recover_size (fs : List Columns.TreeMachine.Crumb) (t : Columns.TreeMachine.Tree) :
    (Columns.TreeMachine.recover fs t).size = stackSize fs + t.size := by
  induction fs generalizing t with
  | nil => simp [Columns.TreeMachine.recover, stackSize]
  | cons f fs ih =>
    simp only [Columns.TreeMachine.recover, stackSize]
    rw [ih, repair_size]; omega

private theorem paint_size (c : RBTree.RBColor) (t : Columns.TreeMachine.Tree) :
    (Columns.TreeMachine.painted c t).size = t.size := by
  cases t <;> rfl

private theorem cutSlot_keys (s : Columns.TreeMachine.Mem) (t : Columns.TreeMachine.Tree)
    (fs : List Columns.TreeMachine.Crumb) (zip : Columns.TreeMachine.Zipper s t fs)
    (zero : s.reg 15 = .nil) {u k p} (run : Columns.TreeMachine.cutSlot.Runs s u k p) :
    u.heap.keys \ Columns.TreeMachine.names (Columns.TreeMachine.withoutRoot t) =
      s.heap.keys \ Columns.TreeMachine.names t := by
  let m := s.put 14 (s.reg 4)
  have save := ((Merger.Physical.BridgeCode.assign (.copy 4 14) : Columns.TreeMachine.Code).sound 0 (show _ = some m from rfl)).1
  cases t with
  | nil =>
    let u' := m.put 13 (.scalar 1)
    have test : (Comparison.equal (R := 16) 0 15).target m = some true := by
      simp [Comparison.target, m, Store.put, zip.ptr, Columns.TreeMachine.root, zero]
    have mark_ := ((Merger.Physical.BridgeCode.set 13 1 : Columns.TreeMachine.Code).sound 0 (show _ = some u' from rfl)).1
    have r' := Routine.seq_runs 0 save (Routine.branch_runs (Q := Columns.TreeMachine.dropRoot) test mark_)
    have eq := runs_det run r'
    subst eq
    rfl
  | node c l v r =>
    obtain ⟨rd, hl, hr⟩ := (Columns.TreeMachine.stored_node (dir := false)).mp zip.stored
    obtain ⟨vl, vr, dis, ls, rs⟩ := zip.separate
    let b := (((m.put 13 (Columns.TreeMachine.colorWord c)).put 3 (.ptr v.addr)).put 0 (Columns.TreeMachine.root l)).put 8 (Columns.TreeMachine.root r)
    have ptr : s.reg 0 = .ptr v.addr := zip.ptr
    have test : (Comparison.equal (R := 16) 0 15).target m = some false := by
      simp [Comparison.target, m, Store.put, ptr, zero]
    have reads : Columns.TreeMachine.readChildren.exec m = some b := by
      simp [Columns.TreeMachine.readChildren, Merger.Physical.BridgeCode.ops,
        Merger.Physical.BridgeCode.Script.exec, Merger.Physical.BridgeCode.Atom.exec,
        Assignment.eval, b, m, Store.put, ptr, rd,
        Columns.TreeMachine.orientedRow, Columns.TreeMachine.record,
        IntervalTree.BTree.Addressed.DirectoryMachine.row]
    let z : Columns.TreeMachine.Mem := { b with heap := s.heap.erase v.addr }
    have drop : Columns.TreeMachine.freeSlot.Runs b z 1 b.size := by
      have hlive : v.addr ∈ s.heap := Finmap.mem_of_lookup_eq_some rd
      have st : Columns.TreeMachine.freeSlot.machine.step (Columns.TreeMachine.freeSlot.state Columns.TreeMachine.freeSlot.first b) =
          some (Columns.TreeMachine.freeSlot.state (1 : Fin 2) z) := by
        simp [Columns.TreeMachine.freeSlot, Routine.machine, Routine.state, PointerMachine.step,
          z, b, m, Store.put, hlive]
      have sh : z.size ≤ b.size := by
        change (s.heap.erase v.addr).keys.card ≤ s.heap.keys.card
        rw [Finmap.keys_erase]; exact Finset.card_erase_le
      exact ⟨(1 : Fin 2), rfl, (Trace.step st (.refl _)).weaken le_rfl (max_le le_rfl sh)⟩
    have noChange (i) (neq : i ≠ v.addr) : z.heap.lookup i = s.heap.lookup i :=
      Finmap.lookup_erase_ne neq
    obtain ⟨w, srun, _, _, _, _, _, _, _⟩ := Columns.TreeMachine.splice_runs z l r
      (hl.mono (fun i hi => noChange i (fun e => vl (e ▸ hi))))
      (hr.mono (fun i hi => noChange i (fun e => vr (e ▸ hi)))) ls rs dis rfl rfl
    let u' := w.put 4 (w.reg 14)
    have restored := ((Merger.Physical.BridgeCode.assign (.copy 14 4) : Columns.TreeMachine.Code).sound 0 (show _ = some u' from rfl)).1
    have r' := Routine.seq_runs 0 save (Routine.branch_runs (P := (Merger.Physical.BridgeCode.set 13 1 : Columns.TreeMachine.Code).code 0) test
      (Routine.seq_runs 0 (Columns.TreeMachine.readChildren.sound 0 reads).1 (Routine.seq_runs 0 drop (Routine.seq_runs 0 srun restored))))
    have eq := runs_det run r'
    subst eq
    have hw : w.heap.keys = z.heap.keys := splice_plain.runs_keys srun
    have hu' : u'.heap.keys = s.heap.keys.erase v.addr := by
      change w.heap.keys = _; rw [hw]; simp [z, Finmap.keys_erase]
    rw [hu']
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_erase, Columns.TreeMachine.withoutRoot,
      Columns.TreeMachine.names_append, Columns.TreeMachine.names, Finset.mem_insert, Finset.mem_union]
    tauto

private theorem deletion_keys {key : Word → ℝ} {ids t} (s : Columns.TreeMachine.Mem) (k : ℝ)
    (index : Columns.TreeMachine.Index key ids s.heap t)
    (ptr : s.reg 0 = Columns.TreeMachine.root t) (input : s.reg 6 = .scalar k)
    {u time peak} (run : Columns.TreeMachine.deletion.Runs s u time peak) :
    u.heap.keys \ Columns.TreeMachine.names (Columns.TreeMachine.erased t k key) =
      s.heap.keys \ Columns.TreeMachine.names t := by
  let a := Columns.TreeMachine.initialized s t
  let z := Columns.TreeMachine.locate key k t []
  obtain ⟨m, down, search⟩ := Columns.TreeMachine.descent_runs a t [] k key ids index.table
    index.references index.disjoint index.stored index.separate (by simp [Columns.TreeMachine.stackNames])
    .nil ptr input rfl rfl
  have zip : Columns.TreeMachine.Zipper m z.1 z.2 :=
    ⟨search.root, search.tree, search.separate, search.frames, search.apart⟩
  obtain ⟨b, cut, sub, bit, zero, _⟩ := Columns.TreeMachine.cutSlot_runs m z.1 z.2 zip
    (search.saved 15 (by decide) (by decide) (by decide))
  let raw := Columns.TreeMachine.eraseRecover z.2 z.1.isBlack (Columns.TreeMachine.withoutRoot z.1)
  obtain ⟨w, up, top, _⟩ := Columns.TreeMachine.eraseReturn_runs b z.2
    (Columns.TreeMachine.withoutRoot z.1) z.1.isBlack sub bit zero
  have recolor := Columns.TreeMachine.paint_rewrite .black raw
  obtain ⟨u', finish, _, _, _, _⟩ := recolor.exec w top.stored top.separate top.ptr
  have r' := Routine.seq_runs 0 (Columns.TreeMachine.beginInsert.sound 0 (Columns.TreeMachine.begin_exec s t index.stored ptr)).1
    (Routine.seq_runs 0 down (Routine.seq_runs 0 cut (Routine.seq_runs 0 up ((Columns.TreeMachine.paint .black).sound 0 finish).1)))
  have eq := runs_det run r'
  subst eq
  have hm : m.heap.keys = s.heap.keys := (descent_plain.runs_keys down).trans rfl
  have hb := cutSlot_keys m z.1 z.2 zip (search.saved 15 (by decide) (by decide) (by decide)) cut
  have hw : w.heap.keys = b.heap.keys := eraseReturn_plain.runs_keys up
  have hu' : u.heap.keys = w.heap.keys :=
    (PlainRoutine.script _ _).runs_keys ((Columns.TreeMachine.paint .black).sound 0 finish).1
  have own : Columns.TreeMachine.stackNames z.2 ∪ Columns.TreeMachine.names z.1 = Columns.TreeMachine.names t := by
    simpa only [Columns.TreeMachine.stackNames, Finset.empty_union] using Columns.TreeMachine.locate_names key k t []
  have hErased : Columns.TreeMachine.names (Columns.TreeMachine.erased t k key) =
      Columns.TreeMachine.stackNames z.2 ∪ Columns.TreeMachine.names (Columns.TreeMachine.withoutRoot z.1) := by
    unfold Columns.TreeMachine.erased
    rw [(Columns.TreeMachine.paint_rewrite .black raw).keys, Columns.TreeMachine.eraseRecover_names]
  rw [hu', hw, hErased, ← own]
  rw [hm] at hb
  ext i
  have hbi := Finset.ext_iff.mp hb i
  simp only [Finset.mem_sdiff, Finset.mem_union] at hbi ⊢
  tauto

private theorem clearWindow_keys {ids} (read : Word → NeighborPayload.Nbr) (l r : Option ℝ)
    (xs : List NeighborPayload.Nbr) (n : ℕ) (t : Columns.TreeMachine.Tree)
    (s : WindowErase.Wide) (idx : Columns.TreeMachine.Index (Incremental.key ∘ read) ids s.heap t)
    (pending_ : WindowErase.Pending l r (Columns.TreeMachine.contents read t) xs)
    (cap : (Columns.TreeMachine.contents read t).size ≤ n)
    (lo : s.reg 16 = WindowErase.bound l) (hi : s.reg 17 = WindowErase.bound r)
    (ptr : s.reg 18 = Columns.TreeMachine.root t) (zero : s.reg 15 = .nil) (go : s.reg 19 = .nil) :
    ∃ u w, WindowErase.clearWindow.Runs s u (WindowErase.unit n * (xs.length + 1) + 1) s.size ∧
      u.reg 18 = Columns.TreeMachine.root w ∧
      Columns.TreeMachine.Index (Incremental.key ∘ read) ids u.heap w ∧
      Columns.TreeMachine.contents read w = (Incremental.removeMany xs (Columns.TreeMachine.contents read t)).1 ∧
      Columns.TreeMachine.Outside s.heap u.heap (Columns.TreeMachine.names t) ∧
      u.reg 16 = s.reg 16 ∧ u.reg 17 = s.reg 17 ∧
      Columns.TreeMachine.names w ⊆ Columns.TreeMachine.names t ∧
      u.heap.keys \ Columns.TreeMachine.names w = s.heap.keys \ Columns.TreeMachine.names t := by
  induction xs generalizing t s with
  | nil =>
    obtain ⟨b, search, mem, sel, bz, bl, br, bt⟩ := WindowErase.inspect_runs read idx s rfl l r lo hi ptr
    rw [pending_.first_eq] at sel
    have no : b.reg 3 = .nil := sel
    let u' := b.put 19 (.scalar 1)
    have done_ := (WindowErase.finishBatch.sound 0 (show WindowErase.finishBatch.exec b = some u' from rfl)).1
    have branch_ := Routine.branch_runs (Q := WindowErase.deleteNext)
      (show (Comparison.equal (R := 20) 3 15).target b = some true by
        simp [Comparison.target, no, bz]) done_
    have body := Routine.seq_runs 0 search branch_
    have stop : WindowErase.running.target u' = some false := by
      simp [WindowErase.running, Comparison.target, u', Store.put, bz]
    have start_ : WindowErase.running.target s = some true := by
      simp [WindowErase.running, Comparison.target, go, zero]
    have walk := Routine.while_step start_ body (Routine.while_done (reg := 0) (body := WindowErase.process) stop)
    have sz : b.size = s.size := congrArg (fun h => h.keys.card) mem
    have depth := pending_.wf.depth_bound
    rw [WriteMachine.contents_depth] at depth
    have log := (Nat.le_log2 (show n + 1 ≠ 0 by omega)).mpr
      ((Nat.log2_self_le (show (Columns.TreeMachine.contents read t).size + 1 ≠ 0 by omega)).trans
        (Nat.add_le_add_right cap 1))
    have priced := Nat.mul_le_mul_left WindowErase.candidateRate
      (show t.depth + 1 ≤ 2 * (n + 1).log2 + 1 by omega)
    refine ⟨u', t, walk.mono ?_ ?_, bt, mem ▸ idx, rfl,
      fun i _ => congrArg (fun h : FingerTree.ReadCode.Block.Heap 4 => h.lookup i) mem,
      bl.trans lo.symm, br.trans hi.symm, Finset.Subset.refl _, by rw [show u'.heap = s.heap from mem]⟩
    · change WindowErase.candidateRate * (t.depth + 1) + 12 + 1 + (1 + 1) + 2 + 1 ≤ WindowErase.unit n * (0 + 1) + 1
      unfold WindowErase.unit; nlinarith [Nat.zero_le (Columns.TreeMachine.deletionRate * (2 * (n + 1).log2 + 1))]
    · change max (max s.size (max s.size (max b.size b.size))) (max b.size b.size) ≤ s.size; simp [sz]
  | cons v vs ih =>
    obtain ⟨b, search, bh, sel, bz, bl, br, bt⟩ := WindowErase.inspect_runs read idx s rfl l r lo hi ptr
    rw [pending_.first_eq] at sel
    have chosen : WindowErase.Selected b.base read ids (some v) := sel
    have live : b.reg 3 ≠ .nil := by
      obtain ⟨a, _, e⟩ := chosen.1; change b.reg 3 = .ptr a at e; rw [e]; simp
    let m0 := b.put 0 (b.reg 18)
    obtain ⟨bdel, call, rt, out, frame⟩ := Columns.TreeMachine.deletion_runs m0.base (Incremental.key v)
      (bh ▸ idx) bt chosen.2.2
    have hDelKeys := deletion_keys m0.base (Incremental.key v) (bh ▸ idx) bt chosen.2.2 call
    let z := bdel.extend (m0.extra (R := 16) (K := 4))
    let m := ((z.put 18 (z.reg 0)).put 15 .nil).put 19 .nil
    have bank : (Columns.TreeMachine.deletion.bank 4).Runs m0 z (Columns.TreeMachine.deletionRate * (t.depth + 1)) b.size := by
      have lifted := Columns.TreeMachine.deletion.bank_runs (m0.extra (R := 16) (K := 4)) call
      rw [Store.extend_base] at lifted; exact lifted
    have start_ := ((Merger.Physical.BridgeCode.assign (.copy 18 0) : WindowErase.WideCode).sound 0 (show _ = some m0 from rfl)).1
    have end_ := (WindowErase.publishRoot.sound 0 (show WindowErase.publishRoot.exec z = some m from rfl)).1
    have cut : WindowErase.deleteNext.Runs b m (Columns.TreeMachine.deletionRate * (t.depth + 1) + 10) b.size :=
      (Routine.seq_runs 0 start_ (Routine.seq_runs 0 bank end_)).mono
        (by change 1 + 1 + (_ + 1 + 6) ≤ _; omega)
        (by have sz : z.size ≤ b.size := call.output_size; change max b.size (max b.size z.size) ≤ b.size; omega)
    let mid := Columns.TreeMachine.erased t (Incremental.key v) (Incremental.key ∘ read)
    have data : Columns.TreeMachine.contents read mid = (Incremental.remove (Columns.TreeMachine.contents read t) v).1 :=
      (Columns.TreeMachine.contents_erased read Incremental.key (Incremental.key v) t).trans
        (Columns.Tree.erase_spec (Incremental.order v) (Columns.TreeMachine.contents read t)).1.symm
    have ok := pending_.pop
    have sz := Incremental.size_le_of_sub pending_.wf ok.wf (fun q h => ((Incremental.remove_spec pending_.wf v).2.1 q |>.mp h).1)
    have ml : m.reg 16 = b.reg 16 := rfl
    have mr : m.reg 17 = b.reg 17 := rfl
    obtain ⟨u, w, rest, rt', out', model, frame', keepL, keepR, owned, hKeysRest⟩ :=
      ih mid m out (data ▸ ok) (data ▸ sz.trans cap) (ml.trans bl) (mr.trans br) rt rfl rfl
    have branch_ := Routine.branch_runs (P := WindowErase.finishBatch.code 0)
      (show (Comparison.equal (R := 20) 3 15).target b = some false by
        simp [Comparison.target, bz, live]) cut
    have body := Routine.seq_runs 0 search branch_
    have startLoop : WindowErase.running.target s = some true := by
      simp [WindowErase.running, Comparison.target, go, zero]
    have walk := Routine.while_step startLoop body rest
    have sb : b.size = s.size := congrArg (fun h => h.keys.card) bh
    have sm : m.size ≤ s.size := cut.output_size.trans sb.le
    have depth := pending_.wf.depth_bound
    rw [WriteMachine.contents_depth] at depth
    have log := (Nat.le_log2 (show n + 1 ≠ 0 by omega)).mpr
      ((Nat.log2_self_le (show (Columns.TreeMachine.contents read t).size + 1 ≠ 0 by omega)).trans
        (Nat.add_le_add_right cap 1))
    have priced := Nat.mul_le_mul_left (WindowErase.candidateRate + Columns.TreeMachine.deletionRate)
      (show t.depth + 1 ≤ 2 * (n + 1).log2 + 1 by omega)
    have hMKeys : m.heap.keys \ Columns.TreeMachine.names mid = s.heap.keys \ Columns.TreeMachine.names t := by
      change bdel.heap.keys \ _ = _
      rw [hDelKeys]
      simp [m0, Store.base, Store.put, bh]
    refine ⟨u, w, walk.mono ?_ ?_, rt', out', ?_,
      (bh ▸ frame).compose frame' (Finset.Subset.refl _) (Columns.TreeMachine.erased_names ..),
      keepL.trans (ml.trans (bl.trans lo.symm)), keepR.trans (mr.trans (br.trans hi.symm)),
      owned.trans (Columns.TreeMachine.erased_names ..), hKeysRest.trans hMKeys⟩
    · rw [List.length_cons, Nat.mul_succ (WindowErase.unit n) (vs.length + 1)]
      unfold WindowErase.unit; nlinarith
    · omega
    · simpa only [Incremental.removeMany, ← data] using model

private theorem slot_keys_card (s : Columns.TreeMachine.Mem) (t : Columns.TreeMachine.Tree)
    (fs : List Columns.TreeMachine.Crumb) (_frames : Columns.TreeMachine.Stack s.heap (s.reg 4) fs)
    (rep : Columns.TreeMachine.Stored s.heap t) (_sep : Columns.TreeMachine.Separate t)
    (_dis : Disjoint (Columns.TreeMachine.names t) (Columns.TreeMachine.stackNames fs))
    (ptr : s.reg 0 = Columns.TreeMachine.root t) (null : s.reg 15 = .nil)
    {u k p} (run : Columns.TreeMachine.putSlot.Runs s u k p) :
    u.heap.keys.card = s.heap.keys.card + (if t = .nil then 1 else 0) := by
  cases t with
  | nil =>
    let z := s.put 1 (.scalar 1)
    let u' := MakeRecord.made z 0 Columns.TreeMachine.leafSources
    let n := MakeRecord.fresh s.heap
    have prep : (Merger.Physical.BridgeCode.set 1 1 : Columns.TreeMachine.Code).exec s = some z := rfl
    have make := MakeRecord.make_runs z 0 Columns.TreeMachine.leafSources (by intro j; fin_cases j <;> decide)
    have test : (Comparison.equal (R := 16) 0 15).target s = some true := by
      simp [Comparison.target, ptr, null, Columns.TreeMachine.root]
    have r' := Routine.branch_runs (Q := ((Merger.Physical.BridgeCode.Script.atom (.write 0 1 5) : Columns.TreeMachine.Code).code 0))
      test (Routine.seq_runs 0 ((Merger.Physical.BridgeCode.set 1 1 : Columns.TreeMachine.Code).sound 0 prep).1 make)
    have eq := runs_det run r'
    subst eq
    have hu' : u'.heap.keys = insert n s.heap.keys := by
      ext i; simp [u', MakeRecord.made, n, MakeRecord.fresh, z, Store.put, Finmap.mem_keys]
    simp only [ite_true]
    change u'.heap.keys.card = s.heap.keys.card + 1
    rw [hu', Finset.card_insert_of_notMem (Columns.TreeMachine.fresh_free s.heap)]
  | node c l v r =>
    obtain ⟨lk, _, _⟩ := (Columns.TreeMachine.stored_node (dir := false)).mp rep
    let v' : Columns.TreeMachine.Entry := ⟨v.addr, s.reg 5⟩
    let u' : Columns.TreeMachine.Mem := ⟨s.reg, s.heap.insert v.addr (Columns.TreeMachine.record c l v' r)⟩
    have write : Function.update (Columns.TreeMachine.record c l v r) 1 (s.reg 5) =
        Columns.TreeMachine.record c l v' r := by funext j; fin_cases j <;> rfl
    have exec : (Merger.Physical.BridgeCode.Script.atom (.write 0 1 5) : Columns.TreeMachine.Code).exec s = some u' := by
      change s.heap.lookup v.addr = some (Columns.TreeMachine.record c l v r) at lk
      simp [Merger.Physical.BridgeCode.Script.exec, Merger.Physical.BridgeCode.Atom.exec,
        ptr, Columns.TreeMachine.root, lk, u', write]
    have test : (Comparison.equal (R := 16) 0 15).target s = some false := by
      simp [Comparison.target, ptr, null, Columns.TreeMachine.root]
    have r' := Routine.branch_runs (P := Routine.seq 0 ((Merger.Physical.BridgeCode.set 1 1 : Columns.TreeMachine.Code).code 0) (MakeRecord.make 0 Columns.TreeMachine.leafSources))
      test ((Merger.Physical.BridgeCode.Script.atom (.write 0 1 5) : Columns.TreeMachine.Code).sound 0 exec).1
    have eq := runs_det run r'
    subst eq
    have hu' : u'.heap.keys = s.heap.keys := by
      ext i; simp [u', Finmap.mem_keys]
      intro h; exact h ▸ Finmap.mem_of_lookup_eq_some lk
    simp [hu']

private theorem insertion_keys {key : Word → ℝ} {ids t} (s : Columns.TreeMachine.Mem)
    (index : Columns.TreeMachine.Index key ids s.heap t)
    (ptr : s.reg 0 = Columns.TreeMachine.root t) (_new_ : ∃ i ∈ ids, s.reg 5 = .ptr i)
    (input : s.reg 6 = .scalar (key (s.reg 5)))
    {u p time peak}
    (pdata : p.data = s.reg 5)
    (run : Columns.TreeMachine.insertion.Runs s u time peak)
    (out : Columns.TreeMachine.Index key ids u.heap (Columns.TreeMachine.changed t p key))
    (frame : ∀ i ∉ Columns.TreeMachine.names t, i ∈ s.heap.keys → u.heap.lookup i = s.heap.lookup i)
    (free : ∀ i ∉ Columns.TreeMachine.names t, i ∈ s.heap.keys → i ∉ Columns.TreeMachine.names (Columns.TreeMachine.changed t p key)) :
    u.heap.keys \ Columns.TreeMachine.names (Columns.TreeMachine.changed t p key) =
      s.heap.keys \ Columns.TreeMachine.names t := by
  let a := Columns.TreeMachine.initialized s t
  let z := Columns.TreeMachine.locate key (key (s.reg 5)) t []
  obtain ⟨m, down, search⟩ := Columns.TreeMachine.descent_runs a t [] (key (s.reg 5)) key ids
    index.table index.references index.disjoint index.stored index.separate
    (by simp [Columns.TreeMachine.stackNames]) .nil ptr input rfl rfl
  obtain ⟨b, put_, publish⟩ := Columns.TreeMachine.slot_runs m z.1 z.2 search.frames search.tree
    search.separate search.apart search.root (search.saved 15 (by decide) (by decide) (by decide))
  have hbCard := slot_keys_card m z.1 z.2 search.frames search.tree search.separate search.apart
    search.root (search.saved 15 (by decide) (by decide) (by decide)) put_
  let p0 := Columns.TreeMachine.newRoot m
  let raw := Columns.TreeMachine.recover z.2 (Columns.TreeMachine.placed p0 z.1)
  obtain ⟨w, up, rtW, storeW, sepW, _, savedW⟩ := Columns.TreeMachine.unwind_runs b publish.frames
    (Columns.TreeMachine.placed p0 z.1) publish.tree publish.separate publish.apart publish.head publish.root
  have prev (j : Fin 16) (lo : 5 ≤ j.val) (n9 : j ≠ 9) (n10 : j ≠ 10) (n11 : j ≠ 11) (n12 : j ≠ 12) :
      w.reg j = a.reg j :=
    (savedW _ lo n10 n11).trans ((publish.saved _ (by omega)).trans (search.saved _ lo n9 n12))
  obtain ⟨u', ev, _, _, _, _⟩ := Columns.TreeMachine.finish_exec w raw t.isRed rtW
    (prev 7 (by decide) (by decide) (by decide) (by decide) (by decide))
    (prev 15 (by decide) (by decide) (by decide) (by decide) (by decide)) storeW sepW
  have r' := Routine.seq_runs 0 (Columns.TreeMachine.beginInsert.sound 0 (Columns.TreeMachine.begin_exec s t index.stored ptr)).1
    (Routine.seq_runs 0 down (Routine.seq_runs 0 put_ (Routine.seq_runs 0 up (Columns.TreeMachine.finishRoot.sound 0 ev).1)))
  have eq := runs_det run r'
  have hm : m.heap.keys = s.heap.keys := (descent_plain.runs_keys down).trans rfl
  have hw : w.heap.keys = b.heap.keys := unwind_plain.runs_keys up
  have hu' : u'.heap.keys = w.heap.keys := (PlainRoutine.script _ _).runs_keys (Columns.TreeMachine.finishRoot.sound 0 ev).1
  have huCard : u.heap.keys.card = s.heap.keys.card + (if z.1 = .nil then 1 else 0) := by
    rw [eq, hu', hw, hbCard, hm]
  have hDeltaSize : (Columns.TreeMachine.changed t p key).size =
      t.size + (if z.1 = .nil then 1 else 0) := by
    have hloc : stackSize z.2 + z.1.size = t.size := by
      simpa [z, stackSize] using locate_size key (key (s.reg 5)) t []
    have hch : (Columns.TreeMachine.changed t p key).size =
        stackSize z.2 + (Columns.TreeMachine.placed p z.1).size := by
      unfold Columns.TreeMachine.changed
      rw [pdata]
      have hp' : ∀ r, (Columns.TreeMachine.finalTree t.isRed r).size = r.size := by
        intro r; cases t.isRed with | black => rfl | red => exact paint_size .black r
      simpa only [z] using (hp' _).trans (recover_size z.2 (Columns.TreeMachine.placed p z.1))
    rw [hch]
    rcases hz : z.1 with _ | ⟨c, l, v, r⟩
    · rw [hz] at hloc; simp [Columns.TreeMachine.placed, RBTree.RBNode.size] at hloc ⊢; omega
    · rw [hz] at hloc; simp [Columns.TreeMachine.placed, RBTree.RBNode.size] at hloc ⊢; omega
  have hSub : (s.heap.keys \ Columns.TreeMachine.names t) ∪
      Columns.TreeMachine.names (Columns.TreeMachine.changed t p key) ⊆ u.heap.keys := by
    refine Finset.union_subset ?_ out.stored.live
    intro i hi
    obtain ⟨hlive, hnt⟩ := Finset.mem_sdiff.mp hi
    obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hlive
    exact Finmap.mem_of_lookup_eq_some ((frame i hnt hlive).trans rd)
  have hDis : Disjoint (s.heap.keys \ Columns.TreeMachine.names t)
      (Columns.TreeMachine.names (Columns.TreeMachine.changed t p key)) := by
    refine Finset.disjoint_left.mpr fun i hi => ?_
    obtain ⟨hlive, hnt⟩ := Finset.mem_sdiff.mp hi
    exact free i hnt hlive
  have hEq : (s.heap.keys \ Columns.TreeMachine.names t) ∪
      Columns.TreeMachine.names (Columns.TreeMachine.changed t p key) = u.heap.keys := by
    apply Finset.eq_of_subset_of_card_le hSub
    rw [Finset.card_union_of_disjoint hDis, separate_names_card out.separate, hDeltaSize, huCard]
    have h1 := Finset.card_sdiff_add_card_eq_card index.stored.live
    rw [separate_names_card index.separate] at h1
    omega
  rw [← hEq, Finset.union_sdiff_cancel_right hDis]

private theorem addPoint_step_keys {ids read t S} (s : NeighborPayload.Work) (p : Point)
    (chain : NeighborPayload.Chain s.heap ids read t)
    (rep : Incremental.Rep (Columns.TreeMachine.contents read t) S) (fresh : p ∉ S)
    (ptr : s.reg 0 = Columns.TreeMachine.root t)
    (x : s.reg 1 = .scalar p.1) (y : s.reg 2 = .scalar p.2) :
    ∃ u w js g, AddPointMachine.step.Runs s u
        (AddPointMachine.insertRate * NeighborPayload.heightLimit S.card *
          (AddPointMachine.removed (Columns.TreeMachine.contents read t) S p + 1)) (s.size + 6) ∧
      u.reg 0 = Columns.TreeMachine.root w ∧
      NeighborPayload.Change s.heap ids read t u.heap js g w ∧
      Columns.TreeMachine.contents g w = (Incremental.addPoint (Columns.TreeMachine.contents read t) p).1 ∧
      js.card ≤ ids.card + 3 ∧
      u.heap.keys \ NeighborPayload.active w js = s.heap.keys \ NeighborPayload.active t ids := by
  -- Helper: putRecord preserves outside keys
  have hPutRec : ∀ {ids0 read0 t0} (m0 : NeighborPayload.PubMem) (v : NeighborPayload.Nbr)
      (ch0 : NeighborPayload.Chain m0.heap ids0 read0 t0)
      (r0 : m0.reg 0 = Columns.TreeMachine.root t0)
      (x0 : m0.reg 12 = .scalar v.point.1) (y0 : m0.reg 13 = .scalar v.point.2)
      (ll0 : NeighborPayload.Links ids0 read0 (m0.reg 14) v.prev)
      (rr0 : NeighborPayload.Links ids0 read0 (m0.reg 3) v.next),
      ∃ u0 w0 a0, NeighborPayload.putRecord.Runs m0 u0 (Columns.TreeMachine.insertionRate * (t0.depth + 1) + 20) (m0.size + 2) ∧
        NeighborPayload.Publication m0.heap ids0 read0 t0 v u0 w0 a0 ∧
        u0.heap.keys \ NeighborPayload.active w0 (insert a0 ids0) =
          m0.heap.keys \ NeighborPayload.active t0 ids0 := by
    intro ids0 read0 t0 m0 v ch0 r0 x0 y0 ll0 rr0
    let a0 := MakeRecord.fresh m0.heap
    let ids' := insert a0 ids0
    let g0 := NeighborPayload.extendRead read0 a0 v
    let loc := m0.base (K := 1)
    let b := MakeRecord.made loc 5 NeighborPayload.fields
    let m1 := b.extend (m0.extra (K := 1))
    let z := (m1.put 16 (m1.reg 5)).put 6 (m1.reg 12)
    have hfr : a0 ∉ m0.heap.keys := Columns.TreeMachine.fresh_free m0.heap
    have hfree : a0 ∉ ids0 := fun hi => hfr (ch0.catalog.live hi)
    have hmem : m1.heap = m0.heap.insert a0 (IntervalTree.BTree.Addressed.DirectoryMachine.row (.scalar v.point.1) (.scalar v.point.2) (m0.reg 14) (m0.reg 3)) := by
      change m0.heap.insert a0 (loc.reg ∘ NeighborPayload.fields) = _
      congr 1; funext j; fin_cases j <;> first | exact x0 | exact y0 | rfl
    have newChain : NeighborPayload.Chain z.heap ids' g0 t0 := hmem ▸ ch0.addRow hfr v ll0 rr0
    have model : Columns.TreeMachine.contents g0 t0 = Columns.TreeMachine.contents read0 t0 :=
      NeighborPayload.contents_eq (NeighborPayload.extend_agrees read0 v hfree) ch0.index.references
    have hval : g0 ((z.base (K := 1)).reg 5) = v := Function.update_self ..
    have alloc := (MakeRecord.make 5 NeighborPayload.fields).bank_runs (m0.extra (K := 1))
      (MakeRecord.make_runs loc 5 NeighborPayload.fields (by intro j; fin_cases j <;> decide))
    change (MakeRecord.make 5 NeighborPayload.fields).bank 1 |>.Runs (m0.base.extend m0.extra) m1 10 (m0.size + 1) at alloc
    rw [Store.extend_base] at alloc
    have mark_ := (NeighborPayload.savePayload.sound 0 (show NeighborPayload.savePayload.exec m1 = some z from rfl)).1
    have hInputZ : (z.base (K := 1)).reg 6 = .scalar ((Incremental.key ∘ g0) ((z.base (K := 1)).reg 5)) := by
      simp only [Function.comp_apply, hval]; exact x0
    obtain ⟨d, p1, pdata1, call, rt, idx, frame, apart⟩ := Columns.TreeMachine.insertion_runs (z.base (K := 1))
      newChain.index r0 ⟨a0, Finset.mem_insert_self .., rfl⟩ hInputZ
    have hInsKeys := insertion_keys (z.base (K := 1)) newChain.index r0
      ⟨a0, Finset.mem_insert_self .., rfl⟩ hInputZ pdata1 call idx frame apart
    let w0 := Columns.TreeMachine.changed t0 p1 (Incremental.key ∘ g0)
    let u0 := d.extend (z.extra (K := 1))
    have inserted := Columns.TreeMachine.insertion.bank_runs (z.extra (K := 1)) call
    rw [Store.extend_base] at inserted
    have cat : NeighborPayload.Catalog u0.heap ids' g0 := newChain.catalog.mono (fun i hi => frame i
      (Finset.disjoint_left.mp newChain.index.disjoint hi) (newChain.catalog.live hi))
    have whole := Routine.seq_runs 0 alloc (Routine.seq_runs 0 mark_ inserted)
    have mcap : m1.size ≤ m0.size + 1 := alloc.output_size
    have hEff : Columns.TreeMachine.contents g0 w0 = (Incremental.write (Columns.TreeMachine.contents read0 t0) v).1 := by
      have tree := Columns.TreeMachine.contents_changed g0 Incremental.key t0 p1
      rw [pdata1, hval] at tree
      exact tree.trans ((Columns.Tree.insert_spec Incremental.order v (Columns.TreeMachine.contents g0 t0)).1.symm.trans
        (congrArg (fun T => (Incremental.write T v).1) model))
    have hZKeys : z.heap.keys = insert a0 m0.heap.keys := by
      ext i; simp [z, Store.put, hmem, Finmap.mem_keys]
    have hOutKeys : u0.heap.keys \ NeighborPayload.active w0 ids' =
        m0.heap.keys \ NeighborPayload.active t0 ids0 := by
      change d.heap.keys \ (Columns.TreeMachine.names w0 ∪ insert a0 ids0) =
        m0.heap.keys \ (Columns.TreeMachine.names t0 ∪ ids0)
      ext i
      have h1 := Finset.ext_iff.mp hInsKeys i
      change (i ∈ d.heap.keys \ Columns.TreeMachine.names w0 ↔ i ∈ z.heap.keys \ Columns.TreeMachine.names t0) at h1
      rw [hZKeys] at h1
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert] at h1 ⊢
      constructor
      · rintro ⟨hd, hnw⟩
        have hnw' : i ∉ Columns.TreeMachine.names w0 := fun h => hnw (.inl h)
        have hneA : i ≠ a0 := fun h => hnw (.inr (.inl h))
        have hnIds : i ∉ ids0 := fun h => hnw (.inr (.inr h))
        obtain ⟨rfl | hm, hnt⟩ := h1.mp ⟨hd, hnw'⟩
        · exact (hneA rfl).elim
        · exact ⟨hm, not_or.mpr ⟨hnt, hnIds⟩⟩
      · rintro ⟨hm, hnt⟩
        have hnt' : i ∉ Columns.TreeMachine.names t0 := fun h => hnt (.inl h)
        have hnIds : i ∉ ids0 := fun h => hnt (.inr h)
        have hneA : i ≠ a0 := fun h => hfr (h ▸ hm)
        obtain ⟨hd, hnw'⟩ := h1.mpr ⟨.inr hm, hnt'⟩
        exact ⟨hd, not_or.mpr ⟨hnw', not_or.mpr ⟨hneA, hnIds⟩⟩⟩
    refine ⟨u0, w0, a0, whole.mono (by change 10 + 1 + (4 + 1 + _) ≤ _; omega)
      (by change max (m0.size + 1) (max m1.size (m1.size + 1)) ≤ m0.size + 2; omega),
      ⟨rfl, hfr, rt, ⟨idx, cat⟩, hEff, ?_⟩, hOutKeys⟩
    intro i out live
    have same : z.heap.lookup i = m0.heap.lookup i := hmem ▸ Finmap.lookup_insert_of_ne _ (fun e => hfr (e ▸ live))
    have here : i ∈ z.heap.keys := by
      obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp live)
      exact Finmap.mem_of_lookup_eq_some (same.trans rd)
    exact ⟨(frame i out here).trans same, apart i out here⟩
  -- Helper: publishOne preserves outside keys
  have hPubOne : ∀ {ids0 read0 t0} (m0 : NeighborPayload.Work) (v : NeighborPayload.Nbr)
      (ch0 : NeighborPayload.Chain m0.heap ids0 read0 t0) (pv : Bool)
      (r0 : m0.reg 0 = Columns.TreeMachine.root t0)
      (x0 : m0.reg 12 = .scalar v.point.1) (y0 : m0.reg 13 = .scalar v.point.2)
      (ll0 : NeighborPayload.Links ids0 read0 (m0.reg 14) v.prev)
      (rr0 : NeighborPayload.Links ids0 read0 (m0.reg 3) v.next),
      ∃ u0 w0 js0 g0, (NeighborPayload.publishOne pv).Runs m0 u0 (Columns.TreeMachine.insertionRate * (t0.depth + 1) + 26) (m0.size + 2) ∧
        u0.reg 20 = Columns.TreeMachine.root w0 ∧
        NeighborPayload.Change m0.heap ids0 read0 t0 u0.heap js0 g0 w0 ∧
        Columns.TreeMachine.contents g0 w0 = (Incremental.write (Columns.TreeMachine.contents read0 t0) v).1 ∧
        js0.card ≤ ids0.card + 1 ∧ NeighborPayload.PivotHeld m0 u0 ∧
        (if pv then NeighborPayload.Handle js0 g0 (u0.reg 23) (some v) else NeighborPayload.EndHeld m0 u0) ∧
        u0.heap.keys \ NeighborPayload.active w0 js0 = m0.heap.keys \ NeighborPayload.active t0 ids0 := by
    intro ids0 read0 t0 m0 v ch0 pv r0 x0 y0 ll0 rr0
    obtain ⟨b, w0, a0, call, pub, hK⟩ := hPutRec (m0.base (R := 17) (K := 9)) v ch0 r0 x0 y0 ll0 rr0
    let z := b.extend (m0.extra (R := 17) (K := 9))
    have made := NeighborPayload.putRecord.bank_runs (m0.extra (R := 17) (K := 9)) call
    rw [Store.extend_base] at made
    have high (i : Fin 26) (hi : 17 ≤ i.val) : z.reg i = m0.reg i := by
      obtain ⟨j, ej⟩ : ∃ j : Fin 9, i = Fin.natAdd 17 j := ⟨⟨i.val - 17, by omega⟩, Fin.ext (by simp; omega)⟩
      subst i; simp [z, Store.extend, Store.extra]
    have sz : z.size ≤ m0.size + 2 := call.output_size
    cases pv with
    | false =>
      let u0 := z.put 20 (z.reg 0)
      have end_ := (NeighborPayload.saveEnd.sound 0 (show NeighborPayload.saveEnd.exec z = some u0 from rfl)).1
      have keep : NeighborPayload.EndHeld m0 u0 := fun j hj =>
        (Function.update_of_ne (show j ≠ 20 by intro e; subst j; contradiction) ..).trans (high j (by omega))
      exact ⟨u0, w0, _, _,
        (Routine.seq_runs 0 made end_).mono (by change _ + 1 + 1 ≤ _; omega) (by change max (m0.size + 2) z.size ≤ _; omega),
        pub.root, pub.change ch0.catalog, pub.value, Finset.card_insert_le .., fun j hj _ => keep j hj, keep, hK⟩
    | true =>
      let u0 := (z.put 20 (z.reg 0)).put 23 (z.reg 16)
      have end_ := (NeighborPayload.savePivot.sound 0 (show NeighborPayload.savePivot.exec z = some u0 from rfl)).1
      refine ⟨u0, w0, _, _,
        (Routine.seq_runs 0 made end_).mono (by change _ + 1 + 4 ≤ _; omega) (by change max (m0.size + 2) z.size ≤ _; omega),
        pub.root, pub.change ch0.catalog, pub.value, Finset.card_insert_le .., ?_, pub.handle, hK⟩
      intro j hj n23
      exact (Function.update_of_ne n23 ..).trans
        ((Function.update_of_ne (show j ≠ 20 by intro e; subst j; contradiction) ..).trans (high j (by omega)))
  -- Helper: putEnd preserves outside keys
  have hPutEnd : ∀ {ids0 read0 t0} (m0 : NeighborPayload.Work) (q : Point) (side : Bool)
      (o : Option NeighborPayload.Nbr) (ch0 : NeighborPayload.Chain m0.heap ids0 read0 t0)
      (r0 : m0.reg 20 = Columns.TreeMachine.root t0)
      (target : NeighborPayload.Handle ids0 read0 (m0.reg (NeighborPayload.slot side)) o)
      (piv : NeighborPayload.Links ids0 read0 (m0.reg 23) (some q)),
      ∃ u0 w0 js0 g0, (NeighborPayload.putEnd side).Runs m0 u0 (Columns.TreeMachine.insertionRate * (t0.depth + 1) + 44) (m0.size + 2) ∧
        u0.reg 20 = Columns.TreeMachine.root w0 ∧
        NeighborPayload.Change m0.heap ids0 read0 t0 u0.heap js0 g0 w0 ∧
        Columns.TreeMachine.contents g0 w0 = NeighborPayload.patchTree side q (Columns.TreeMachine.contents read0 t0) o ∧
        js0.card ≤ ids0.card + 1 ∧ NeighborPayload.EndHeld m0 u0 ∧
        u0.heap.keys \ NeighborPayload.active w0 js0 = m0.heap.keys \ NeighborPayload.active t0 ids0 := by
    intro ids0 read0 t0 m0 q side o ch0 r0 target piv
    let b := m0.put 15 .nil
    have init := ((Merger.Physical.BridgeCode.assign (.clear 15) : NeighborPayload.WorkCode).sound 0 (show _ = some b from rfl)).1
    have bz : b.reg 15 = .nil := rfl
    have side_ : b.reg (NeighborPayload.slot side) = m0.reg (NeighborPayload.slot side) := by cases side <;> rfl
    have stay : NeighborPayload.EndHeld m0 b := fun j hj => Function.update_of_ne (show j ≠ 15 by omega) ..
    cases o with
    | none =>
      have zero : m0.reg (NeighborPayload.slot side) = .nil := target
      have test : (Comparison.equal (R := 26) (NeighborPayload.slot side) 15).target b = some true := by
        simp [Comparison.target, side_, zero, bz]
      have skip_ := Routine.branch_runs (Q := NeighborPayload.editEnd side) test (Routine.skip_runs b)
      exact ⟨b, t0, ids0, read0,
        (Routine.seq_runs 0 init skip_).mono (by change 1 + 1 + (0 + 1) ≤ _; omega)
          (by change max m0.size (max m0.size m0.size) ≤ m0.size + 2; omega),
        r0, NeighborPayload.Change.refl ch0, rfl, Nat.le_succ _, stay, rfl⟩
    | some v =>
      obtain ⟨⟨a0, am, ptr0⟩, value⟩ := target
      have av : read0 (.ptr a0) = v := ptr0 ▸ value
      obtain ⟨l0, r0', rd0, ll0, rr0⟩ := ch0.catalog a0 am
      rw [av] at rd0 ll0 rr0
      let prev := if side then l0 else m0.reg 23
      let next := if side then m0.reg 23 else r0'
      let z := NeighborPayload.withFields b v.point prev next
      have bptr : b.reg (NeighborPayload.slot side) = .ptr a0 := side_.trans ptr0
      have prep : (NeighborPayload.setupEnd side).exec b = some z := by
        cases side <;> simp [NeighborPayload.slot] at ptr0 <;>
          simp [NeighborPayload.setupEnd, NeighborPayload.slot, Merger.Physical.BridgeCode.ops,
            Merger.Physical.BridgeCode.Script.exec, Merger.Physical.BridgeCode.Atom.exec,
            Assignment.eval, ptr0, rd0, prev, next, z,
            NeighborPayload.withFields, b, Store.put, IntervalTree.BTree.Addressed.DirectoryMachine.row]
      have pcoord : (NeighborPayload.patched side q v).point = v.point := by cases side <;> rfl
      have pl : NeighborPayload.Links ids0 read0 (z.reg 14) (NeighborPayload.patched side q v).prev := by
        cases side <;> first | exact ll0 | exact piv
      have pr : NeighborPayload.Links ids0 read0 (z.reg 3) (NeighborPayload.patched side q v).next := by
        cases side <;> first | exact piv | exact rr0
      have px : z.reg 12 = .scalar (NeighborPayload.patched side q v).point.1 := pcoord ▸ rfl
      have py : z.reg 13 = .scalar (NeighborPayload.patched side q v).point.2 := pcoord ▸ rfl
      obtain ⟨u0, w0, js0, g0, run, rt, rep', model, cap, _, held, hK⟩ :=
        hPubOne z (NeighborPayload.patched side q v) ch0 false r0 px py pl pr
      have test : (Comparison.equal (R := 26) (NeighborPayload.slot side) 15).target b = some false := by
        simp [Comparison.target, bptr, bz]
      have edit := Routine.seq_runs 0 ((NeighborPayload.setupEnd side).sound 0 prep).1 run
      have all_ := Routine.seq_runs 0 init (Routine.branch_runs (P := Routine.skip 26 4) test edit)
      refine ⟨u0, w0, js0, g0, all_.mono ?_ ?_, rt, rep', model, cap, ?_, hK⟩
      · cases side <;> change 1 + 1 + (10 + 1 + (Columns.TreeMachine.insertionRate * (t0.depth + 1) + 26) + 1) ≤ _ <;> omega
      · change max m0.size (max m0.size (max m0.size (m0.size + 2))) ≤ m0.size + 2; omega
      · intro j hj
        exact (held j hj).trans ((NeighborPayload.withFields_high b _ _ _ j (by omega)).trans (stay j hj))
  -- Now run classify + branch
  let T := Columns.TreeMachine.contents read t
  obtain ⟨m, test, mh, rt, mx, my, nil_, result⟩ := AddPointMachine.classify_runs s p chain rep ptr x y
  have sm : m.size = s.size := congrArg (fun h => h.keys.card) mh
  have height := NeighborPayload.height_limit rep.wf (show T.size ≤ S.card + 3 from rep.size_le.trans (Nat.le_add_right ..))
  have charged := Nat.mul_le_mul_left AddPointMachine.visibleRate height
  have positive : 1 ≤ NeighborPayload.heightLimit S.card := by unfold NeighborPayload.heightLimit; omega
  by_cases outside : p ∉ DCH.upperClosure S
  · -- Execute commitCut with key tracking
    let dead := (Incremental.obsolete p T).1
    let l := Incremental.endRecord true T p
    let r := Incremental.endRecord false T p
    obtain ⟨b0, look, mem0, left0, right0, br0, bx0, by0⟩ :=
      NeighborPayload.locateEnds_runs m p (mh ▸ chain) rep rt mx my
    -- removeInterval with clearWindow_keys
    let z0 := ((NeighborPayload.savedEnds b0).put 16 (WindowErase.bound (l.map Incremental.key))).put 17
      (WindowErase.bound (r.map Incremental.key))
    have prepared := (NeighborPayload.bounds.sound 0
      (NeighborPayload.bounds_exec (mem0 ▸ mh ▸ chain).catalog b0 rfl l r left0 right0)).1
    obtain ⟨b1, sub, walk, rt1, idx1, model1, frame1, _, _, apart1, hK1⟩ :=
      clearWindow_keys read _ _ dead S.card t (z0.base (K := 6)) (mem0 ▸ mh ▸ chain).index
        (WindowErase.pending rep fresh) rep.size_le rfl rfl br0 rfl rfl
    let m1 := b1.extend (z0.extra (K := 6))
    let m2 := m1.put 20 (m1.reg 18)
    have lifted1 := WindowErase.clearWindow.bank_runs (z0.extra (K := 6)) walk
    rw [Store.extend_base] at lifted1
    have last1 := ((Merger.Physical.BridgeCode.assign (.copy 18 20) : NeighborPayload.WorkCode).sound 0 (show _ = some m2 from rfl)).1
    have trim : NeighborPayload.removeInterval.Runs b0 m2
        (WindowErase.unit S.card * (dead.length + 1) + NeighborPayload.trimRate) b0.size :=
      (Routine.seq_runs 0 prepared (Routine.seq_runs 0 lifted1 last1)).mono
      (by unfold NeighborPayload.trimRate
          change NeighborPayload.bounds.cost + 1 + (WindowErase.unit S.card * (dead.length + 1) + 1 + 1 + 1) ≤
            WindowErase.unit S.card * (dead.length + 1) + (NeighborPayload.bounds.cost + 8); omega)
      (by have sz : m1.size ≤ b0.size := walk.output_size
          change max b0.size (max b0.size m1.size) ≤ b0.size; omega)
    have cat1 := (mem0 ▸ mh ▸ chain).catalog.mono
      (fun i hi => frame1 i (Finset.disjoint_left.mp (mem0 ▸ mh ▸ chain).index.disjoint hi))
    have c₁ : NeighborPayload.Change b0.heap ids read t m2.heap ids read sub :=
      ⟨⟨idx1, cat1⟩, Finset.Subset.refl _, fun _ _ => rfl,
       fun i hi _ => ⟨frame1 i hi, fun h => hi (apart1 h)⟩, fun _ _ _ miss => miss⟩
    have hKRem : m2.heap.keys \ NeighborPayload.active sub ids = s.heap.keys \ NeighborPayload.active t ids := by
      have h1 : m2.heap.keys \ Columns.TreeMachine.names sub = s.heap.keys \ Columns.TreeMachine.names t := by
        change b1.heap.keys \ _ = _
        rw [hK1]
        simp [z0, Store.base, Store.put, NeighborPayload.savedEnds, mem0, mh]
      ext i
      have hi := Finset.ext_iff.mp h1 i
      simp only [NeighborPayload.active, Finset.mem_sdiff, Finset.mem_union] at hi ⊢
      tauto
    -- applyPatches with key tracking
    have left' : NeighborPayload.Handle ids read (m2.reg 21) l := by
      have h21 : m2.reg 21 = b0.reg 14 := NeighborPayload.bank_high (K := 6) z0 b1 21 (by decide)
      rw [h21]; exact left0
    have right' : NeighborPayload.Handle ids read (m2.reg 22) r := by
      have h22 : m2.reg 22 = b0.reg 3 := NeighborPayload.bank_high (K := 6) z0 b1 22 (by decide)
      rw [h22]; exact right0
    have mx' : m2.reg 24 = .scalar p.1 := (NeighborPayload.bank_high (K := 6) z0 b1 24 (by decide)).trans bx0
    have my' : m2.reg 25 = .scalar p.2 := (NeighborPayload.bank_high (K := 6) z0 b1 25 (by decide)).trans by0
    have spec := Incremental.removeMany_spec dead T rep.wf S.card rep.size_le
    have size := Incremental.size_le_of_sub rep.wf spec.1 (fun q h => ((spec.2.1 q).mp h).1)
    have sep := NeighborPayload.end_separation rep fresh
    -- putPivot
    let zP := ((((m2.put 0 (m2.reg 20)).put 12 (m2.reg 24)).put 13 (m2.reg 25)).put 14 (m2.reg 21)).put 3 (m2.reg 22)
    have prepP := (NeighborPayload.setupPivot.sound 0 (show NeighborPayload.setupPivot.exec m2 = some zP from rfl)).1
    obtain ⟨uP, wP, jsP, gP, runP, rtP, chP, valP, capP, heldP, handleP, hKP⟩ :=
      hPubOne zP (NeighborPayload.pivot p l r) c₁.chain true rt1 mx' my' left'.link right'.link
    have handleP' : NeighborPayload.Handle jsP gP (uP.reg 23) (some (NeighborPayload.pivot p l r)) := by
      simpa using handleP
    have putPiv : NeighborPayload.putPivot.Runs m2 uP (Columns.TreeMachine.insertionRate * (sub.depth + 1) + 40) (m2.size + 2) :=
      (Routine.seq_runs 0 prepP runP).mono (by change 10 + 1 + _ ≤ _; omega)
        (by change max m2.size (m2.size + 2) ≤ _; omega)
    have heldP' : NeighborPayload.PivotHeld m2 uP := by
      intro j hj ne
      exact (heldP j hj ne).trans (by
        have e0 : j ≠ 0 := by omega
        have e3 : j ≠ 3 := by omega
        have e12 : j ≠ 12 := by omega
        have e13 : j ≠ 13 := by omega
        have e14 : j ≠ 14 := by omega
        simp [zP, Store.put, e0, e3, e12, e13, e14])
    -- putEnd true
    have leftP : NeighborPayload.Handle jsP gP (uP.reg 21) l :=
      (heldP' 21 (by decide) (by decide)).symm ▸ chP.handle left'
    obtain ⟨uL, wL, jsL, gL, runL, rtL, chL, valL, capL, heldL, hKL⟩ :=
      hPutEnd uP p true l chP.chain rtP leftP handleP'.link
    -- putEnd false
    have rightL : NeighborPayload.Handle jsL gL (uL.reg 22) r :=
      (heldL 22 (by decide)).symm ▸ chL.handle ((heldP' 22 (by decide) (by decide)).symm ▸ chP.handle right')
    have pivL : NeighborPayload.Links jsL gL (uL.reg 23) (some p) :=
      (heldL 23 (by decide)).symm ▸ chL.handle handleP' |>.link
    obtain ⟨uR, wR, jsR, gR, runR, rtR, chR, valR, capR, _, hKR⟩ :=
      hPutEnd uL p false r chL.chain rtL rightL pivL
    -- Combine applyPatches
    have hPatchTime : Columns.TreeMachine.insertionRate * (sub.depth + 1) + 40 + 1 +
        (Columns.TreeMachine.insertionRate * (wP.depth + 1) + 44 + 1 +
         (Columns.TreeMachine.insertionRate * (wL.depth + 1) + 44)) ≤
        NeighborPayload.patchRate * NeighborPayload.heightLimit S.card := by
      have wfSub : (Columns.TreeMachine.contents read sub).WF Incremental.order := model1 ▸ spec.1
      have szSub : (Columns.TreeMachine.contents read sub).size ≤ S.card := model1 ▸ size.trans rep.size_le
      obtain ⟨wfP, szP⟩ := NeighborPayload.single_write_bound _ wfSub (NeighborPayload.pivot p l r)
      rw [← valP] at wfP szP
      obtain ⟨wfL, szL⟩ := NeighborPayload.patchTree_bound _ p true l wfP
      rw [← valL] at wfL szL
      have d1 := Nat.mul_le_mul_left Columns.TreeMachine.insertionRate (NeighborPayload.height_limit (n := S.card) wfSub (by omega))
      have d2 := Nat.mul_le_mul_left Columns.TreeMachine.insertionRate (NeighborPayload.height_limit (n := S.card) wfP (by omega))
      have d3 := Nat.mul_le_mul_left Columns.TreeMachine.insertionRate (NeighborPayload.height_limit (n := S.card) wfL (by omega))
      unfold NeighborPayload.patchRate
      have posH : 1 ≤ NeighborPayload.heightLimit S.card := positive
      nlinarith only [d1, d2, d3, posH]
    have hPatchPeak : max (m2.size + 2) (max (uP.size + 2) (uL.size + 2)) ≤ m2.size + 6 := by
      have s1 := putPiv.output_size
      have s2 := runL.output_size
      omega
    have patch := (Routine.seq_runs 0 putPiv (Routine.seq_runs 0 runL runR)).mono hPatchTime hPatchPeak
    have cut := Routine.seq_runs 0 look (Routine.seq_runs 0 trim patch)
    have sb0 : b0.size = m.size := congrArg (fun h => h.keys.card) mem0
    have sm2 := trim.output_size
    have dep := NeighborPayload.height_limit rep.wf (show T.size ≤ S.card + 3 from rep.size_le.trans (Nat.le_add_right ..))
    have search := Nat.mul_le_mul_left (WindowSearchMachine.pairRate true) dep
    have more : 2 * (S.card + 1).log2 + 1 ≤ NeighborPayload.heightLimit S.card := by
      have lg := (Nat.le_log2 (show S.card + 4 ≠ 0 by omega)).mpr
        ((Nat.log2_self_le (show S.card + 1 ≠ 0 by omega)).trans (show S.card + 1 ≤ S.card + 4 by omega))
      unfold NeighborPayload.heightLimit; omega
    have scan := Nat.mul_le_mul_right (dead.length + 1)
      (Nat.mul_le_mul_left (WindowErase.candidateRate + Columns.TreeMachine.deletionRate + 32) more)
    have cutRun : NeighborPayload.commitCut.Runs m uR
        (NeighborPayload.cutRate * NeighborPayload.heightLimit S.card * (dead.length + 1)) (m.size + 6) :=
      cut.mono (by
        unfold WindowErase.unit NeighborPayload.cutRate
        nlinarith only [search, scan, positive, Nat.mul_le_mul_left NeighborPayload.trimRate positive,
          Nat.zero_le ((WindowSearchMachine.pairRate true + NeighborPayload.trimRate + NeighborPayload.patchRate + 16) *
            NeighborPayload.heightLimit S.card * dead.length)]) (by omega)
    have flag_ : (Comparison.equal (R := 26) 2 15).target m = some false := by
      simp [Comparison.target, result, outside, nil_, BoundaryMachine.flag]
    have branch_ := Routine.branch_runs (P := Routine.skip 26 4) flag_ cutRun
    let u := uR.put 0 (uR.reg 20)
    have end_ := ((Merger.Physical.BridgeCode.assign (.copy 20 0) : NeighborPayload.WorkCode).sound 0 (show _ = some u from rfl)).1
    have whole := Routine.seq_runs 0 test (Routine.seq_runs 0 branch_ end_)
    have sb := cutRun.output_size
    have yes := (Incremental.bracket_correct rep p).mpr outside
    have hVal : Columns.TreeMachine.contents gR wR = (Incremental.addPoint T p).1 := by
      have hPub : Columns.TreeMachine.contents gR wR = (Incremental.publish T p).1 := by
        rw [valR, valL, valP, ← NeighborPayload.patch_sequence _ _ _ _ sep, model1]; rfl
      have yes' : (Incremental.bracket T p).1.above p = true := yes
      simpa only [Incremental.addPoint, yes', reduceIte] using hPub
    refine ⟨u, wR, jsR, gR, whole.mono ?_ ?_, rtR,
      mh ▸ (mem0 ▸ c₁).trans (chP.trans (chL.trans chR)), hVal, by omega, ?_⟩
    · simp only [AddPointMachine.removed, ite_eq_left outside]
      change AddPointMachine.visibleRate * (t.depth + 1) + 1 +
        (NeighborPayload.cutRate * NeighborPayload.heightLimit S.card * (dead.length + 1) + 1 + 1 + 1) ≤
        AddPointMachine.insertRate * NeighborPayload.heightLimit S.card * (dead.length + 1)
      unfold AddPointMachine.insertRate
      nlinarith [Nat.zero_le ((AddPointMachine.visibleRate + 8) * NeighborPayload.heightLimit S.card * dead.length)]
    · omega
    · change uR.heap.keys \ NeighborPayload.active wR jsR = _
      exact hKR.trans (hKL.trans (hKP.trans hKRem))
  · have flag_ : (Comparison.equal (R := 26) 2 15).target m = some true := by
      simp [Comparison.target, result, outside, nil_, BoundaryMachine.flag]
    have branch_ := Routine.branch_runs (Q := NeighborPayload.commitCut) flag_ (Routine.skip_runs m)
    let u := m.put 0 (m.reg 20)
    have end_ := ((Merger.Physical.BridgeCode.assign (.copy 20 0) : NeighborPayload.WorkCode).sound 0 (show _ = some u from rfl)).1
    have whole := Routine.seq_runs 0 test (Routine.seq_runs 0 branch_ end_)
    have no := mt (Incremental.bracket_correct rep p).mp outside
    have same : NeighborPayload.Change s.heap ids read t m.heap ids read t := by
      rw [mh]; exact NeighborPayload.Change.refl chain
    refine ⟨u, t, ids, read, whole.mono ?_ ?_, rt, same, by simp [Incremental.addPoint, no],
      Nat.le_add_right .., by simp [u, Store.put, mh]⟩
    · simp only [AddPointMachine.removed, ite_eq_right outside, Nat.zero_add, Nat.mul_one]
      change AddPointMachine.visibleRate * (t.depth + 1) + 1 + (0 + 1 + 1 + 1) ≤
        AddPointMachine.insertRate * NeighborPayload.heightLimit S.card
      unfold AddPointMachine.insertRate
      nlinarith [Nat.zero_le (NeighborPayload.cutRate * NeighborPayload.heightLimit S.card)]
    · omega

/-! ### Part 3: Commutation of `RecordFields.routine` and compositional `Lifted` API -/

private theorem fields_rename {R F G L₁ L₂ : ℕ} (f : Fin F → Fin G) (g : Fin L₁ → Fin L₂)
    (op : Instruction (Fin R) (Fin F) (Fin L₁)) :
    RecordFields.fields f (FingerTree.Code.Link.rename g op) =
      FingerTree.Code.Link.rename g (RecordFields.fields f op) := by
  cases op <;> rfl

private theorem fields_registers {R S F G L : ℕ} (f : Fin F → Fin G) (g : Fin R → Fin S)
    (op : Instruction (Fin R) (Fin F) (Fin L)) :
    RecordFields.fields f (op.registers g) = (RecordFields.fields f op).registers g := by
  cases op <;> rfl

private theorem fields_comp {R F G L : ℕ} (f : Fin F → Fin G)
    (c : Comparison R) (a b : Fin L) :
    RecordFields.fields f (c.instr a b) = c.instr a b := by
  cases c <;> rfl

theorem routine_seq {R F K : ℕ} (r : Fin R) (P Q : Routine R F) :
    RecordFields.routine (Routine.seq r P Q) K =
      Routine.seq r (RecordFields.routine P K) (RecordFields.routine Q K) := by
  cases P with | mk lp fp cp =>
  cases Q with | mk lq fq cq =>
  simp only [RecordFields.routine, Routine.seq]
  congr 1
  funext pc
  refine Fin.addCases (fun i => ?_) (fun i => ?_) pc
  · simp only [Fin.addCases_left]
    cases op : cp i <;> simp [RecordFields.fields, FingerTree.Code.Link.rename]
  · simp only [Fin.addCases_right, fields_rename]

theorem routine_bank {R F M K : ℕ} (P : Routine R F) :
    RecordFields.routine (P.bank M) K = (RecordFields.routine P K).bank M := by
  cases P with | mk lp fp cp =>
  simp only [RecordFields.routine, Routine.bank]
  congr 1
  funext pc
  exact fields_registers ..

theorem routine_branch {R F K : ℕ} (c : Comparison R)
    (P Q : Routine R F) :
    RecordFields.routine (Routine.branch c P Q) K =
      Routine.branch c (RecordFields.routine P K) (RecordFields.routine Q K) := by
  cases P with | mk lp fp cp =>
  cases Q with | mk lq fq cq =>
  simp only [RecordFields.routine, Routine.branch]
  congr 1
  funext pc
  refine Fin.cases ?_ (fun i => ?_) pc
  · simp [fields_comp]
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [fields_rename]

theorem routine_repeatWhile {R F K : ℕ} (c : Comparison R)
    (r : Fin R) (P : Routine R F) :
    RecordFields.routine (Routine.repeatWhile c r P) K =
      Routine.repeatWhile c r (RecordFields.routine P K) := by
  cases P with | mk lp fp cp =>
  simp only [RecordFields.routine, Routine.repeatWhile]
  congr 1
  funext pc
  refine Fin.cases ?_ (fun i => Fin.cases ?_ (fun j => ?_) i) pc
  · simp only [Fin.cases_zero, fields_comp]; rfl
  · simp only [Fin.cases_succ, Fin.cases_zero, RecordFields.fields]
  · simp only [Fin.cases_succ]
    cases op : cp j <;> simp [RecordFields.fields, FingerTree.Code.Link.rename]
    rfl

/-- A run of `P` that lifts to `F + K` fields leaving any extra map `e`
completely unchanged whenever `e` is blank strictly above `g`. -/
def Lifted (P : Routine R F) (K g : ℕ) (s t : Store R F) (k p : ℕ) : Prop :=
  ∀ e : Extra K, (∀ i, g < i → e i = fun _ => .nil) →
    (RecordFields.routine P K).Runs (RecordFields.store e s) (RecordFields.store e t) k p

theorem Lifted.mono {P : Routine R F} {K g s t k p k' p'}
    (h : Lifted P K g s t k p) (ht : k ≤ k') (hp : p ≤ p') : Lifted P K g s t k' p' :=
  fun e hb => (h e hb).mono ht hp

theorem Lifted.of_stable {P : Routine R F} (ok : RecordFields.Stable P)
    {K g s t k p} (run : P.Runs s t k p) : Lifted P K g s t k p :=
  fun e _ => ok.runs e run

theorem Lifted.of_growing {P : Routine R F} (ok : RecordFields.Growing P)
    {K g s t k p} (live : g ∈ s.heap.keys) (run : P.Runs s t k p) :
    Lifted P K g s t k p := by
  intro e blank
  have lift {a b : P.machine.State} {n c} (path : Trace P.machine a b n c)
      (hg : g ∈ a.heap.keys) :
      Trace (RecordFields.machine P.machine K) (RecordFields.state e a) (RecordFields.state e b) n c := by
    induction path with
    | refl a =>
      exact (Trace.refl (RecordFields.state e a)).weaken le_rfl
        (by change (RecordFields.heap e a.heap).keys.card ≤ _; rw [RecordFields.keys])
    | @step a b u n c taken _ ih =>
      have gt : g < a.fresh := Finset.le_sup (f := Nat.succ) hg
      have eq : stepExtra a e = e := by
        unfold stepExtra
        split <;> simp [RecordFields.cleared, ← blank _ gt, Function.update_eq_self]
      have hg' : g ∈ b.heap.keys := by
        by_cases alloc : ∃ r j, P.code a.pc = .alloc r j
        · obtain ⟨r, j, op⟩ := alloc
          simp [PointerMachine.step, Routine.machine, op] at taken
          subst b
          exact Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp hg)))
        · have plain : Arena.Plain (P.code a.pc) := by
            have h := ok a.pc
            cases op : P.code a.pc <;> simp_all [Arena.Plain, RecordFields.Allowed]
          rw [Arena.ordinary_keys taken plain]
          exact hg
      have ev := RecordFields.step e taken
      rw [eq] at ev
      exact (Trace.step ev (ih hg')).weaken le_rfl
        (by change max (RecordFields.heap e a.heap).keys.card c ≤ _; rw [RecordFields.keys])
    | weaken _ ht hp ih => exact (ih hg).weaken ht hp
  obtain ⟨j, halt, path⟩ := run
  exact ⟨j, by simp [RecordFields.routine, halt, RecordFields.fields], lift path live⟩

theorem Lifted.seq {P Q : Routine R F} {K g s m t k l p q} (r : Fin R)
    (h1 : Lifted P K g s m k p) (h2 : Lifted Q K g m t l q) :
    Lifted (Routine.seq r P Q) K g s t (k + 1 + l) (max p q) := by
  intro e hb
  rw [routine_seq]
  exact Routine.seq_runs r (h1 e hb) (h2 e hb)

theorem Lifted.bank {P : Routine R F} {K g M s t k p} (x : Fin M → Word)
    (h : Lifted P K g s t k p) :
    Lifted (P.bank M) K g (s.extend x) (t.extend x) k p := by
  intro e hb
  rw [routine_bank]
  exact (RecordFields.routine P K).bank_runs x (h e hb)

theorem Lifted.branch {P Q : Routine R F} {K g s t k p}
    (c : Comparison R) {b : Bool}
    (cond : c.target s = some b)
    (h : Lifted (if b then P else Q) K g s t k p) :
    Lifted (Routine.branch c P Q) K g s t (k + 1) p := by
  intro e hb
  rw [routine_branch]
  have cond' : c.target (RecordFields.store e s) = some b := by cases c <;> exact cond
  have hrun := h e hb
  have hsz : (RecordFields.store e s).size ≤ p := by
    cases b with
    | true => exact Routine.Runs.input_size hrun
    | false => exact Routine.Runs.input_size hrun
  cases b with
  | true =>
    exact (Routine.branch_runs (P := RecordFields.routine P K) (Q := RecordFields.routine Q K) cond' hrun).mono
      le_rfl (max_le hsz le_rfl)
  | false =>
    exact (Routine.branch_runs (P := RecordFields.routine P K) (Q := RecordFields.routine Q K) cond' hrun).mono
      le_rfl (max_le hsz le_rfl)

theorem Lifted.while_done {P : Routine R F} {K g s}
    (c : Comparison R) (r : Fin R)
    (cond : c.target s = some false) :
    Lifted (Routine.repeatWhile c r P) K g s s 1 s.size := by
  intro e _
  rw [routine_repeatWhile]
  have cond' : c.target (RecordFields.store e s) = some false := by cases c <;> exact cond
  have sz : (RecordFields.store e s).size = s.size := by simp [Store.size, RecordFields.store]
  exact sz ▸ Routine.while_done (reg := r) (body := RecordFields.routine P K) cond'

theorem Lifted.while_step {P : Routine R F} {K g s m t k l p q}
    (c : Comparison R) (r : Fin R)
    (cond : c.target s = some true)
    (h1 : Lifted P K g s m k p)
    (h2 : Lifted (Routine.repeatWhile c r P) K g m t l q) :
    Lifted (Routine.repeatWhile c r P) K g s t (k + 2 + l) (max (max s.size p) q) := by
  intro e hb
  rw [routine_repeatWhile]
  have cond' : c.target (RecordFields.store e s) = some true := by cases c <;> exact cond
  have sz : (RecordFields.store e s).size = s.size := by simp [Store.size, RecordFields.store]
  have rest := h2 e hb
  rw [routine_repeatWhile] at rest
  have hm : (RecordFields.store e m).size ≤ q := Routine.Runs.input_size rest
  exact (sz ▸ Routine.while_step cond' (h1 e hb) rest).mono le_rfl
    (max_le (le_max_left ..) ((max_le hm le_rfl).trans (le_max_right ..)))

private theorem arena_alloc_growing {R F : ℕ} (r : Fin R) :
    RecordFields.Growing (Arena.alloc (R := R) (F := F) r) := by
  have bp : RecordFields.Growing (Arena.blankPtr (R := R) (F := F) (Arena.port r)) := by
    intro i; fin_cases i <;> trivial
  exact bp.seq (RecordFields.script_effect true _ _) _

private theorem arena_release_stable {R F : ℕ} (r : Fin R) :
    RecordFields.Stable (Arena.release (R := R) (F := F) r) := by
  have fp : RecordFields.Stable (Arena.freePtr (R := R) (F := F) (Arena.port r)) := by
    intro i; fin_cases i <;> trivial
  exact (RecordFields.script_stable _ _).seq fp _

private theorem arena_sweepFrom_stable (R F : ℕ) (f : Fin (F + 2)) :
    RecordFields.Stable (Arena.sweepFrom R F f) := by
  intro i; fin_cases i <;> trivial

private theorem liftEmbed_arena (P : Routine R F) (K : ℕ) (B : Routine (R + 4) (F + 2))
    (i j : Fin P.labels) (pack : Fin B.labels → Arena.Label P)
    (enter : (Arena.program P).code (Arena.entry P i) = Arena.jump R (pack B.first))
    (live : ∀ l, B.code l ≠ .halt → (Arena.program P).code (pack l) = rename pack (B.code l))
    (halted : ∀ l, B.code l = .halt → (Arena.program P).code (pack l) = Arena.jump R (Arena.entry P j))
    {u v : Store (R + 4) (F + 2)} {k p} (e : Extra K)
    (lrun : (RecordFields.routine B K).Runs (RecordFields.store e u) (RecordFields.store e v) k p) :
    Trace (RecordFields.machine (Arena.program P).machine K)
      (RecordFields.state e ((Arena.program P).state (Arena.entry P i) u))
      (RecordFields.state e ((Arena.program P).state (Arena.entry P j) v)) (k + 2) p := by
  have hs := lrun.input_size
  have ht := lrun.output_size
  obtain ⟨last, done_, walk⟩ := lrun
  have jump1 : (RecordFields.machine (Arena.program P).machine K).step
      (RecordFields.state e ((Arena.program P).state (Arena.entry P i) u)) =
      some (RecordFields.state e ((Arena.program P).state (pack B.first) u)) := by
    have st := Arena.jump_step (Arena.program P) _ _ u enter
    have ev := RecordFields.step e st
    have eq : stepExtra ((Arena.program P).state (Arena.entry P i) u) e = e := by
      unfold stepExtra Routine.machine Routine.state
      simp only [enter, Arena.jump]
    rwa [eq] at ev
  have mid := Routine.lift_trace (RecordFields.routine B K)
    (RecordFields.routine (Arena.program P) K) pack (fun l hl => by
      have hl' : B.code l ≠ .halt := by
        intro h; apply hl; simp [RecordFields.routine, h, RecordFields.fields]
      have hlive := live l hl'
      exact (congrArg (RecordFields.fields (Fin.castAdd K)) hlive).trans (fields_rename ..)) walk
  have jump2 : (RecordFields.machine (Arena.program P).machine K).step
      (RecordFields.state e ((Arena.program P).state (pack last) v)) =
      some (RecordFields.state e ((Arena.program P).state (Arena.entry P j) v)) := by
    have done' : B.code last = .halt := by
      cases h : B.code last <;> simp_all [RecordFields.routine, RecordFields.fields]
    have st := Arena.jump_step (Arena.program P) _ _ v (halted last done')
    have ev := RecordFields.step e st
    have eq : stepExtra ((Arena.program P).state (pack last) v) e = e := by
      unfold stepExtra Routine.machine Routine.state
      simp only [halted last done', Arena.jump]
    rwa [eq] at ev
  have all_ := (Trace.step jump1 mid).then_ (Trace.step jump2 (.refl _))
  exact all_.weaken (by omega) (by
    change max (max (RecordFields.store e u).size p) (max (RecordFields.store e v).size (RecordFields.store e v).size) ≤ p
    omega)

private theorem liftEmbed_alloc (P : Routine R F) (K : ℕ) {i j r} (op : P.code i = .alloc r j)
    {u v : Store (R + 4) (F + 2)} {k p} (e : Extra K)
    (lrun : (RecordFields.routine (Arena.alloc (F := F) r) K).Runs (RecordFields.store e u) (RecordFields.store e v) k p) :
    Trace (RecordFields.machine (Arena.program P).machine K)
      (RecordFields.state e ((Arena.program P).state (Arena.entry P i) u))
      (RecordFields.state e ((Arena.program P).state (Arena.entry P j) v)) (k + 2) p := by
  apply liftEmbed_arena P K (Arena.alloc r) i j (Arena.allocPC P i r) _ _ _ e lrun
  · simp [Arena.entry, Arena.dispatch, Arena.body, op]; rfl
  · intro l hl; cases h : (Arena.alloc (F := F) r).code l <;> simp_all [Arena.allocPC, Arena.body] <;> rfl
  · intro l hl; simp [Arena.allocPC, Arena.body, hl, Arena.continuation, op]; rfl

private theorem liftEmbed_release (P : Routine R F) (K : ℕ) {i j r} (op : P.code i = .release r j)
    {u v : Store (R + 4) (F + 2)} {k p} (e : Extra K)
    (lrun : (RecordFields.routine (Arena.release (F := F) r) K).Runs (RecordFields.store e u) (RecordFields.store e v) k p) :
    Trace (RecordFields.machine (Arena.program P).machine K)
      (RecordFields.state e ((Arena.program P).state (Arena.entry P i) u))
      (RecordFields.state e ((Arena.program P).state (Arena.entry P j) v)) (k + 2) p := by
  apply liftEmbed_arena P K (Arena.release r) i j (Arena.releasePC P i r) _ _ _ e lrun
  · simp [Arena.entry, Arena.dispatch, Arena.body, op]; rfl
  · intro l hl; cases h : (Arena.release (F := F) r).code l <;> simp_all [Arena.releasePC, Arena.body] <;> rfl
  · intro l hl; simp [Arena.releasePC, Arena.body, hl, Arena.continuation, op]; rfl

private theorem arena_segment_lifted (P : Routine R F) (K g : ℕ) {D G a b} {s : Arena.Mem R F} {e0 xs}
    (old : Arena.View D (Protection.data (M := P.machine) a) s e0 xs)
    (guarded : Guard G (Protection.data a)) (covers : D ⊆ G) (hg : g ∈ D)
    (run : P.machine.step a = some b) :
    ∃ t f ys, Arena.View D (Protection.data b) t f ys ∧ (∀ i ∈ D, f i = e0 i) ∧
      ∀ e : Extra K, (∀ i, g < i → e i = fun _ => .nil) →
        Trace (RecordFields.machine (Arena.program P).machine K)
          (RecordFields.state e ((Arena.program P).state (Arena.entry P a.pc) s))
          (RecordFields.state e ((Arena.program P).state (Arena.entry P b.pc) t))
          18 (max a.heap.keys.card b.heap.keys.card) := by
  by_cases plain : Arena.Plain (P.code a.pc)
  · let t : Arena.Mem R F := (RecordFields.store e0 (Protection.data b)).extend s.extra
    have inst : (Arena.program P).code (Arena.entry P a.pc) =
        rename (Arena.entry P) ((Arena.ordinary P).code a.pc) := by
      change (Arena.program P).code (Arena.label P a.pc _) = _
      rw [Arena.at_label]
      cases op : P.code a.pc <;> simp [Arena.Plain, op] at plain <;>
        simp [Arena.body, Arena.dispatch, op] <;> rfl
    have step0 : (Arena.program P).machine.step ((Arena.program P).state (Arena.entry P a.pc) s) =
        some ((Arena.program P).state (Arena.entry P b.pc) t) := by
      have more := RecordFields.step e0 run
      have intact : stepExtra a e0 = e0 := by
        cases op : P.code a.pc <;> simp_all [stepExtra, Arena.Plain, Routine.machine]
      rw [intact] at more
      have base := (RecordFields.routine P 2).bank_step s.extra more
      have ev := Routine.lift_step_at (Arena.ordinary P) (Arena.program P) (Arena.entry P) base inst
      change (Arena.program P).machine.step ((Arena.program P).state (Arena.entry P a.pc) ((RecordFields.store e0 (Protection.data a)).extend s.extra)) =
        some ((Arena.program P).state (Arena.entry P b.pc) t) at ev
      rw [old.bank] at ev
      exact ev
    have keys := Arena.ordinary_keys run plain
    have model : Arena.View D (Protection.data b) t e0 xs :=
      ⟨⟨old.region.nodup, by simpa only [Protection.data, keys] using old.region.keys, old.region.thread⟩,
       rfl,
       by simp [t, Store.extend, RecordFields.store, Arena.port],
       by simpa only [t, Store.extend, Arena.head, Fin.addCases_right, Store.extra] using old.first,
       by simpa only [t, Store.extend, Arena.null, Fin.addCases_right, Store.extra] using old.zero⟩
    refine ⟨t, e0, xs, model, fun _ _ => rfl, ?_⟩
    intro e _
    have eq : stepExtra ((Arena.program P).state (Arena.entry P a.pc) s) e = e := by
      dsimp only [stepExtra, Routine.machine, Routine.state]
      rw [inst]
      cases op : P.code a.pc <;> simp [Arena.Plain, op] at plain <;>
        simp [Arena.ordinary, Routine.bank, RecordFields.routine, RecordFields.fields,
          Instruction.registers, rename, op]
    have ev := RecordFields.step e step0
    rw [eq] at ev
    have hs : (RecordFields.heap e s.heap).keys.card = a.heap.keys.card := by
      rw [RecordFields.keys, old.heap, RecordFields.keys]; rfl
    have ht : (RecordFields.heap e t.heap).keys.card = b.heap.keys.card := by
      rw [RecordFields.keys, model.heap, RecordFields.keys]; rfl
    exact (Trace.step ev (.refl _)).weaken (by omega) (by
      change max (RecordFields.heap e s.heap).keys.card (RecordFields.heap e t.heap).keys.card ≤ _
      rw [hs, ht])
  · cases op : P.code a.pc <;> simp [Arena.Plain, op] at plain
    · rename_i r j
      simp [PointerMachine.step, Routine.machine, op] at run
      subst b
      let k := a.heap.insert a.fresh (fun _ => Word.nil)
      let v := Arena.asHead s.reg r a.fresh
      let g' := Arena.inserted e0 xs a.fresh
      let t := Arena.wrap v g' k
      have liveD : D ⊆ a.heap.keys := covers.trans guarded.live
      obtain ⟨region, same⟩ := old.region.insert (fresh_not_mem a) (fun hi => fresh_not_mem a (liveD hi)) (fun _ => .nil)
      have native := Arena.alloc_runs s.reg e0 a.heap xs r old.region.resident old.first old.zero
      change (Arena.alloc r).Runs (Arena.wrap s.reg e0 a.heap) t 10 (a.heap.keys.card + 1) at native
      have shaped : Arena.wrap s.reg e0 a.heap = s := old.wrap_eq
      rw [shaped] at native
      have hgS : g ∈ s.heap.keys := by
        rw [old.heap, RecordFields.keys]; exact liveD hg
      refine ⟨t, g', a.fresh :: xs, ⟨region, rfl, ?_, Function.update_self .., ?_⟩, same, ?_⟩
      · intro d
        change Function.update (Function.update s.reg (Arena.port r) (.ptr a.fresh)) (Arena.head R) (.ptr a.fresh) (Arena.port d) =
          Function.update a.reg r (.ptr a.fresh) d
        rw [Function.update_of_ne (show Arena.port d ≠ Arena.head R from Arena.port_ne d 0)]
        by_cases eq : d = r
        · subst d; simp
        · rw [Function.update_of_ne eq, Function.update_of_ne (show Arena.port d ≠ Arena.port r from fun h => eq (Fin.castAdd_inj.mp h))]
          exact old.ports d
      · exact (Function.update_of_ne (Arena.extra_ne (by decide : (3 : Fin 4) ≠ 0)) ..).trans
          ((Function.update_of_ne (Arena.port_ne r 3).symm ..).trans old.zero)
      · intro e blank
        have lrun := Lifted.of_growing (arena_alloc_growing r) hgS native e blank
        have tr := liftEmbed_alloc P K op e lrun
        exact tr.weaken (by omega) (by
          change _ ≤ max _ (a.heap.insert a.fresh (fun _ => Word.nil)).keys.card
          rw [Arena.State_fresh_card]; exact le_max_right ..)
    · rename_i r j
      cases addr : a.reg r <;> simp [PointerMachine.step, Routine.machine, op, addr] at run
      rename_i k
      by_cases live : k ∈ a.heap <;> simp [guard, live] at run
      subst b
      have avoid := guarded.registers r
      change Avoid G (a.reg r) at avoid
      rw [addr, ptr_avoids] at avoid
      have mem := (old.region.mem k).mpr ⟨Finmap.mem_keys.mpr live, fun hi => avoid (covers hi)⟩
      obtain ⟨pre, post, rfl⟩ := List.append_of_mem mem
      let g' := Arena.unlinked e0 pre post
      let t := Arena.wrap (Arena.without s.reg pre post) g' (a.heap.erase k)
      obtain ⟨reg, same⟩ := old.region.erase
      have native := Arena.release_runs s.reg e0 a.heap pre post r k old.region.resident
        ((old.ports r).trans addr) old.first old.zero
      have shaped : Arena.wrap s.reg e0 a.heap = s := old.wrap_eq
      rw [shaped] at native
      refine ⟨t, g', pre ++ post, ⟨reg, rfl, ?_, Function.update_self .., ?_⟩, same, ?_⟩
      · intro d
        exact (Function.update_of_ne (Arena.port_ne d 0) ..).trans
          ((Function.update_of_ne (Arena.port_ne d 2) ..).trans
            ((Function.update_of_ne (Arena.port_ne d 1) ..).trans (old.ports d)))
      · exact (Function.update_of_ne (Arena.extra_ne (by decide : (3 : Fin 4) ≠ 0)) ..).trans
          ((Function.update_of_ne (Arena.extra_ne (by decide : (3 : Fin 4) ≠ 2)) ..).trans
            ((Function.update_of_ne (Arena.extra_ne (by decide : (3 : Fin 4) ≠ 1)) ..).trans old.zero))
      · intro e blank
        have lrun := Lifted.of_stable (arena_release_stable r) native e blank
        have tr := liftEmbed_release P K op e lrun
        exact tr.weaken le_rfl (le_max_left ..)

private theorem arena_trace_lifted (P : Routine R F) (K g : ℕ) {a b : P.machine.State}
    {k p D G s e0 xs}
    (walk : Trace P.machine a b k p)
    (old : Arena.View D (Protection.data a) s e0 xs)
    (guarded : Guard G (Protection.data a)) (covers : D ⊆ G) (hg : g ∈ D) :
    ∃ t f ys, Arena.View D (Protection.data b) t f ys ∧ Guard G (Protection.data b) ∧
      Same G (Protection.data a) (Protection.data b) ∧ (∀ i ∈ D, f i = e0 i) ∧
      ∀ e : Extra K, (∀ i, g < i → e i = fun _ => .nil) →
        Trace (RecordFields.machine (Arena.program P).machine K)
          (RecordFields.state e ((Arena.program P).state (Arena.entry P a.pc) s))
          (RecordFields.state e ((Arena.program P).state (Arena.entry P b.pc) t))
          (18 * k) p := by
  have init_size {M : PointerMachine} {x y : M.State} {n c} (w : Trace M x y n c) :
      x.heap.keys.card ≤ c := by
    induction w with
    | refl => exact le_rfl
    | step => exact le_max_left ..
    | weaken _ _ cap ih => exact ih.trans cap
  induction walk generalizing s e0 xs with
  | refl a =>
    refine ⟨s, e0, xs, old, guarded, fun _ _ => rfl, fun _ _ => rfl, fun e _ => ?_⟩
    have h : (RecordFields.heap e s.heap).keys.card = a.heap.keys.card := by
      rw [RecordFields.keys, old.heap, RecordFields.keys]; rfl
    exact (Trace.refl _).weaken (by simp) h.le
  | @step a b z k p st tail ih =>
    obtain ⟨t, f, ys, view, kept, first⟩ := arena_segment_lifted P K g old guarded covers hg st
    obtain ⟨mid, unchanged⟩ := Protection.step guarded st
    obtain ⟨u, h, zs, end_, closed, rest, last_, tr⟩ := ih view mid
    have cap := init_size tail
    refine ⟨u, h, zs, end_, closed, fun i hi => (rest i hi).trans (unchanged i hi),
      fun i hi => (last_ i hi).trans (kept i hi), fun e hb => ?_⟩
    exact ((first e hb).then_ (tr e hb)).weaken (by omega) (by omega)
  | weaken _ lower upper ih =>
    obtain ⟨t, f, ys, view, closed, same, kept, run⟩ := ih old guarded
    exact ⟨t, f, ys, view, closed, same, kept,
      fun e hb => (run e hb).weaken (Nat.mul_le_mul_left _ lower) upper⟩

private theorem arena_runs_lifted (P : Routine R F) (K g : ℕ) {a b : Store R F}
    {k p D G s e0 xs}
    (run : P.Runs a b k p)
    (old : Arena.View D a s e0 xs)
    (guarded : Guard G a) (covers : D ⊆ G) (hg : g ∈ D) :
    ∃ t f ys, Arena.View D b t f ys ∧ Guard G b ∧ Same G a b ∧ (∀ i ∈ D, f i = e0 i) ∧
      Lifted (Arena.program P) K g s t (18 * k) p ∧ (∀ i ∈ D, t.heap.lookup i = s.heap.lookup i) := by
  obtain ⟨j, halt, walk⟩ := run
  obtain ⟨t, f, ys, view, closed, same, kept, actual⟩ :=
    arena_trace_lifted P K g walk old guarded covers hg
  have haltP : (Arena.program P).code (Arena.entry P j) = .halt := by
    simp [Arena.entry, Arena.body, Arena.dispatch, Arena.ordinary, RecordFields.routine,
      Routine.bank, halt, RecordFields.fields, Instruction.registers, rename]; rfl
  refine ⟨t, f, ys, view, closed, same, kept, fun e hb =>
    ⟨Arena.entry P j, by simp [RecordFields.routine, haltP, RecordFields.fields], actual e hb⟩, ?_⟩
  intro i hi
  simp only [old.heap, view.heap, RecordFields.lookup, kept i hi]
  exact congrArg (Option.map (fun x => extend x (e0 i))) (same i (covers hi))

/-! ### Part 4: Lifting `SecondaryHeader.edit` above barrier `g` with exact active keys -/

private theorem trackedInsert_lifted {xs ids read t S} (K g : ℕ)
    (s : TrackedChain.State) (p : Point) (idx : TrackedChain.Index s.heap xs ids read t)
    (hexact : xs.toFinset = NeighborPayload.active t ids)
    (rep : Incremental.Rep (Columns.TreeMachine.contents read t) S) (fresh : p ∉ S)
    (ptr : s.reg (Arena.port 0) = Columns.TreeMachine.root t)
    (x : s.reg (Arena.port 1) = .scalar p.1) (y : s.reg (Arena.port 2) = .scalar p.2)
    (hd : s.reg (Arena.head 26) = Arena.front xs .nil) (zero : s.reg (Arena.null 26) = .nil)
    (hg : g ∈ TrackedChain.outside s.heap xs) :
    ∃ u ys js h w cost,
      Lifted TrackedChain.insertPoint K g s u cost (s.size + 6) ∧
      TrackedChain.Index u.heap ys js h w ∧
      ys.toFinset = NeighborPayload.active w js ∧
      Incremental.Rep (Columns.TreeMachine.contents h w) (insert p S) ∧
      u.reg (Arena.port 0) = Columns.TreeMachine.root w ∧
      u.reg (Arena.head 26) = Arena.front ys .nil ∧ u.reg (Arena.null 26) = .nil ∧
      ys.length ≤ xs.length + 6 ∧
      TrackedChain.outside u.heap ys = TrackedChain.outside s.heap xs ∧
      (∀ i ∈ TrackedChain.outside s.heap xs, u.heap.lookup i = s.heap.lookup i) ∧
      cost + TrackedChain.credit (Columns.TreeMachine.contents h w) (insert p S).card ≤
        TrackedChain.credit (Columns.TreeMachine.contents read t) S.card +
        TrackedChain.rate * logBudget S.card := by
  let a := TrackedChain.localStore (TrackedChain.scrub s)
  let D := TrackedChain.outside s.heap xs
  have start : a.size = s.size := by
    simp [a, TrackedChain.localStore, TrackedChain.scrub, ClearRegisters.clean, Store.size]
  have keep (i : Fin 26) (small : i.val < 3) : a.reg i = s.reg (Arena.port i) := by
    simp [a, TrackedChain.localStore, TrackedChain.scrub, ClearRegisters.clean, show ¬(3 ≤ i.val) by omega]
  obtain ⟨b, w, js, h, first, rt, change, model, _, hKeysB⟩ :=
    addPoint_step_keys a p idx.chain rep fresh
      ((keep 0 (by decide)).trans ptr) ((keep 1 (by decide)).trans x) ((keep 2 (by decide)).trans y)
  have rep' : Incremental.Rep (Columns.TreeMachine.contents h w) (insert p S) :=
    model ▸ Incremental.addPoint_correct rep fresh
  have time : AddPointMachine.insertRate * NeighborPayload.heightLimit S.card *
      (AddPointMachine.removed (Columns.TreeMachine.contents read t) S p + 1) +
      AddPointMachine.potential (Columns.TreeMachine.contents h w) (insert p S).card ≤
      AddPointMachine.potential (Columns.TreeMachine.contents read t) S.card +
      26 * AddPointMachine.factor * logBudget S.card := by
    rw [model, Finset.card_insert_of_notMem fresh]
    exact AddPointMachine.native_account rep p fresh
  obtain ⟨u, f, ys, view, guarded, _, _, actual, frame⟩ :=
    arena_runs_lifted AddPointMachine.step K g first (idx.view hd zero)
      (TrackedChain.safe_input idx p ptr x y) idx.covers hg
  have ph : Arena.project u.heap = b.heap := by rw [view.heap, Arena.project_heap]
  have foreign : D ⊆ b.heap.keys := Finset.Subset.trans idx.covers guarded.live
  have partition : TrackedChain.outside u.heap ys = D := by
    change u.heap.keys \ ys.toFinset = D
    rw [view.heap, RecordFields.keys, view.region.keys]
    exact Finset.sdiff_sdiff_eq_self foreign
  have hExactY : ys.toFinset = NeighborPayload.active w js := by
    rw [view.region.keys]
    change b.heap.keys \ D = NeighborPayload.active w js
    have hD : D = a.heap.keys \ NeighborPayload.active t ids := by
      simp [D, TrackedChain.outside, a, TrackedChain.localStore, TrackedChain.scrub,
        ClearRegisters.clean, hexact]
    rw [hD, ← hKeysB]
    have hSub : NeighborPayload.active w js ⊆ b.heap.keys :=
      Finset.union_subset change.chain.index.stored.live change.chain.catalog.live
    exact Finset.sdiff_sdiff_eq_self hSub
  have newIndex : TrackedChain.Index u.heap ys js h w :=
    ⟨ph ▸ change.chain, view.managed, hExactY.symm.subset⟩
  have init : Lifted ((ClearRegisters.code TrackedChain.scratch).code (Arena.head 26)) K g s
      (TrackedChain.scrub s) (2 * TrackedChain.scratch.length) s.size :=
    Lifted.of_stable (RecordFields.script_stable _ _) (ClearRegisters.runs s TrackedChain.scratch (Arena.head 26))
  have full := init.seq (Arena.head 26) actual
  have size : ys.length + D.card = b.size := by
    rw [← List.toFinset_card_of_nodup view.region.nodup, view.region.keys]
    exact Finset.card_sdiff_add_card_eq_card foreign
  have sz₀ : D.card + xs.length = s.size := by
    rw [← List.toFinset_card_of_nodup idx.managed.nodup]
    exact Finset.card_sdiff_add_card_eq_card idx.managed.live
  have sz₁ := first.output_size
  have charge := Nat.mul_le_mul_left 18 time
  have budget : 1 ≤ logBudget S.card := Nat.le_add_right 1 _
  let kStep := AddPointMachine.insertRate * NeighborPayload.heightLimit S.card *
    (AddPointMachine.removed (Columns.TreeMachine.contents read t) S p + 1)
  refine ⟨u, ys, js, h, w, 47 + 18 * kStep,
    full.mono (by change 46 + 1 + 18 * kStep ≤ _; omega) (by rw [start]; omega),
    newIndex, hExactY, rep', (view.ports 0).trans rt, view.first, view.zero, by omega, partition, frame, ?_⟩
  unfold TrackedChain.rate TrackedChain.credit
  change 18 * (kStep + _) ≤ _ at charge
  nlinarith only [charge, Nat.mul_le_mul_left 47 budget]

private theorem insertChart_lifted {s : InputRows.Mem} {c : ResidentBase.Chart} {S} (K g : ℕ)
    (old : ResidentBase.ChartAt s c S)
    (hexact : c.rows.toFinset = NeighborPayload.active c.tree c.ids)
    (p : Point) (fresh : p ∉ S)
    (x : s.reg 1 = .scalar p.1) (y : s.reg 2 = .scalar p.2)
    (hg : g ∈ ResidentBase.outside s c) :
    ∃ u b k,
      Lifted ResidentBase.insertChart K g s u k (s.size + 6) ∧
      ResidentBase.ChartAt u b (insert p S) ∧
      b.rows.toFinset = NeighborPayload.active b.tree b.ids ∧
      b.rows.length ≤ c.rows.length + 6 ∧
      ResidentBase.outside u b = ResidentBase.outside s c ∧
      (∀ i ∈ ResidentBase.outside s c, u.heap.lookup i = s.heap.lookup i) ∧
      (∀ i : Fin 37, 30 ≤ i.val → u.reg i = s.reg i) ∧
      k + b.credit (insert p S) ≤ c.credit S + TrackedChain.rate * logBudget S.card := by
  obtain ⟨v, rows, ids, read, tree, k, run, idx, hex, rep, root, head, zero, len, foreign, frame, time⟩ :=
    trackedInsert_lifted K g (s.base (K := 7)) p old.index hexact old.geometry fresh old.root x y old.head old.zero hg
  let u := v.extend (s.extra (K := 7))
  have lift := run.bank (s.extra (K := 7))
  rw [Store.extend_base] at lift
  have low (i : Fin 30) : u.reg (Fin.castAdd 7 i) = v.reg i := by simp [u, Store.extend]
  exact ⟨u, ⟨rows, ids, read, tree⟩, k, lift,
    ⟨idx, rep, (low 0).trans root, (low 26).trans head, (low 29).trans zero⟩,
    hex, len, foreign, frame, NeighborPayload.bank_high (K := 7) s v, time⟩

private theorem inputPush_growing : RecordFields.Growing InputRows.push := by
  have bp : RecordFields.Growing (Arena.blankPtr (R := 33) (F := 4) 31) := by
    intro i; fin_cases i <;> trivial
  exact bp.seq (RecordFields.script_effect true _ _) _

private theorem insertPoint_lifted {s : InputRows.Mem} {xs c} (K g : ℕ)
    (old : ResidentBase.BaseAt s xs c)
    (hexact : c.rows.toFinset = NeighborPayload.active c.tree c.ids)
    (p : Point) (fresh : p ∉ InputRows.points xs)
    (x : s.reg 1 = .scalar p.1) (y : s.reg 2 = .scalar p.2)
    (hgLive : g ∈ s.heap.keys) (hgOut : g ∉ ResidentBase.footprint xs c) :
    ∃ u a b k,
      Lifted ResidentBase.insertPoint K g s u k (s.size + 7) ∧
      ResidentBase.BaseAt u (⟨a, p⟩ :: xs) b ∧
      b.rows.toFinset = NeighborPayload.active b.tree b.ids ∧
      b.rows.length ≤ c.rows.length + 6 ∧
      u.heap.keys \ ResidentBase.footprint (⟨a, p⟩ :: xs) b =
        s.heap.keys \ ResidentBase.footprint xs c ∧
      (∀ i ∈ s.heap.keys, i ∉ ResidentBase.footprint xs c →
        u.heap.lookup i = s.heap.lookup i ∧ i ∉ ResidentBase.footprint (⟨a, p⟩ :: xs) b) ∧
      k + b.credit (insert p (InputRows.points xs)) ≤
        c.credit (InputRows.points xs) + (TrackedChain.rate + 11) * logBudget (InputRows.points xs).card := by
  let a := s.heap.keys.sup Nat.succ
  let b : InputRows.Mem :=
    ⟨Function.update (Function.update s.reg 31 (.ptr a)) 30 (.ptr a),
     s.heap.insert a (InputRows.row p (InputRows.front xs))⟩
  obtain ⟨push, list, miss⟩ := InputRows.push_runs s p xs old.list fresh old.first x y
  change a ∉ s.heap.keys at miss
  have pushL : Lifted InputRows.push K g s b 10 (s.size + 1) :=
    Lifted.of_growing inputPush_growing hgLive push
  have prev (i) (hi : i ∈ s.heap.keys) : b.heap.lookup i = s.heap.lookup i :=
    Finmap.lookup_insert_of_ne _ (fun eq => miss (eq ▸ hi))
  have model : ResidentBase.ChartAt b c (InputRows.points xs) :=
    old.chart.move (fun i hi => prev i (old.chart.index.managed.live (List.mem_toFinset.mpr hi))) rfl rfl rfl
  have hgB : g ∈ ResidentBase.outside b c := by
    refine Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp hgLive))), ?_⟩
    exact fun h => hgOut (Finset.mem_union_right _ h)
  obtain ⟨u, d, k, run, chart, hexD, len, eq, frame, ports, time⟩ :=
    insertChart_lifted K g model hexact p fresh x y hgB
  have apart : Disjoint (InputRows.names (⟨a, p⟩ :: xs)) c.rows.toFinset := by
    rw [InputRows.names_cons, Finset.disjoint_insert_left]
    exact ⟨fun hi => miss (old.chart.index.managed.live hi), old.apart⟩
  have protected_ (i) (hi : i ∈ InputRows.names (⟨a, p⟩ :: xs)) : i ∈ ResidentBase.outside b c :=
    Finset.mem_sdiff.mpr ⟨list.cells.live hi, Finset.disjoint_left.mp apart hi⟩
  have off {i} (hi : i ∈ ResidentBase.outside b c) : i ∉ d.rows.toFinset :=
    (Finset.mem_sdiff.mp (show i ∈ ResidentBase.outside u d from eq ▸ hi)).2
  have next := list.mono (fun i hi => frame i (protected_ i hi))
  have actual := pushL.seq 29 run
  have cap : b.size ≤ s.size + 1 := push.output_size
  refine ⟨u, a, d, 10 + 1 + k, actual.mono le_rfl (by omega),
    ⟨next, (ports 30 (by decide)).trans (by simp [b, InputRows.front]),
      by simpa only [InputRows.points_cons] using chart,
      Finset.disjoint_left.mpr (fun i hi => off (protected_ i hi))⟩,
    hexD, len, ?_, ?_, ?_⟩
  · have keys : b.heap.keys = insert a s.heap.keys := by ext; simp [b, Finmap.mem_keys]
    have part := eq
    change u.heap.keys \ d.rows.toFinset = b.heap.keys \ c.rows.toFinset at part
    rw [keys] at part
    ext i
    have local_ := Finset.ext_iff.mp part i
    simp only [Finset.mem_sdiff, ResidentBase.footprint, Finset.mem_union, InputRows.names_cons, Finset.mem_insert] at *
    grind
  · intro i live outside_
    have old_ : i ∉ InputRows.names xs ∧ i ∉ c.rows.toFinset := by
      simpa [ResidentBase.footprint, not_or] using outside_
    have framing : i ∈ ResidentBase.outside b c :=
      Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp live))), old_.2⟩
    have gone : i ≠ a := fun eq => miss (eq ▸ live)
    refine ⟨(frame i framing).trans (prev i live), ?_⟩
    simp only [ResidentBase.footprint, InputRows.names_cons, Finset.mem_union, Finset.mem_insert]
    exact fun hh => hh.elim (fun hin => hin.elim gone old_.1) (off framing)
  · have pos : 1 ≤ logBudget (InputRows.points xs).card := Nat.le_add_right 1 _
    nlinarith only [time, Nat.mul_le_mul_left 11 pos]

private theorem prepare_stable : RecordFields.Stable ResidentBase.prepare :=
  ((arena_sweepFrom_stable 26 4 (Arena.after 4)).bank 7).seq (RecordFields.script_stable _ _) _

private theorem discard_stable : RecordFields.Stable ResidentBase.discard := by
  intro i; fin_cases i <;> trivial

private theorem scan_lifted (K g : ℕ) (s : InputRows.Mem) (xs done_ : List InputRows.Cell)
    (c : ResidentBase.Chart) (p : Point) (N : ℕ)
    (st : ResidentBase.ScanAt s xs done_ c p)
    (hexact : c.rows.toFinset = NeighborPayload.active c.tree c.ids)
    (total : xs.length + done_.length ≤ N)
    (hgLive : g ∈ s.heap.keys) (hgOut : g ∉ ResidentBase.occupied xs done_ c) :
    ∃ t kept d k,
      Lifted ResidentBase.scan K g s t k (s.size + 6 * xs.length) ∧
      ResidentBase.BaseAt t kept d ∧
      d.rows.toFinset = NeighborPayload.active d.tree d.ids ∧
      InputRows.points kept = InputRows.points done_ ∪ (InputRows.points xs).erase p ∧
      ResidentBase.Frame s t (ResidentBase.occupied xs done_ c) (ResidentBase.footprint kept d) ∧
      d.rows.length ≤ 6 * kept.length ∧
      k + d.credit (InputRows.points kept) ≤
        c.credit (InputRows.points done_) + ResidentBase.passRate * logBudget N * xs.length + 1 := by
  induction xs generalizing s done_ c with
  | nil =>
    have no : ResidentBase.test.target s = some false := by
      simp [ResidentBase.test, Comparison.target, st.flag,
        InputRows.front, ResidentBase.marker, st.base.chart.zero]
    refine ⟨s, done_, c, 1, (Lifted.while_done ResidentBase.test 29 no).mono le_rfl (by simp),
      st.base, hexact, by simp, ?_, st.bound, by simp; omega⟩
    refine ⟨?_, by simp [ResidentBase.occupied]⟩
    intro i _ miss
    exact ⟨rfl, by simpa [ResidentBase.occupied] using miss⟩
  | cons a xs ih =>
    have yes : ResidentBase.test.target s = some true := by
      simp [ResidentBase.test, Comparison.target, st.flag,
        InputRows.front, ResidentBase.marker, st.base.chart.zero]
    let b := ResidentBase.loaded s a xs
    have load_ : Lifted (ResidentBase.readCell.code 29) K g s b 6 s.size :=
      Lifted.of_stable (RecordFields.script_stable _ _)
        (ResidentBase.readCell.sound 29 (ResidentBase.read_exec st.cursor st.pendingList.cells.1)).1
    have hChoice : ∃ t d k,
        Lifted ResidentBase.choose K g b t k (b.size + 6) ∧
        ResidentBase.ScanAt (ResidentBase.advanced t) xs (ResidentBase.output p a done_) d p ∧
        d.rows.toFinset = NeighborPayload.active d.tree d.ids ∧
        ResidentBase.Frame b t (ResidentBase.occupied (a :: xs) done_ c)
          (ResidentBase.occupied xs (ResidentBase.output p a done_) d) ∧
        k + d.credit (InputRows.points (ResidentBase.output p a done_)) ≤
          c.credit (InputRows.points done_) +
            (TrackedChain.rate + 8) * logBudget (InputRows.points done_).card := by
      by_cases eq : a.point = p
      · have b1 : (Comparison.equal (R := 37) 1 33).target b = some true := by
          simp [Comparison.target, b, ResidentBase.loaded, Store.put, eq, st.x]
        have b2 : (Comparison.equal (R := 37) 2 34).target b = some true := by
          simp [Comparison.target, b, ResidentBase.loaded, Store.put, eq, st.y]
        let t0 : InputRows.Mem := ⟨b.reg, b.heap.erase a.addr⟩
        have actual := Arena.freePtr_runs (R := 33) (F := 4) b 31 st.cursor
          (Finmap.mem_of_lookup_eq_some st.pendingList.cells.1)
        have ldisc : Lifted ResidentBase.discard K g b t0 1 b.size :=
          Lifted.of_stable discard_stable actual
        have lch : Lifted ResidentBase.choose K g b t0 3 (b.size + 6) :=
          (Lifted.branch (P := Routine.branch (.equal 2 34) ResidentBase.discard ResidentBase.retain)
            (Q := ResidentBase.retain) (.equal 1 33) b1
            (Lifted.branch (P := ResidentBase.discard) (Q := ResidentBase.retain) (.equal 2 34) b2 ldisc)).mono
            le_rfl (by omega)
        obtain ⟨list, miss, _⟩ := ResidentBase.Input_tail st.pendingList
        obtain ⟨outside_, apart⟩ := ResidentBase.split_apart st.apart
        obtain ⟨_, fresh⟩ := ResidentBase.split_fresh st.fresh
        have keep (i) (ne : i ≠ a.addr) : t0.heap.lookup i = b.heap.lookup i := Finmap.lookup_erase_ne ne
        have base : ResidentBase.BaseAt t0 done_ c :=
          ⟨st.base.list.mono (fun i hi => keep i (fun e => outside_ (Finset.mem_union_left _ (e ▸ hi)))),
           st.base.first,
           st.base.chart.move (fun i hi => keep i (fun e => outside_ (Finset.mem_union_right _ (e ▸ List.mem_toFinset.mpr hi)))) rfl rfl rfl,
           st.base.apart⟩
        have pending := list.mono (fun i hi => keep i (fun e => miss (e ▸ hi)))
        have out : ResidentBase.output p a done_ = done_ := by simp [ResidentBase.output, eq]
        refine ⟨t0, c, 3, lch,
          by rw [out]; exact ResidentBase.advanced_state base pending apart fresh rfl st.x st.y st.bound,
          hexact, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · intro i _ unseen
            have off : i ≠ a.addr ∧ i ∉ ResidentBase.occupied xs done_ c := by
              simpa [ResidentBase.occupied, InputRows.names_cons, not_or, and_assoc] using unseen
            exact ⟨keep _ off.1, by rw [out]; exact off.2⟩
          · rw [out]; ext i
            simp only [t0, Finmap.keys_erase, Finset.mem_sdiff, Finset.mem_erase,
              ResidentBase.occupied, InputRows.names_cons, Finset.mem_union, Finset.mem_insert]
            tauto
        · rw [out]
          have pos : 1 ≤ logBudget (InputRows.points done_).card := Nat.le_add_right 1 _
          nlinarith only [pos, Nat.zero_le (TrackedChain.rate * logBudget (InputRows.points done_).card)]
      · let b1 := ResidentBase.linked b a done_
        obtain ⟨list, miss, missPt⟩ := ResidentBase.Input_tail st.pendingList
        obtain ⟨outside_, apart⟩ := ResidentBase.split_apart st.apart
        obtain ⟨newPt, fresh⟩ := ResidentBase.split_fresh st.fresh
        have away : a.addr ∉ InputRows.names done_ ∧ a.addr ∉ c.rows.toFinset := by
          simpa [ResidentBase.footprint, not_or] using outside_
        have keep (i) (ne : i ≠ a.addr) : b1.heap.lookup i = b.heap.lookup i :=
          Finmap.lookup_insert_of_ne _ ne
        have vb := st.base.chart.move (t := b1)
          (fun i hi => keep i (fun e => away.2 (e ▸ List.mem_toFinset.mpr hi))) rfl rfl rfl
        have pending := list.mono (fun i hi => keep i (fun e => miss (e ▸ hi)))
        have doneList := st.base.list.mono (fun i hi => keep i (fun e => away.1 (e ▸ hi)))
        have joined : InputRows.ListRep b1.heap (a :: done_) :=
          doneList.cons (Finmap.lookup_insert _) away.1 newPt
        have dis : Disjoint (InputRows.names (a :: done_)) c.rows.toFinset := by
          rw [InputRows.names_cons, Finset.disjoint_insert_left]; exact ⟨away.2, st.base.apart⟩
        have pendDis := Finset.disjoint_union_right.mp
          (show Disjoint (InputRows.names xs) (InputRows.names done_ ∪ c.rows.toFinset) from apart)
        have pendChart (i) (hi : i ∈ InputRows.names xs) : i ∈ ResidentBase.outside b1 c :=
          Finset.mem_sdiff.mpr ⟨pending.cells.live hi, Finset.disjoint_left.mp pendDis.2 hi⟩
        have doneChart (i) (hi : i ∈ InputRows.names (a :: done_)) : i ∈ ResidentBase.outside b1 c :=
          Finset.mem_sdiff.mpr ⟨joined.cells.live hi, Finset.disjoint_left.mp dis hi⟩
        have hgB1 : g ∈ ResidentBase.outside b1 c := by
          refine Finset.mem_sdiff.mpr ⟨?_, fun h => hgOut (Finset.mem_union_right _ (Finset.mem_union_right _ h))⟩
          exact Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp hgLive)))
        obtain ⟨u, d, k, run, model, hexD, len, eqOut, frame, ports, time⟩ :=
          insertChart_lifted K g vb hexact a.point newPt rfl rfl hgB1
        have off {i} (hi : i ∈ ResidentBase.outside b1 c) : i ∉ d.rows.toFinset :=
          (Finset.mem_sdiff.mp (show i ∈ ResidentBase.outside u d from eqOut ▸ hi)).2
        have joined' := joined.mono (fun i hi => frame i (doneChart i hi))
        have pend' := pending.mono (fun i hi => frame i (pendChart i hi))
        have base : ResidentBase.BaseAt u (a :: done_) d :=
          ⟨joined', (ports 30 (by decide)).trans (by simp [b1, ResidentBase.linked, InputRows.front]),
           by simpa only [InputRows.points_cons] using model,
           Finset.disjoint_left.mpr (fun i hi => off (doneChart i hi))⟩
        have apart' : Disjoint (InputRows.names xs) (ResidentBase.footprint (a :: done_) d) := by
          rw [ResidentBase.footprint, InputRows.names_cons, Finset.disjoint_union_right, Finset.disjoint_insert_right]
          exact ⟨⟨miss, pendDis.1⟩, Finset.disjoint_left.mpr (fun i hi => off (pendChart i hi))⟩
        have fresh' : Disjoint (InputRows.points xs) (InputRows.points (a :: done_)) := by
          rw [InputRows.points_cons, Finset.disjoint_insert_right]; exact ⟨missPt, fresh⟩
        have step := ResidentBase.advanced_state base pend' apart' fresh'
          ((ports 32 (by decide)).trans rfl) ((ports 33 (by decide)).trans st.x)
          ((ports 34 (by decide)).trans st.y) (by simp; have := st.bound; omega)
        have ev := ResidentBase.link_exec (s := b) st.cursor st.base.first st.pendingList.cells.1
        have ⟨attach, sz⟩ := ResidentBase.relink.sound 29 ev
        have lret : Lifted ResidentBase.retain K g b u (5 + k) (b.size + 6) :=
          ((Lifted.of_stable (RecordFields.script_stable _ _) attach).seq 29 run).mono
            le_rfl (by change b1.size = b.size at sz; omega)
        have lch : Lifted ResidentBase.choose K g b u (5 + k + 2) (b.size + 6) := by
          by_cases hx : a.point.1 = p.1
          · have hy : a.point.2 ≠ p.2 := fun h => eq (Prod.ext hx h)
            have c1 : (Comparison.equal (R := 37) 1 33).target b = some true := by
              simp [Comparison.target, b, ResidentBase.loaded, Store.put, hx, st.x]
            have c2 : (Comparison.equal (R := 37) 2 34).target b = some false := by
              simp [Comparison.target, b, ResidentBase.loaded, Store.put, hy, st.y]
            exact (Lifted.branch (P := Routine.branch (.equal 2 34) ResidentBase.discard ResidentBase.retain)
              (Q := ResidentBase.retain) (.equal 1 33) c1
              (Lifted.branch (P := ResidentBase.discard) (Q := ResidentBase.retain) (.equal 2 34) c2 lret)).mono
              (by omega) le_rfl
          · have c1 : (Comparison.equal (R := 37) 1 33).target b = some false := by
              simp [Comparison.target, b, ResidentBase.loaded, Store.put, hx, st.x]
            exact (Lifted.branch (P := Routine.branch (.equal 2 34) ResidentBase.discard ResidentBase.retain)
              (Q := ResidentBase.retain) (.equal 1 33) c1 lret).mono (by omega) le_rfl
        have out : ResidentBase.output p a done_ = a :: done_ := by simp [ResidentBase.output, eq]
        refine ⟨u, d, 5 + k + 2, lch, by rwa [out], hexD, ?_, ?_⟩
        · refine ⟨?_, ?_⟩
          · intro i live unseen
            have free : i ≠ a.addr ∧ i ∉ InputRows.names xs ∧ i ∉ InputRows.names done_ ∧ i ∉ c.rows.toFinset := by
              simpa [ResidentBase.occupied, ResidentBase.footprint, not_or, and_assoc] using unseen
            have inside : i ∈ ResidentBase.outside b1 c :=
              Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp live))), free.2.2.2⟩
            refine ⟨(frame _ inside).trans (keep _ free.1), ?_⟩
            simpa [out, ResidentBase.occupied, ResidentBase.footprint, not_or, and_assoc] using
              And.intro free.1 (And.intro free.2.1 (And.intro free.2.2.1 (off inside)))
          · have keys : b1.heap.keys = b.heap.keys := by
              ext i; simp [b1, ResidentBase.linked, Finmap.mem_keys]
              intro e; exact e ▸ Finmap.mem_of_lookup_eq_some st.pendingList.cells.1
            have part := eqOut
            change u.heap.keys \ d.rows.toFinset = b1.heap.keys \ c.rows.toFinset at part
            rw [keys] at part
            rw [out]
            ext i
            have local_ := Finset.ext_iff.mp part i
            simp only [Finset.mem_sdiff, ResidentBase.occupied, ResidentBase.footprint,
              Finset.mem_union, InputRows.names_cons, Finset.mem_insert] at local_ ⊢
            constructor
            · rintro ⟨hu, hno⟩
              have hnd : i ∉ d.rows.toFinset := fun hd => hno (.inr (.inr hd))
              obtain ⟨hb, hnc⟩ := local_.mp ⟨hu, hnd⟩
              refine ⟨hb, ?_⟩
              rintro (h1 | h2 | h3)
              · rcases h1 with rfl | hxs
                · exact hno (.inr (.inl (.inl rfl)))
                · exact hno (.inl hxs)
              · exact hno (.inr (.inl (.inr h2)))
              · exact hnc h3
            · rintro ⟨hb, hno⟩
              have hnc : i ∉ c.rows.toFinset := fun hc => hno (.inr (.inr hc))
              obtain ⟨hu, hnd⟩ := local_.mpr ⟨hb, hnc⟩
              refine ⟨hu, ?_⟩
              rintro (hxs | (rfl | hdone) | hd)
              · exact hno (.inl (.inr hxs))
              · exact hno (.inl (.inl rfl))
              · exact hno (.inr (.inl hdone))
              · exact hnd hd
        · rw [out, InputRows.points_cons]
          have pos : 1 ≤ logBudget (InputRows.points done_).card := Nat.le_add_right 1 _
          nlinarith only [time, pos]
    obtain ⟨u, d, k, lch, next, hexD, fr, charge⟩ := hChoice
    have finish : Lifted (ResidentBase.advance.code 29) K g u (ResidentBase.advanced u) 4 u.size :=
      Lifted.of_stable (RecordFields.script_stable _ _)
        (ResidentBase.advance.sound 29 (ResidentBase.advance_exec u next.base.chart.zero)).1
    have uSize : u.size ≤ s.size + 6 := by
      have r0 := lch (fun _ => fun _ => .nil) (fun _ _ => rfl)
      have := r0.output_size
      simpa [Store.size, RecordFields.store, b, ResidentBase.loaded, Store.put] using this
    have lbody : Lifted ResidentBase.body K g s (ResidentBase.advanced u) (12 + k) (s.size + 6) :=
      (load_.seq 29 (lch.seq 29 finish)).mono
        (by omega)
        (by simp [b, ResidentBase.loaded, Store.size, Store.put] at uSize ⊢; omega)
    have frS : ResidentBase.Frame s (ResidentBase.advanced u)
        (ResidentBase.occupied (a :: xs) done_ c)
        (ResidentBase.occupied xs (ResidentBase.output p a done_) d) := ⟨fr.kept, fr.keys⟩
    have hgNext : g ∈ (ResidentBase.advanced u).heap.keys ∧
        g ∉ ResidentBase.occupied xs (ResidentBase.output p a done_) d := by
      obtain ⟨same, miss⟩ := frS.kept g hgLive hgOut
      obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hgLive
      exact ⟨Finmap.mem_of_lookup_eq_some (same.trans rd), miss⟩
    have sz : xs.length + (ResidentBase.output p a done_).length ≤ N := by
      by_cases eq : a.point = p <;> simp [ResidentBase.output, eq] <;> simp at total <;> omega
    obtain ⟨v, kept, f, j, tail, final_, hexF, points, rest, bound, time⟩ :=
      ih (ResidentBase.advanced u) (ResidentBase.output p a done_) d next hexD sz hgNext.1 hgNext.2
    have all_ := Lifted.while_step ResidentBase.test 29 yes lbody tail
    have hgCard : (InputRows.points done_).card ≤ N := by
      rw [ResidentBase.points_card st.base.list]; simp at total; omega
    have logged := Nat.mul_le_mul_left (TrackedChain.rate + 20) (Rebuild.logBudget_mono hgCard)
    have positive : 1 ≤ logBudget N := Nat.le_add_right 1 _
    have charge' : (12 + k) + d.credit (InputRows.points (ResidentBase.output p a done_)) ≤
        c.credit (InputRows.points done_) + (TrackedChain.rate + 20) * logBudget (InputRows.points done_).card := by
      have pos : 1 ≤ logBudget (InputRows.points done_).card := Nat.le_add_right 1 _
      nlinarith only [charge, pos]
    refine ⟨v, kept, f, (12 + k) + 2 + j, all_.mono le_rfl (by
      have : (ResidentBase.advanced u).size = u.size := rfl
      simp [List.length_cons]; omega), final_, hexF, points.trans (ResidentBase.after_points ..),
      frS.trans rest, bound, ?_⟩
    simp only [List.length_cons, Nat.mul_add, Nat.mul_one]
    unfold ResidentBase.passRate at *
    nlinarith only [time, charge', logged, positive]

private theorem delete_lifted (K g : ℕ) {s : InputRows.Mem} {xs c}
    (old : ResidentBase.BaseAt s xs c) (p : Point) (compact : c.rows.length ≤ 6 * xs.length)
    (x : s.reg 1 = .scalar p.1) (y : s.reg 2 = .scalar p.2)
    (hgLive : g ∈ s.heap.keys) (hgOut : g ∉ ResidentBase.footprint xs c) :
    ∃ t kept d k,
      Lifted ResidentBase.rebuild K g s t k (s.size + 6 * xs.length) ∧
      ResidentBase.BaseAt t kept d ∧
      d.rows.toFinset = NeighborPayload.active d.tree d.ids ∧
      InputRows.points kept = (InputRows.points xs).erase p ∧
      ResidentBase.Frame s t (ResidentBase.footprint xs c) (ResidentBase.footprint kept d) ∧
      d.rows.length ≤ 6 * kept.length ∧
      k + d.credit (InputRows.points kept) ≤
        ResidentBase.deleteRate * (1 + xs.length) * logBudget xs.length := by
  obtain ⟨v, start, st, frame⟩ := ResidentBase.prepare_runs old p x y
  have startL := Lifted.of_stable (K := K) (g := g) prepare_stable start
  obtain ⟨sameG, missG⟩ := frame.kept g hgLive hgOut
  obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hgLive
  have hgV : g ∈ v.heap.keys := Finmap.mem_of_lookup_eq_some (sameG.trans rd)
  have hexEmpty : ResidentBase.emptyChart.rows.toFinset =
      NeighborPayload.active ResidentBase.emptyChart.tree ResidentBase.emptyChart.ids := by
    simp [ResidentBase.emptyChart, NeighborPayload.active, Columns.TreeMachine.names]
  obtain ⟨t, kept, d, k, run, rep, hexD, points, keep, retained, time⟩ :=
    scan_lifted K g v xs [] ResidentBase.emptyChart p xs.length st hexEmpty (by simp) hgV missG
  have all_ := startL.seq 29 run
  have cap := start.output_size
  have budget : 1 ≤ logBudget xs.length := Nat.le_add_right 1 _
  refine ⟨t, kept, d, _, all_.mono le_rfl (by omega), rep, hexD, by simpa using points,
    frame.trans keep, retained, ?_⟩
  simp only [InputRows.points_nil, ResidentBase.empty_credit, zero_add] at time
  unfold ResidentBase.deleteRate
  nlinarith only [time, compact, budget, Nat.mul_le_mul_left (24 * xs.length + 17) budget,
    Nat.zero_le (ResidentBase.passRate * logBudget xs.length)]

private theorem residentEdit_lifted (K g : ℕ) {s : InputRows.Mem} (v : Image)
    (old : ResidentBase.Stored s.heap v)
    (hexact : v.chart.rows.toFinset = NeighborPayload.active v.chart.tree v.chart.ids)
    (erase : Bool) (p : Point) (ok : ResidentBase.legal erase p v.points)
    (root : s.reg 0 = v.root) (head : s.reg 26 = v.head)
    (zero : s.reg 29 = .nil) (list : s.reg 30 = v.list)
    (x : s.reg 1 = .scalar p.1) (y : s.reg 2 = .scalar p.2)
    (hgLive : g ∈ s.heap.keys) (hgOut : g ∉ v.rows) :
    ∃ t w k,
      Lifted (ResidentBase.edit erase) K g s t k (s.size + 7 + 6 * v.points.card) ∧
      ResidentBase.Stored t.heap w ∧
      w.chart.rows.toFinset = NeighborPayload.active w.chart.tree w.chart.ids ∧
      w.points = ResidentBase.edited erase p v.points ∧
      ResidentBase.Frame s t v.rows w.rows ∧
      t.reg 0 = w.root ∧ t.reg 26 = w.head ∧ t.reg 30 = w.list ∧
      k + w.credit ≤ v.credit + ResidentBase.editCost erase v.points.card := by
  have rep := old.restore root head zero list
  have size : v.points.card = v.inputs.length := ResidentBase.points_card old.input
  cases erase with
  | false =>
    obtain ⟨t, a, d, k, run, base, hexD, len, keys, hold, time⟩ :=
      insertPoint_lifted K g rep hexact p ok x y hgLive hgOut
    let w : Image := ⟨⟨a, p⟩ :: v.inputs, d⟩
    have compact := old.compact; change v.chart.rows.length ≤ 6 * v.inputs.length at compact
    refine ⟨t, w, k, run.mono le_rfl (by omega), base.stored (by simp; omega), hexD,
      InputRows.points_cons .., ⟨hold, keys⟩, base.chart.root, base.chart.head, base.first, ?_⟩
    simpa only [w, Image.credit, Image.points, InputRows.points_cons, ResidentBase.editCost,
      Bool.false_eq_true, ite_false] using time
  | true =>
    obtain ⟨t, kept, d, k, run, base, hexD, pts, frame, len, time⟩ :=
      delete_lifted K g rep p old.compact x y hgLive hgOut
    refine ⟨t, ⟨kept, d⟩, k, run.mono le_rfl (by omega), base.stored len, hexD, pts, frame,
      base.chart.root, base.chart.head, base.first, ?_⟩
    change k + d.credit (InputRows.points kept) ≤ _ + ResidentBase.editCost true v.points.card
    rw [ResidentBase.editCost, size]
    exact time.trans (Nat.le_add_left ..)

private theorem edit_lifted (K g : ℕ) (s : SecondaryHeader.Mem) {r a v n}
    (rep : SecondaryHeader.At s.heap r a v n)
    (hexact : v.chart.rows.toFinset = NeighborPayload.active v.chart.tree v.chart.ids)
    (erase : Bool) (p : Point) (ok : ResidentBase.legal erase p v.points)
    (ptr : s.reg 0 = .ptr r) (x : s.reg 1 = .scalar p.1) (y : s.reg 2 = .scalar p.2)
    (hgLive : g ∈ s.heap.keys) (hgOut : g ∉ SecondaryHeader.names v a) :
    ∃ t w k,
      Lifted (SecondaryHeader.edit erase) K g s t k (s.size + 7 + 6 * v.points.card) ∧
      SecondaryHeader.At t.heap r a w (age erase n) ∧
      w.chart.rows.toFinset = NeighborPayload.active w.chart.tree w.chart.ids ∧
      w.points = ResidentBase.edited erase p v.points ∧
      t.reg 0 = .ptr r ∧
      t.heap.keys \ names w a = s.heap.keys \ names v a ∧
      (∀ i ∈ s.heap.keys, i ∉ names v a → t.heap.lookup i = s.heap.lookup i) ∧
      (∀ row, s.heap.lookup a = some row →
        t.heap.lookup a = some (published row w (age erase n))) ∧
      k + w.credit ≤ v.credit + ResidentBase.editCost erase v.points.card + 30 := by
  have hgV : g ∉ v.rows := fun h => hgOut (Finset.mem_insert_of_mem h)
  let m := SecondaryHeader.opened s r a v
  let b := m.base (K := 2)
  obtain ⟨u, w, k, run, model, hexW, points, frame, root, head, list, time⟩ :=
    residentEdit_lifted K g (s := b) v rep.state hexact erase p ok rfl rfl rfl rfl x y
      (show g ∈ b.heap.keys from hgLive) hgV
  let z := u.extend (m.extra (K := 2))
  have lift := run.bank (m.extra (K := 2))
  rw [Store.extend_base] at lift
  have low (i : Fin 37) : z.reg (Fin.castAdd 2 i) = u.reg i := by simp [z, Store.extend]
  have handle : z.reg 37 = .ptr a :=
    (NeighborPayload.bank_high (K := 2) m u 37 (by decide)).trans (by simp [m, opened, Store.put])
  have resident : z.reg 38 = .ptr r :=
    (NeighborPayload.bank_high (K := 2) m u 38 (by decide)).trans (by simp [m, opened, Store.put])
  obtain ⟨row, rd, _, _, _, count⟩ := rep.header
  obtain ⟨page, lk, ports⟩ := rep.ports
  obtain ⟨keepHdr, hdrFree⟩ := frame.kept a (Finmap.mem_of_lookup_eq_some rd) rep.header_external
  obtain ⟨keepPage, pageFree⟩ := frame.kept r (Finmap.mem_of_lookup_eq_some lk) rep.resident_external
  let t1 := SecondaryHeader.updated z erase a row w n
  have final_ := SecondaryHeader.publish_exec z erase _ _ w n handle (keepHdr.trans rd) count
    ((low 0).trans root) ((low 26).trans head) ((low 30).trans list)
  have enter_ := Lifted.of_stable (K := K) (g := g) (RecordFields.script_stable _ _)
    (SecondaryHeader.enter.sound 29 (SecondaryHeader.enter_exec rep ptr)).1
  have record := Lifted.of_stable (K := K) (g := g) (RecordFields.script_stable _ _)
    ((SecondaryHeader.publish erase).sound 29 final_).1
  have full := enter_.seq 29 (lift.seq 29 record)
  have cap : z.size ≤ s.size + 7 + 6 * v.points.card := by
    have r0 := run (fun _ => fun _ => .nil) (fun _ _ => rfl)
    simpa [z, Store.size, RecordFields.store, b, m, opened, Store.base, Store.put, Store.extend] using r0.output_size
  have preserved (i) (ne : i ≠ a) : t1.heap.lookup i = u.heap.lookup i :=
    Finmap.lookup_insert_of_ne _ ne
  have js : t1.heap.keys = u.heap.keys := by
    ext i; simp [t1, updated, z, Store.extend, Finmap.mem_keys]
    intro eq; exact eq ▸ Finmap.mem_of_lookup_eq_some (keepHdr.trans rd)
  have aged : w.points.card ≤ age erase n := by
    rw [points]; cases erase
    · exact (Finset.card_insert_le ..).trans (Nat.succ_le_succ rep.count)
    · exact Finset.card_erase_le.trans rep.count
  refine ⟨t1, w, 30 + k,
    full.mono (by change 12 + 1 + (k + 1 + 16) ≤ _; omega)
      (by change max s.size (max (s.size + 7 + 6 * v.points.card) z.size) ≤ _; omega),
    ⟨⟨page, (preserved _ rep.distinct).trans (keepPage.trans lk), ports⟩,
     ⟨_, Finmap.lookup_insert _, published_header ..⟩,
     model.mono (fun i hi => preserved i (fun eq => hdrFree (eq ▸ hi))),
     rep.distinct, pageFree, hdrFree, aged⟩,
    hexW, points, by simp [t1, updated, Store.put, resident], ?_, ?_, ?_, by omega⟩
  · rw [js]; ext i
    have h := Finset.ext_iff.mp frame.keys i
    change (i ∈ u.heap.keys \ w.rows ↔ i ∈ s.heap.keys \ v.rows) at h
    simp only [Finset.mem_sdiff, names, Finset.mem_insert] at *; tauto
  · intro i live miss
    have sep : i ≠ a ∧ i ∉ v.rows := by simpa [names, not_or] using miss
    exact (preserved i sep.1).trans (frame.kept i live sep.2).1
  · intro val which
    cases Option.some.inj (which.symm.trans rd)
    exact Finmap.lookup_insert _

/-! ### Part 5: Heap splitting, field projections, and `baseSecondary` -/

private theorem create_growing : RecordFields.Growing SecondaryHeader.create := by
  have bp : RecordFields.Growing (Arena.blankPtr (R := 35) (F := 4) 37) := by
    intro i; fin_cases i <;> trivial
  exact bp.seq (RecordFields.script_effect true _ _) _

private theorem clear_stable : RecordFields.Stable SecondaryHeader.clear :=
  (RecordFields.script_stable _ _).seq
    ((arena_sweepFrom_stable 35 4 (Arena.after 4)).seq
      ((RecordFields.script_stable _ _).seq
        ((arena_sweepFrom_stable 35 4 2).seq (RecordFields.script_stable _ _) _) _) _) _

def restrictRows {F : ℕ} (h : Rows F) (K : Finset ℕ) (sub : K ⊆ h.keys) : Rows F :=
  Finmap.keysLookupEquiv.symm
    ⟨⟨K, fun i => if i ∈ K then h.lookup i else none⟩,
      fun i => by
        by_cases hi : i ∈ K
        · simp [hi, Finmap.lookup_isSome, Finmap.mem_keys.mp (sub hi)]
        · simp [hi]⟩

@[simp] theorem restrictRows_keys {F : ℕ} (h : Rows F) (K : Finset ℕ) (sub : K ⊆ h.keys) :
    (restrictRows h K sub).keys = K := by
  simp [restrictRows]

theorem restrictRows_lookup {F : ℕ} (h : Rows F) (K : Finset ℕ) (sub : K ⊆ h.keys) (i : ℕ) :
    (restrictRows h K sub).lookup i = if i ∈ K then h.lookup i else none := by
  simp [restrictRows]

theorem split_rows {F : ℕ} {h frame : Rows F} {K : Finset ℕ}
    (sub : K ⊆ h.keys) (diff : h.keys \ K = frame.keys)
    (keep : ∀ i ∈ frame.keys, h.lookup i = frame.lookup i) :
    let owned := restrictRows h K sub
    h = owned ∪ frame ∧ owned.Disjoint frame ∧ owned.keys = K ∧
      (∀ i ∈ owned.keys, owned.lookup i = h.lookup i) := by
  let owned := restrictRows h K sub
  have dis : owned.Disjoint frame := by
    intro i hi hf
    have hk : i ∈ K := by simpa [owned] using Finmap.mem_keys.mpr hi
    have hfk : i ∈ frame.keys := Finmap.mem_keys.mpr hf
    rw [← diff] at hfk
    exact (Finset.mem_sdiff.mp hfk).2 hk
  have eq : h = owned ∪ frame := by
    apply Finmap.ext_lookup
    intro i
    by_cases hi : i ∈ K
    · have hm : i ∈ owned := Finmap.mem_keys.mp (by simpa [owned] using hi)
      rw [Finmap.lookup_union_left hm, restrictRows_lookup, ite_eq_left hi]
    · have hm : i ∉ owned := fun h' => hi (by simpa [owned] using Finmap.mem_keys.mpr h')
      rw [Finmap.lookup_union_right hm]
      by_cases hf : i ∈ frame.keys
      · exact keep i hf
      · have hnh : i ∉ h.keys := fun hh => hf (diff ▸ Finset.mem_sdiff.mpr ⟨hh, hi⟩)
        rw [Finmap.lookup_eq_none.mpr (show i ∉ h from by simpa [Finmap.mem_keys] using hnh),
            Finmap.lookup_eq_none.mpr (show i ∉ frame from by simpa [Finmap.mem_keys] using hf)]
  refine ⟨eq, dis, restrictRows_keys h K sub, fun i hi => ?_⟩
  have hk : i ∈ K := by simpa [owned] using hi
  rw [restrictRows_lookup, ite_eq_left hk]

private theorem project4_of_project6 (h : Rows 12) :
    Arena.project (F := 4) (Barrier.projectN 6 h) = Barrier.projectN 8 h := by
  apply Finmap.ext_lookup
  intro i
  rw [Arena.project_lookup, Barrier.projectN_lookup, Barrier.projectN_lookup]
  cases h.lookup i with
  | none => rfl
  | some row =>
    simp only [Option.map_some]
    rfl

private theorem inputRows_ptr {h : Rows 6} {xs : List InputRows.Cell} (cells : InputRows.Cells h xs)
    {i : ℕ} (hi : i ∈ InputRows.names xs) {row : Fin 6 → Word} (rd : h.lookup i = some row)
    (f : Fin 6) (addr : ℕ) (hptr : row f = .ptr addr) : addr ∈ InputRows.names xs := by
  induction xs with
  | nil => simp [InputRows.names] at hi
  | cons a xs ih =>
    rw [InputRows.names_cons] at hi ⊢
    rcases Finset.mem_insert.mp hi with rfl | hrest
    · cases Option.some.inj (rd.symm.trans cells.1)
      fin_cases f <;> simp [InputRows.row] at hptr
      cases xs with
      | nil => simp [InputRows.front] at hptr
      | cons b bs =>
        simp only [InputRows.front, Word.ptr.injEq] at hptr
        subst addr
        exact Finset.mem_insert_of_mem (by simp [InputRows.names])
    · exact Finset.mem_insert_of_mem (ih cells.2 hrest)

private theorem thread_ptr {e : Extra 2} {prev next : Word} {xs : List ℕ}
    (th : Arena.Thread e prev xs next) {i : ℕ} (hi : i ∈ xs) (f : Fin 2)
    (addr : ℕ) (hptr : e i f = .ptr addr) :
    addr ∈ xs ∨ prev = .ptr addr ∨ next = .ptr addr := by
  induction xs generalizing prev with
  | nil => cases hi
  | cons a xs ih =>
    rcases List.mem_cons.mp hi with rfl | hrest
    · fin_cases f
      · exact .inr (.inl (th.1.symm.trans hptr))
      · have h1 : Arena.front xs next = .ptr addr := th.2.1.symm.trans hptr
        cases xs with
        | nil => exact .inr (.inr h1)
        | cons b bs =>
          simp only [Arena.front, List.head?_cons, Option.map_some, Option.getD_some, Word.ptr.injEq] at h1
          subst h1
          exact .inl (.tail _ (.head _))
    · rcases ih th.2.2 hrest with h | h | h
      · exact .inl (.tail _ h)
      · cases h; exact .inl (.head _)
      · exact .inr (.inr h)

private theorem tree_ptr {h : Rows 4} {ids : Finset ℕ} {t : Columns.TreeMachine.Tree}
    (stored : Columns.TreeMachine.Stored h t) (refs : Columns.TreeMachine.References ids t)
    {i : ℕ} (hi : i ∈ Columns.TreeMachine.names t) {row : Fin 4 → Word}
    (rd : h.lookup i = some row) (f : Fin 4) (addr : ℕ) (hptr : row f = .ptr addr) :
    addr ∈ NeighborPayload.active t ids := by
  induction stored with
  | nil => cases Finset.notMem_empty _ hi
  | @node c l v r hit _ _ il ir =>
    rcases Finset.mem_insert.mp hi with rfl | hlr
    · cases Option.some.inj (rd.symm.trans hit)
      obtain ⟨p, hp, ptr⟩ := refs.1
      fin_cases f
      · cases c <;> simp [Columns.TreeMachine.record, IntervalTree.BTree.Addressed.DirectoryMachine.row, Columns.TreeMachine.colorWord] at hptr
      · simp [Columns.TreeMachine.record, IntervalTree.BTree.Addressed.DirectoryMachine.row] at hptr
        rw [ptr] at hptr; cases hptr; exact Finset.mem_union_right _ hp
      · simp [Columns.TreeMachine.record, IntervalTree.BTree.Addressed.DirectoryMachine.row] at hptr
        cases hl : l with
        | nil => simp [Columns.TreeMachine.root, hl] at hptr
        | node _ _ vl _ =>
          simp only [Columns.TreeMachine.root, hl, Word.ptr.injEq] at hptr; subst addr
          exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_insert_self ..)))
      · simp [Columns.TreeMachine.record, IntervalTree.BTree.Addressed.DirectoryMachine.row] at hptr
        cases hr : r with
        | nil => simp [Columns.TreeMachine.root, hr] at hptr
        | node _ _ vr _ =>
          simp only [Columns.TreeMachine.root, hr, Word.ptr.injEq] at hptr; subst addr
          exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_insert_self ..)))
    · rcases Finset.mem_union.mp hlr with hl | hr
      · rcases Finset.mem_union.mp (il refs.2.1 hl) with ht | hc
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ ht))
        · exact Finset.mem_union_right _ hc
      · rcases Finset.mem_union.mp (ir refs.2.2 hr) with ht | hc
        · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
        · exact Finset.mem_union_right _ hc

private theorem catalog_ptr {h : Rows 4} {ids : Finset ℕ} {read : Word → NeighborPayload.Nbr}
    (cat : NeighborPayload.Catalog h ids read) {i : ℕ} (hi : i ∈ ids)
    {row : Fin 4 → Word} (rd : h.lookup i = some row)
    (f : Fin 4) (addr : ℕ) (hptr : row f = .ptr addr) : addr ∈ ids := by
  obtain ⟨l, r, eqC, ll, rr⟩ := cat i hi
  cases Option.some.inj (rd.symm.trans eqC)
  fin_cases f
  · simp [IntervalTree.BTree.Addressed.DirectoryMachine.row] at hptr
  · simp [IntervalTree.BTree.Addressed.DirectoryMachine.row] at hptr
  · simp [IntervalTree.BTree.Addressed.DirectoryMachine.row] at hptr
    cases hp : (read (.ptr i)).prev with
    | none => rw [hp] at ll; rw [ll] at hptr; cases hptr
    | some q =>
      rw [hp] at ll; obtain ⟨⟨k, hk, hwp⟩, _⟩ := ll
      rw [hwp] at hptr; cases hptr; exact hk
  · simp [IntervalTree.BTree.Addressed.DirectoryMachine.row] at hptr
    cases hn : (read (.ptr i)).next with
    | none => rw [hn] at rr; rw [rr] at hptr; cases hptr
    | some q =>
      rw [hn] at rr; obtain ⟨⟨k, hk, hwp⟩, _⟩ := rr
      rw [hwp] at hptr; cases hptr; exact hk

structure BaseState where
  image : Image
  abs : Base
  hist : ℕ

def baseEmptyState : BaseState := ⟨emptyImage, baseHeap.empty, 0⟩

def baseSpaceC : ℕ := 14
def baseRate : ℕ := max 10 (max (TrackedChain.rate + 50) (ResidentBase.deleteRate + 60))
def baseClearC : ℕ := 28

/-- Physical representation of a base resident at directory node `r`, bridge header `a`,
and exact 12-field owned subheap `owned`. -/
structure BaseAt (h : Rows 12) (r a : ℕ) (st : BaseState) (owned : Rows 12) : Prop where
  ports : ∃ rRow, h.lookup r = some rRow ∧ rRow 1 = .ptr a ∧ rRow 2 = .ptr a
  r_out : r ∉ owned.keys
  header : ∃ aRow, owned.lookup a = some aRow ∧
    SecondaryHeader.Header (Barrier.projectRow 6 aRow) st.image st.hist ∧
    aRow 6 = .nil ∧ aRow 7 = .nil ∧ aRow 8 = .nil ∧ aRow 9 = .nil
  stored : ResidentBase.Stored (Barrier.projectN 6 owned) st.image
  exact_rows : st.image.chart.rows.toFinset = NeighborPayload.active st.image.chart.tree st.image.chart.ids
  extra_nil : ∀ i ∈ st.image.rows, ∀ row, owned.lookup i = some row →
    row 6 = .nil ∧ row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil
  a_out : a ∉ st.image.rows
  count : st.image.points.card ≤ st.hist
  keys_eq : owned.keys = SecondaryHeader.names st.image a
  abs_rep : baseHeap.rep st.abs st.image.points st.hist

private theorem BaseAt.toSecondary {owned frame : Rows 12} {r a : ℕ} {st : BaseState}
    (h : BaseAt (owned ∪ frame) r a st owned) :
    SecondaryHeader.At (Barrier.projectN 6 (owned ∪ frame)) r a st.image st.hist := by
  obtain ⟨rRow, rrd, r1, r2⟩ := h.ports
  obtain ⟨aRow, ard, ahdr, _⟩ := h.header
  have haMem : a ∈ owned := Finmap.mem_of_lookup_eq_some ard
  have hNe : r ≠ a := fun eq => h.r_out (eq ▸ Finmap.mem_keys.mpr haMem)
  have hRNot : r ∉ st.image.rows := fun hr => h.r_out (h.keys_eq ▸ Finset.mem_insert_of_mem hr)
  refine ⟨⟨Barrier.projectRow 6 rRow, by rw [Barrier.projectN_lookup, rrd]; rfl, r1, r2⟩,
    ⟨Barrier.projectRow 6 aRow, by rw [Barrier.projectN_lookup, Finmap.lookup_union_left haMem, ard]; rfl, ahdr⟩,
    h.stored.mono (fun i hi => by
      have hiOwn : i ∈ owned := Finmap.mem_keys.mp (h.keys_eq ▸ Finset.mem_insert_of_mem hi)
      rw [Barrier.projectN_lookup, Barrier.projectN_lookup, Finmap.lookup_union_left hiOwn]),
    hNe, hRNot, h.a_out, h.count⟩

private theorem widen_edit_runs (erase : Bool)
    (s : Store 40 12) (owned frame : Rows 12) (r a : ℕ) (st : BaseState) (p : Point)
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hAt : BaseAt s.heap r a st owned)
    (ok : ResidentBase.legal erase p st.image.points)
    (ptr : s.reg ⟨0, by omega⟩ = .ptr r)
    (hx : s.reg ⟨1, by omega⟩ = .scalar p.1)
    (hy : s.reg ⟨2, by omega⟩ = .scalar p.2) :
    ∃ t owned' w work,
      (Barrier.widen (SecondaryHeader.edit erase) 6).Runs s t work
        (s.size + 8 + 6 * st.image.points.card) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SecondaryHeader.At (Barrier.projectN 6 t.heap) r a w (age erase st.hist) ∧
      w.chart.rows.toFinset = NeighborPayload.active w.chart.tree w.chart.ids ∧
      owned'.keys = SecondaryHeader.names w a ∧
      (∀ i ∈ owned'.keys, owned'.lookup i = t.heap.lookup i) ∧
      (∀ i ∈ owned'.keys, ∀ row, owned'.lookup i = some row →
        row 6 = .nil ∧ row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil) ∧
      w.points = ResidentBase.edited erase p st.image.points ∧
      (∀ oldA newA, owned.lookup a = some oldA → owned'.lookup a = some newA →
        newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11) ∧
      work + w.credit ≤ st.image.credit + ResidentBase.editCost erase st.image.points.card + 34 := by
  have rep : SecondaryHeader.At (Barrier.projectN 6 s.heap) r a st.image st.hist :=
    hheap ▸ (hheap ▸ hAt).toSecondary
  let g := s.heap.keys.sup Nat.succ
  let gReg : Fin 40 := Fin.last 39
  have fresh : g ∉ s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have freshP : g ∉ (Barrier.projectN 6 s.heap).keys := by simpa using fresh
  let m : Store 40 12 :=
    ⟨Function.update s.reg gReg (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 : (Barrier.allocReg gReg).Runs s m 1 (s.size + 1) := Barrier.allocReg_runs s gReg
  let base : SecondaryHeader.Mem :=
    ⟨(Store.base (R := 39) (K := 1) s).reg, (Barrier.projectN 6 s.heap).insert g (fun _ => .nil)⟩
  have baseSame (i : ℕ) (ne : i ≠ g) : base.heap.lookup i = (Barrier.projectN 6 s.heap).lookup i :=
    Finmap.lookup_insert_of_ne _ ne
  have baseKeys : base.heap.keys = insert g s.heap.keys := by
    ext i
    rw [Finset.mem_insert, ← Barrier.projectN_keys 6 s.heap, Finmap.mem_keys, Finmap.mem_keys]
    exact Finmap.mem_insert
  have baseSize : base.size = s.size + 1 := by
    change base.heap.keys.card = s.heap.keys.card + 1
    rw [baseKeys, Finset.card_insert_of_notMem fresh]
  have gNeR : g ≠ r := by
    obtain ⟨_, rd, _, _⟩ := rep.ports
    exact fun eq => fresh (by
      rw [← Barrier.projectN_keys 6 s.heap, eq]
      exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  have gNotNames : g ∉ names st.image a := by
    intro hm
    exact fresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ (hAt.keys_eq ▸ hm))
  have repBase : SecondaryHeader.At base.heap r a st.image st.hist := by
    obtain ⟨pr, prd, p1, p2⟩ := rep.ports
    obtain ⟨hr, hrd, hhdr⟩ := rep.header
    have gNeA : g ≠ a := fun eq => gNotNames (eq ▸ Finset.mem_insert_self ..)
    refine ⟨⟨pr, (baseSame r gNeR.symm).trans prd, p1, p2⟩,
      ⟨hr, (baseSame a gNeA.symm).trans hrd, hhdr⟩,
      rep.state.mono (fun i hi => baseSame i (fun eq => gNotNames (Finset.mem_insert_of_mem (eq ▸ hi)))),
      rep.distinct, rep.resident_external, rep.header_external, rep.count⟩
  have gLiveBase : g ∈ base.heap.keys := by rw [baseKeys]; exact Finset.mem_insert_self ..
  obtain ⟨t6, w, k, liftEdit, repT6, hexW, ptsW, _, keysT6, keptT6, hdrT6, paid⟩ :=
    edit_lifted 6 g base repBase hAt.exact_rows erase p ok ptr hx hy gLiveBase gNotNames
  have blank : ∀ i, g < i → Barrier.extraN 6 s.heap i = fun _ => .nil := by
    intro i hi
    apply Barrier.extraN_outside 6 s.heap
    intro mem
    exact (not_le.mpr hi) (Nat.le_of_lt (Finset.le_sup (f := Nat.succ) mem))
  have lifted0 := liftEdit (Barrier.extraN 6 s.heap) blank
  have mHeap : RecordFields.heap (Barrier.extraN 6 s.heap) base.heap = m.heap := by
    have eq1 : RecordFields.cleared (Barrier.extraN 6 s.heap) g = Barrier.extraN 6 s.heap := by
      unfold RecordFields.cleared
      rw [← Barrier.extraN_outside 6 s.heap fresh, Function.update_eq_self]
    change RecordFields.heap (Barrier.extraN 6 s.heap) ((Barrier.projectN 6 s.heap).insert g (fun _ => .nil)) =
      s.heap.insert g (fun _ => .nil)
    rw [← eq1, RecordFields.allocate (Barrier.extraN 6 s.heap) (Barrier.projectN 6 s.heap) g freshP,
      Barrier.heap_projectN 6 s.heap]
  have castNe (i : Fin 39) : Fin.castAdd 1 i ≠ gReg := by
    intro eq; have := congrArg Fin.val eq; simp [gReg] at this; omega
  have mBase : m.base (K := 1) = RecordFields.store (Barrier.extraN 6 s.heap) base := by
    refine Store.mk.injEq .. |>.mpr ⟨?_, mHeap.symm⟩
    funext i
    change Function.update s.reg gReg (.ptr g) (Fin.castAdd 1 i) = s.reg (Fin.castAdd 1 i)
    exact Function.update_of_ne (castNe i) ..
  have mExtra : m.extra (K := 1) = fun _ => .ptr g := by
    funext i; fin_cases i
    change Function.update s.reg gReg (.ptr g) (Fin.natAdd 39 (0 : Fin 1)) = .ptr g
    have hl : Fin.natAdd 39 (0 : Fin 1) = gReg := by ext; simp [gReg]
    rw [hl, Function.update_self]
  have step2 := Routine.bank_runs (RecordFields.routine (SecondaryHeader.edit erase) 6)
    (fun _ : Fin 1 => Word.ptr g) lifted0
  have eqStart : (RecordFields.store (Barrier.extraN 6 s.heap) base).extend (fun _ : Fin 1 => Word.ptr g) = m := by
    rw [← mBase, ← mExtra, Store.extend_base]
  rw [eqStart] at step2
  let mid := (RecordFields.store (Barrier.extraN 6 s.heap) t6).extend (fun _ : Fin 1 => Word.ptr g)
  have gInDiff : g ∈ t6.heap.keys \ names w a := by
    rw [keysT6]; exact Finset.mem_sdiff.mpr ⟨gLiveBase, gNotNames⟩
  have gLiveT6 : g ∈ t6.heap.keys := (Finset.mem_sdiff.mp gInDiff).1
  have gNotNamesW : g ∉ names w a := (Finset.mem_sdiff.mp gInDiff).2
  have gLiveMid : g ∈ mid.heap := by
    change g ∈ RecordFields.heap (Barrier.extraN 6 s.heap) t6.heap
    rw [← Finmap.mem_keys, RecordFields.keys]; exact gLiveT6
  have midPtr : mid.reg gReg = .ptr g := by
    have hl : gReg = Fin.natAdd 39 (0 : Fin 1) := by ext; simp [gReg]
    rw [hl]
    dsimp only [mid, Store.extend]
    exact Fin.addCases_right ..
  let out : Store 40 12 := ⟨mid.reg, mid.heap.erase g⟩
  have step3 : (Barrier.freeReg gReg).Runs mid out 1 mid.size :=
    Barrier.freeReg_runs mid gReg midPtr gLiveMid
  have midCap : mid.size ≤ base.size + 7 + 6 * st.image.points.card := step2.output_size
  have whole := Routine.seq_runs gReg step1 (Routine.seq_runs gReg step2 step3)
  have outProj : Barrier.projectN 6 out.heap = t6.heap.erase g := by
    change Barrier.projectN 6 ((RecordFields.heap (Barrier.extraN 6 s.heap) t6.heap).erase g) = t6.heap.erase g
    rw [← RecordFields.erase (Barrier.extraN 6 s.heap) t6.heap g, Barrier.projectN_heap]
  have outKeys : out.heap.keys = t6.heap.keys.erase g := by
    rw [← Barrier.projectN_keys 6 out.heap, outProj, Finmap.keys_erase]
  have subW : names w a ⊆ out.heap.keys := by
    intro i hi
    rw [outKeys, Finset.mem_erase]
    refine ⟨fun eq => gNotNamesW (eq ▸ hi), ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hw
    · obtain ⟨_, rd, _⟩ := repT6.header; exact Finmap.mem_of_lookup_eq_some rd
    · exact repT6.state.live hw
  have diffW : out.heap.keys \ names w a = frame.keys := by
    rw [outKeys]
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_erase]
    have h1 := Finset.ext_iff.mp keysT6 i
    simp only [Finset.mem_sdiff] at h1
    rw [baseKeys, Finset.mem_insert, hheap, Finmap.keys_union, Finset.mem_union, hAt.keys_eq] at h1
    constructor
    · rintro ⟨⟨hne, hmem⟩, hnw⟩
      have h2 := h1.mp ⟨hmem, hnw⟩
      rcases h2.1 with rfl | (hown | hfr)
      · exact (hne rfl).elim
      · exact (h2.2 hown).elim
      · exact hfr
    · intro hfr
      have hnotOwn : i ∉ names st.image a := fun h => hdis i (Finmap.mem_keys.mp (hAt.keys_eq ▸ h)) (Finmap.mem_keys.mp hfr)
      have hne : i ≠ g := fun eq => fresh (by rw [← eq, hheap, Finmap.keys_union]; exact Finset.mem_union_right _ hfr)
      have h2 := h1.mpr ⟨.inr (.inr hfr), hnotOwn⟩
      exact ⟨⟨hne, h2.1⟩, h2.2⟩
  have keepFrame : ∀ i ∈ frame.keys, out.heap.lookup i = frame.lookup i := by
    intro i hfr
    have hnotOwn : i ∉ names st.image a := fun h => hdis i (Finmap.mem_keys.mp (hAt.keys_eq ▸ h)) (Finmap.mem_keys.mp hfr)
    have hmemS : i ∈ s.heap.keys := by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ hfr
    have hne : i ≠ g := fun eq => fresh (eq ▸ hmemS)
    have hbaseI : i ∈ base.heap.keys := by rw [baseKeys]; exact Finset.mem_insert_of_mem hmemS
    have hT6eq : t6.heap.lookup i = (Barrier.projectN 6 s.heap).lookup i :=
      (keptT6 i hbaseI hnotOwn).trans (baseSame i hne)
    change ((RecordFields.heap (Barrier.extraN 6 s.heap) t6.heap).erase g).lookup i = frame.lookup i
    rw [Finmap.lookup_erase_ne hne, RecordFields.lookup, hT6eq, ← RecordFields.lookup,
      Barrier.heap_projectN 6 s.heap, hheap,
      Finmap.lookup_union_right (fun hm => hdis i hm (Finmap.mem_keys.mp hfr))]
  obtain ⟨hOutEq, hOutDis, hOutKeys, hOutLk⟩ := split_rows subW diffW keepFrame
  have repOut : SecondaryHeader.At (Barrier.projectN 6 out.heap) r a w (age erase st.hist) := by
    rw [outProj]
    have gNeA : g ≠ a := fun eq => gNotNamesW (eq ▸ Finset.mem_insert_self ..)
    obtain ⟨pr, prd, p1, p2⟩ := repT6.ports
    obtain ⟨hr, hrd, hhdr⟩ := repT6.header
    refine ⟨⟨pr, (Finmap.lookup_erase_ne gNeR.symm).trans prd, p1, p2⟩,
      ⟨hr, (Finmap.lookup_erase_ne gNeA.symm).trans hrd, hhdr⟩,
      repT6.state.mono (fun i hi => Finmap.lookup_erase_ne (fun eq => gNotNamesW (Finset.mem_insert_of_mem (eq ▸ hi)))),
      repT6.distinct, repT6.resident_external, repT6.header_external, repT6.count⟩
  let owned' := restrictRows out.heap (names w a) subW
  have hExtraNil : ∀ i ∈ owned'.keys, ∀ row, owned'.lookup i = some row →
      row 6 = .nil ∧ row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil := by
    intro i hi row hlk
    have hInW : i ∈ names w a := hOutKeys ▸ hi
    have hNeG : i ≠ g := fun eq => gNotNamesW (eq ▸ hInW)
    have hOutI : out.heap.lookup i = some row := (hOutLk i hi).symm.trans hlk
    change ((RecordFields.heap (Barrier.extraN 6 s.heap) t6.heap).erase g).lookup i = some row at hOutI
    rw [Finmap.lookup_erase_ne hNeG, RecordFields.lookup] at hOutI
    obtain ⟨row6, _, rfl⟩ := Option.map_eq_some_iff.mp hOutI
    have hExt : Barrier.extraN 6 s.heap i 0 = .nil ∧ Barrier.extraN 6 s.heap i 1 = .nil ∧
        Barrier.extraN 6 s.heap i 2 = .nil ∧ Barrier.extraN 6 s.heap i 3 = .nil := by
      by_cases hiS : i ∈ s.heap.keys
      · have hiNotFr : i ∉ frame.keys := fun hfr => hOutDis i (Finmap.mem_keys.mp hi) (Finmap.mem_keys.mp hfr)
        have hiOwn : i ∈ owned.keys := by
          rw [hheap, Finmap.keys_union] at hiS
          exact (Finset.mem_union.mp hiS).resolve_right hiNotFr
        obtain ⟨oldR, oldRd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hiOwn)
        have oldS : s.heap.lookup i = some oldR := by
          rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp hiOwn)]; exact oldRd
        have hnil : oldR 6 = .nil ∧ oldR 7 = .nil ∧ oldR 8 = .nil ∧ oldR 9 = .nil := by
          rcases Finset.mem_insert.mp (hAt.keys_eq ▸ hiOwn) with rfl | hrow
          · obtain ⟨aR, aRd, _, h6, h7, h8, h9⟩ := hAt.header
            cases Option.some.inj (oldRd.symm.trans aRd); exact ⟨h6, h7, h8, h9⟩
          · exact hAt.extra_nil i hrow oldR oldRd
        simpa [Barrier.extraN, oldS, Barrier.extraRow] using hnil
      · simp [Barrier.extraN_outside 6 s.heap hiS]
    exact ⟨by change (RecordFields.extend row6 _) (Fin.natAdd 6 0) = _; rw [RecordFields.last]; exact hExt.1,
           by change (RecordFields.extend row6 _) (Fin.natAdd 6 1) = _; rw [RecordFields.last]; exact hExt.2.1,
           by change (RecordFields.extend row6 _) (Fin.natAdd 6 2) = _; rw [RecordFields.last]; exact hExt.2.2.1,
           by change (RecordFields.extend row6 _) (Fin.natAdd 6 3) = _; rw [RecordFields.last]; exact hExt.2.2.2⟩
  refine ⟨out, owned', w, k + 4, whole.mono (by omega) (by omega), hOutEq, hOutDis,
    repOut, hexW, hOutKeys, hOutLk, hExtraNil, ptsW, ?_, by omega⟩
  intro oldA newA hOld hNew
  have haOwn : a ∈ owned.keys := hAt.keys_eq ▸ Finset.mem_insert_self ..
  have haOwn' : a ∈ owned'.keys := hOutKeys ▸ Finset.mem_insert_self ..
  have haS : s.heap.lookup a = some oldA := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp haOwn)]; exact hOld
  have haOut : out.heap.lookup a = some newA := (hOutLk a haOwn').symm.trans hNew
  have gNeA : g ≠ a := fun eq => gNotNames (eq ▸ Finset.mem_insert_self ..)
  have hBaseA : base.heap.lookup a = some (Barrier.projectRow 6 oldA) := by
    rw [baseSame a gNeA.symm, Barrier.projectN_lookup, haS]; rfl
  have hT6A := hdrT6 _ hBaseA
  have hOutA' : out.heap.lookup a =
      some (RecordFields.extend (published (Barrier.projectRow 6 oldA) w (age erase st.hist))
        (Barrier.extraRow 6 oldA)) := by
    change ((RecordFields.heap (Barrier.extraN 6 s.heap) t6.heap).erase g).lookup a = _
    rw [Finmap.lookup_erase_ne gNeA.symm, RecordFields.lookup, hT6A, Option.map_some]
    simp only [Barrier.extraN, haS]
  rw [Option.some.inj (haOut.symm.trans hOutA')]
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (RecordFields.extend _ _) (Fin.castAdd 6 (3 : Fin 6)) = oldA 3; rw [RecordFields.first]; rfl
  · change (RecordFields.extend _ _) (Fin.castAdd 6 (5 : Fin 6)) = oldA 5; rw [RecordFields.first]; rfl
  · change (RecordFields.extend _ _) (Fin.natAdd 6 (4 : Fin 6)) = oldA 10; rw [RecordFields.last]; rfl
  · change (RecordFields.extend _ _) (Fin.natAdd 6 (5 : Fin 6)) = oldA 11; rw [RecordFields.last]; rfl

private theorem baseAt_of_secondary {h owned : Rows 12} {r a : ℕ} {w : Image} {abs : Base} {hist : ℕ}
    (rep : SecondaryHeader.At (Barrier.projectN 6 h) r a w hist)
    (hex : w.chart.rows.toFinset = NeighborPayload.active w.chart.tree w.chart.ids)
    (hkeys : owned.keys = SecondaryHeader.names w a)
    (hlk : ∀ i ∈ owned.keys, owned.lookup i = h.lookup i)
    (hnil : ∀ i ∈ owned.keys, ∀ row, owned.lookup i = some row →
      row 6 = .nil ∧ row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil)
    (habs : baseHeap.rep abs w.points hist) :
    BaseAt h r a ⟨w, abs, hist⟩ owned := by
  obtain ⟨r6, rrd6, r1, r2⟩ := rep.ports
  rw [Barrier.projectN_lookup] at rrd6
  obtain ⟨rRow, rrd, req⟩ := Option.map_eq_some_iff.mp rrd6
  obtain ⟨a6, ard6, ahdr⟩ := rep.header
  rw [Barrier.projectN_lookup] at ard6
  obtain ⟨aRow, ard, aeq⟩ := Option.map_eq_some_iff.mp ard6
  have haOwn : a ∈ owned.keys := hkeys ▸ Finset.mem_insert_self ..
  have ardOwn : owned.lookup a = some aRow := (hlk a haOwn).trans ard
  have hrOut : r ∉ owned.keys := by
    rw [hkeys, names, Finset.mem_insert]; exact not_or.mpr ⟨rep.distinct, rep.resident_external⟩
  have hStored : ResidentBase.Stored (Barrier.projectN 6 owned) w :=
    rep.state.mono (fun i hi => by
      have hiOwn : i ∈ owned.keys := hkeys ▸ Finset.mem_insert_of_mem hi
      rw [Barrier.projectN_lookup, Barrier.projectN_lookup, hlk i hiOwn])
  have hANil := hnil a haOwn aRow ardOwn
  refine ⟨⟨rRow, rrd,
    by have := congrFun req 1; simpa [Barrier.projectRow] using this.trans r1,
    by have := congrFun req 2; simpa [Barrier.projectRow] using this.trans r2⟩,
    hrOut,
    ⟨aRow, ardOwn, aeq.symm ▸ ahdr, hANil.1, hANil.2.1, hANil.2.2.1, hANil.2.2.2⟩,
    hStored, hex,
    fun i hi row lk => hnil i (hkeys ▸ Finset.mem_insert_of_mem hi) row lk,
    rep.header_external, rep.count, hkeys, habs⟩

def baseSecondary : PhysSecondary baseHeap mutableBaseRaw where
  regs := 40
  hregs := by omega
  create := (RecordFields.routine SecondaryHeader.create 6).bank 1
  insert := Barrier.widen (SecondaryHeader.edit false) 6
  delete := Barrier.widen (SecondaryHeader.edit true) 6
  clear := (RecordFields.routine SecondaryHeader.clear 6).bank 1
  State := BaseState
  emptyState := baseEmptyState
  model st := st.abs
  points st := st.image.points
  history st := st.hist
  credit st := st.image.credit
  spaceC := baseSpaceC
  rate := baseRate
  clearC := baseClearC
  At := BaseAt
  empty_spec := by
    refine ⟨rfl, ?_, rfl, ?_⟩
    · simp [baseEmptyState, emptyImage, Image.points, InputRows.points]
    · simp [baseEmptyState, emptyImage, Image.credit, Image.points, InputRows.points,
        ResidentBase.empty_credit]
  empty_keys := by
    rintro h r a owned hAt
    rw [hAt.keys_eq]
    simp [baseEmptyState, names, emptyImage, Image.rows, ResidentBase.emptyChart, ResidentBase.footprint]
  abstract_rep := fun hAt => hAt.abs_rep
  header_mem := by
    intro h r a st owned hAt
    obtain ⟨aRow, ard, ⟨h0, _, _, h4⟩, _⟩ := hAt.header
    have haOwn : a ∈ owned.keys := Finmap.mem_of_lookup_eq_some ard
    refine ⟨haOwn, hAt.r_out, hAt.ports, ⟨aRow, ard, h4, st.image.chart.read, st.image.chart.tree, h0, ?_⟩⟩
    rw [← project4_of_project6]
    exact hAt.stored.index.chain.queries hAt.stored.geometry
  header_safe := by
    intro h r a st owned hAt
    obtain ⟨aRow, ard, ⟨h0, h1, h2, _⟩, _⟩ := hAt.header
    change aRow 0 = st.image.root at h0
    change aRow 1 = st.image.head at h1
    change aRow 2 = st.image.list at h2
    refine ⟨aRow, ard, ?_, ?_, ?_, ?_, ?_⟩
    · intro v heq; rw [h0] at heq
      cases ht : st.image.chart.tree <;> simp [Image.root, Columns.TreeMachine.root, ht] at heq
    · intro v heq; rw [h1] at heq
      cases hr : st.image.chart.rows <;> simp [Image.head, Arena.front, hr] at heq
    · intro hnil; rw [h0] at hnil
      cases ht : st.image.chart.tree with
      | node c l v r => simp [Image.root, Columns.TreeMachine.root, ht] at hnil
      | nil =>
        have hgeom := hAt.stored.geometry
        rw [ht] at hgeom
        have hpts : st.image.points = ∅ := (Incremental.seek_correct hgeom 0).1.vacant.mp rfl
        cases hi : st.image.inputs with
        | nil => simp [h2, Image.list, InputRows.front, hi]
        | cons cell rest =>
          exfalso
          have : cell.point ∈ st.image.points := by simp [Image.points, InputRows.points, hi]
          rw [hpts] at this; exact Finset.notMem_empty _ this
    · intro i hi; rw [h0] at hi
      cases ht : st.image.chart.tree with
      | nil => simp [Image.root, Columns.TreeMachine.root, ht] at hi
      | node c l v r =>
        simp only [Image.root, Columns.TreeMachine.root, ht, Word.ptr.injEq] at hi
        subst i
        have hmem : v.addr ∈ NeighborPayload.active st.image.chart.tree st.image.chart.ids := by
          rw [ht]; exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
        exact hAt.keys_eq ▸ Finset.mem_insert_of_mem (Finset.mem_union_right _ (hAt.stored.index.local_ hmem))
    · let A := NeighborPayload.active st.image.chart.tree st.image.chart.ids
      have hAsub : A ⊆ (Barrier.projectN 8 owned).keys := by
        intro i hi
        rw [Barrier.projectN_keys, hAt.keys_eq]
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hAt.stored.index.local_ hi))
      refine ⟨A, hAsub, ?_, ?_⟩
      · intro i hi; rw [h0] at hi
        cases ht : st.image.chart.tree with
        | nil => simp [Image.root, Columns.TreeMachine.root, ht] at hi
        | node c l v r =>
          simp only [Image.root, Columns.TreeMachine.root, ht, Word.ptr.injEq] at hi
          subst i
          rw [show A = NeighborPayload.active (.node c l v r) st.image.chart.ids by rw [← ht]]
          exact Finset.mem_union_left _ (Finset.mem_insert_self ..)
      · intro i hi row4 rd4 j addr hptr
        rw [← project4_of_project6] at rd4
        rcases Finset.mem_union.mp hi with htree | hcat
        · exact tree_ptr hAt.stored.index.chain.index.stored hAt.stored.index.chain.index.references
            htree rd4 j addr hptr
        · exact Finset.mem_union_right _ (catalog_ptr hAt.stored.index.chain.catalog hcat rd4 j addr hptr)
  closed_ptrs := by
    intro h r a st owned hAt i row rd f hf addr hptr
    have hiOwn : i ∈ owned.keys := Finmap.mem_of_lookup_eq_some rd
    have hInRows : addr ∈ st.image.rows → addr ∈ owned.keys ∧ addr ≠ a := fun hr =>
      ⟨hAt.keys_eq ▸ Finset.mem_insert_of_mem hr, fun eq => hAt.a_out (eq ▸ hr)⟩
    by_cases hlt : f.val < 6
    · have rd6 : (Barrier.projectN 6 owned).lookup i = some (Barrier.projectRow 6 row) := by
        rw [Barrier.projectN_lookup, rd]; rfl
      rcases Finset.mem_insert.mp (hAt.keys_eq ▸ hiOwn) with rfl | hrow
      · obtain ⟨aRow, aRd, ⟨h0, h1, h2, h4⟩, _⟩ := hAt.header
        cases Option.some.inj (rd.symm.trans aRd)
        obtain ⟨hf3, hf5⟩ := hf rfl
        fin_cases f
        · change row 0 = .ptr addr at hptr
          change row 0 = st.image.root at h0
          rw [h0] at hptr
          cases ht : st.image.chart.tree with
          | nil => simp [Image.root, Columns.TreeMachine.root, ht] at hptr
          | node c l v r =>
            simp only [Image.root, Columns.TreeMachine.root, ht, Word.ptr.injEq] at hptr; subst addr
            exact hInRows (Finset.mem_union_right _ (hAt.stored.index.local_
              (Finset.mem_union_left _ (by rw [ht]; exact Finset.mem_insert_self ..))))
        · change row 1 = .ptr addr at hptr
          change row 1 = st.image.head at h1
          rw [h1] at hptr
          cases hr : st.image.chart.rows with
          | nil => simp [Image.head, Arena.front, hr] at hptr
          | cons hd tl =>
            simp only [Image.head, Arena.front, hr, List.head?_cons, Option.map_some, Option.getD_some, Word.ptr.injEq] at hptr
            subst addr
            exact hInRows (Finset.mem_union_right _ (by simp [hr]))
        · change row 2 = .ptr addr at hptr
          change row 2 = st.image.list at h2
          rw [h2] at hptr
          cases hi' : st.image.inputs with
          | nil => simp [Image.list, InputRows.front, hi'] at hptr
          | cons cell tl =>
            simp only [Image.list, InputRows.front, hi', Word.ptr.injEq] at hptr
            subst addr
            exact hInRows (Finset.mem_union_left _ (by simp [InputRows.names, hi']))
        · exact (hf3 rfl).elim
        · change row 4 = .ptr addr at hptr
          change row 4 = .scalar st.hist at h4
          rw [h4] at hptr; cases hptr
        · exact (hf5 rfl).elim
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
        · exact absurd hlt (by decide)
      · let f6 : Fin 6 := ⟨f.val, hlt⟩
        have hptr6 : Barrier.projectRow 6 row f6 = .ptr addr := hptr
        rcases Finset.mem_union.mp hrow with hInp | hCh
        · exact hInRows (Finset.mem_union_left _ (inputRows_ptr hAt.stored.input.cells hInp rd6 f6 addr hptr6))
        · by_cases hf4 : f6.val < 4
          · let f4 : Fin 4 := ⟨f6.val, hf4⟩
            have hptr4 : Arena.dataFields (F := 4) (Barrier.projectRow 6 row) f4 = .ptr addr := hptr6
            have rd4 : (Arena.project (F := 4) (Barrier.projectN 6 owned)).lookup i =
                some (Arena.dataFields (F := 4) (Barrier.projectRow 6 row)) := by
              rw [Arena.project_lookup, rd6]; rfl
            have hAct : i ∈ NeighborPayload.active st.image.chart.tree st.image.chart.ids :=
              hAt.exact_rows ▸ hCh
            have hAddrAct : addr ∈ NeighborPayload.active st.image.chart.tree st.image.chart.ids := by
              rcases Finset.mem_union.mp hAct with htree | hcat
              · exact tree_ptr hAt.stored.index.chain.index.stored hAt.stored.index.chain.index.references
                  htree rd4 f4 addr hptr4
              · exact Finset.mem_union_right _ (catalog_ptr hAt.stored.index.chain.catalog hcat rd4 f4 addr hptr4)
            exact hInRows (Finset.mem_union_right _ (hAt.stored.index.local_ hAddrAct))
          · let f2 : Fin 2 := ⟨f6.val - 4, by omega⟩
            have hmeta : Arena.metadata (F := 4) (Barrier.projectN 6 owned) i f2 = .ptr addr := by
              simp only [Arena.metadata, rd6, Option.map_some, Option.getD_some, Arena.linkFields]
              have heq : Fin.natAdd 4 f2 = f6 := Fin.ext (by simp [f2]; omega)
              rw [heq]; exact hptr6
            have hth := thread_ptr hAt.stored.index.managed.thread (List.mem_toFinset.mp hCh) f2 addr hmeta
            rcases hth with hmem | hnil | hnil
            · exact hInRows (Finset.mem_union_right _ (List.mem_toFinset.mpr hmem))
            · cases hnil
            · cases hnil
    · exfalso
      have hnil : row 6 = .nil ∧ row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil := by
        rcases Finset.mem_insert.mp (hAt.keys_eq ▸ hiOwn) with rfl | hrow
        · obtain ⟨aR, aRd, _, h6, h7, h8, h9⟩ := hAt.header
          cases Option.some.inj (rd.symm.trans aRd); exact ⟨h6, h7, h8, h9⟩
        · exact hAt.extra_nil i hrow row rd
      have hfCase : f = 6 ∨ f = 7 ∨ f = 8 ∨ f = 9 := by omega
      rcases hfCase with rfl | rfl | rfl | rfl
      · exact Word.noConfusion (hnil.1.symm.trans hptr)
      · exact Word.noConfusion (hnil.2.1.symm.trans hptr)
      · exact Word.noConfusion (hnil.2.2.1.symm.trans hptr)
      · exact Word.noConfusion (hnil.2.2.2.symm.trans hptr)
  at_congr := by
    intro h h' r a st owned owned' hAt hPorts hOther hA
    obtain ⟨oldA, oldArd, ⟨h0, h1, h2, h4⟩, h6, h7, h8, h9⟩ := hAt.header
    obtain ⟨newA, newArd, hAgree⟩ := hA oldA oldArd
    have hKeys : owned'.keys = owned.keys := by
      ext i
      by_cases eq : i = a
      · subst eq; simp [Finmap.mem_keys, Finmap.mem_of_lookup_eq_some newArd, Finmap.mem_of_lookup_eq_some oldArd]
      · rw [Finmap.mem_keys, Finmap.mem_keys, ← Finmap.lookup_isSome, ← Finmap.lookup_isSome, hOther i eq]
    have hRowEq : ∀ i ∈ st.image.rows, owned'.lookup i = owned.lookup i := fun i hi =>
      hOther i (fun eq => hAt.a_out (eq ▸ hi))
    have hStored' : ResidentBase.Stored (Barrier.projectN 6 owned') st.image :=
      hAt.stored.mono (fun i hi => by rw [Barrier.projectN_lookup, Barrier.projectN_lookup, hRowEq i hi])
    refine ⟨hPorts, hKeys.symm ▸ hAt.r_out, ⟨newA, newArd,
      ⟨by change newA 0 = _; rw [hAgree 0 (by decide) (by decide) (by decide) (by decide)]; exact h0,
       by change newA 1 = _; rw [hAgree 1 (by decide) (by decide) (by decide) (by decide)]; exact h1,
       by change newA 2 = _; rw [hAgree 2 (by decide) (by decide) (by decide) (by decide)]; exact h2,
       by change newA 4 = _; rw [hAgree 4 (by decide) (by decide) (by decide) (by decide)]; exact h4⟩,
      (hAgree 6 (by decide) (by decide) (by decide) (by decide)).trans h6,
      (hAgree 7 (by decide) (by decide) (by decide) (by decide)).trans h7,
      (hAgree 8 (by decide) (by decide) (by decide) (by decide)).trans h8,
      (hAgree 9 (by decide) (by decide) (by decide) (by decide)).trans h9⟩,
      hStored', hAt.exact_rows,
      fun i hi row rd => hAt.extra_nil i hi row ((hRowEq i hi).symm.trans rd),
      hAt.a_out, hAt.count, hKeys.trans hAt.keys_eq, hAt.abs_rep⟩
  live_space := by
    intro h r a st owned hAt
    rw [hAt.keys_eq, names, Finset.card_insert_of_notMem hAt.a_out]
    have h1 := hAt.stored.space
    have h2 := hAt.count
    unfold baseSpaceC; omega
  create_runs := by
    intro s frame r rRow hheap hlk hptr
    let base : SecondaryHeader.Mem := ⟨(Store.base (R := 39) (K := 1) s).reg, Barrier.projectN 6 s.heap⟩
    have hlkBase : base.heap.lookup r = some (Barrier.projectRow 6 rRow) := by
      simp [base, hheap, hlk]
    obtain ⟨t6, a, run6, rep6, ptr6, _, rrd6, fresh6, frame6, ard6, _, _, _⟩ :=
      SecondaryHeader.create_full_runs base hptr hlkBase
    have supp : RecordFields.Supported (Barrier.extraN 6 s.heap) base.heap := fun i hi =>
      Barrier.extraN_outside 6 s.heap (by simpa [base] using hi)
    have lift := create_growing.runs (Barrier.extraN 6 s.heap) supp run6
    have banked := (RecordFields.routine SecondaryHeader.create 6).bank_runs (s.extra (K := 1)) lift
    have eqS : (RecordFields.store (Barrier.extraN 6 s.heap) base).extend (s.extra (K := 1)) = s := by
      have h1 : RecordFields.store (Barrier.extraN 6 s.heap) base = s.base (K := 1) :=
        Store.mk.injEq .. |>.mpr ⟨rfl, Barrier.heap_projectN 6 s.heap⟩
      rw [h1, Store.extend_base]
    rw [eqS] at banked
    let t := (RecordFields.store (Barrier.extraN 6 s.heap) t6).extend (s.extra (K := 1))
    have freshA : a ∉ frame.keys := by simpa [base, hheap] using fresh6
    have hProj : Barrier.projectN 6 t.heap = t6.heap := Barrier.projectN_heap ..
    have hBlankA : Barrier.extraN 6 s.heap a = fun _ => .nil :=
      Barrier.extraN_outside 6 s.heap (hheap ▸ freshA)
    let aRow12 : Fin 12 → Word := RecordFields.extend (F := 6) (K := 6) SecondaryHeader.blank (fun _ : Fin 6 => .nil)
    let owned : Rows 12 := Finmap.singleton a aRow12
    have hDis : owned.Disjoint frame := by
      intro i hi hf
      have : i = a := Finset.mem_singleton.mp (by simpa [owned] using Finmap.mem_keys.mpr hi)
      exact freshA (this ▸ Finmap.mem_keys.mpr hf)
    let rRow' := Function.update (Function.update rRow 1 (.ptr a)) 2 (.ptr a)
    have hTHeap : t.heap = owned ∪ (frame.insert r rRow') := by
      apply Finmap.ext_lookup
      intro i
      change (RecordFields.heap (Barrier.extraN 6 s.heap) t6.heap).lookup i = _
      rw [RecordFields.lookup]
      by_cases ha : i = a
      · subst ha
        rw [ard6, Option.map_some, hBlankA, Finmap.lookup_union_left (by simp [owned])]
        simp [owned, aRow12]
      · have hNotOwn : i ∉ owned := by simp [owned, ha]
        rw [Finmap.lookup_union_right hNotOwn]
        by_cases hr : i = r
        · subst hr
          rw [rrd6, Option.map_some, Finmap.lookup_insert]
          simp only [Barrier.extraN, hheap, hlk, SecondaryHeader.initial]
          congr 1
          funext j
          refine Fin.addCases (fun k => ?_) (fun k => ?_) j
          · rw [RecordFields.first]
            fin_cases k <;> simp [Barrier.projectRow, rRow']
          · rw [RecordFields.last]
            fin_cases k <;> simp [Barrier.extraRow, rRow']
        · rw [frame6 i hr ha, Finmap.lookup_insert_of_ne _ hr]
          change (Option.map (fun r => RecordFields.extend r (Barrier.extraN 6 s.heap i))
            ((Barrier.projectN 6 s.heap).lookup i)) = frame.lookup i
          rw [← RecordFields.lookup, Barrier.heap_projectN 6 s.heap, hheap]
    have hKeysOwn : owned.keys = SecondaryHeader.names emptyImage a := by
      simp [owned, names, Image.rows, emptyImage, ResidentBase.emptyChart, ResidentBase.footprint]
    have hLkOwn : ∀ i ∈ owned.keys, owned.lookup i = t.heap.lookup i := fun i hi => by
      rw [hTHeap, Finmap.lookup_union_left (Finmap.mem_keys.mp hi)]
    have hANil : ∀ i ∈ owned.keys, ∀ row, owned.lookup i = some row →
        row 6 = .nil ∧ row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil := by
      intro i hi row lk
      have : i = a := Finset.mem_singleton.mp (by simpa [owned] using hi)
      subst this; simp [owned] at lk; subst row
      exact ⟨by change (RecordFields.extend _ _) (Fin.natAdd 6 0) = _; rw [RecordFields.last],
             by change (RecordFields.extend _ _) (Fin.natAdd 6 1) = _; rw [RecordFields.last],
             by change (RecordFields.extend _ _) (Fin.natAdd 6 2) = _; rw [RecordFields.last],
             by change (RecordFields.extend _ _) (Fin.natAdd 6 3) = _; rw [RecordFields.last]⟩
    have hHexEmpty : emptyImage.chart.rows.toFinset =
        NeighborPayload.active emptyImage.chart.tree emptyImage.chart.ids := by
      simp [emptyImage, ResidentBase.emptyChart, NeighborPayload.active, Columns.TreeMachine.names]
    have hSz : base.size + 1 ≤ baseSpaceC + frame.keys.card := by
      have : base.size = frame.keys.card := by simp [base, hheap, Store.size]
      unfold baseSpaceC; omega
    refine ⟨t, a, owned, 10, banked.mono le_rfl hSz, hTHeap, hDis,
      baseAt_of_secondary (hProj.symm ▸ rep6) hHexEmpty hKeysOwn hLkOwn hANil baseHeap.empty_rep,
      ⟨aRow12, by simp [owned],
       by change (RecordFields.extend _ _) (Fin.castAdd 6 3) = _; rw [RecordFields.first]; rfl,
       by change (RecordFields.extend _ _) (Fin.castAdd 6 5) = _; rw [RecordFields.first]; rfl,
       by change (RecordFields.extend _ _) (Fin.natAdd 6 4) = _; rw [RecordFields.last],
       by change (RecordFields.extend _ _) (Fin.natAdd 6 5) = _; rw [RecordFields.last]⟩,
      ?_, by unfold baseRate; omega⟩
    change t.reg (Fin.castAdd 1 (0 : Fin 39)) = .ptr r
    dsimp only [t, Store.extend, RecordFields.store]
    rw [Fin.addCases_left]
    exact ptr6
  insert_runs := by
    intro s owned frame r a st p hheap hdis hAt hfresh hptr hx hy
    obtain ⟨t, owned', w, work, run, htHeap, htDis, htRep, hexW, htKeys, htLk, hNil', hpts, hpres, hpaid⟩ :=
      widen_edit_runs false s owned frame r a st p hheap hdis hAt hfresh hptr hx hy
    have hSz : s.size + 8 + 6 * st.image.points.card ≤ baseSpaceC * (1 + st.hist + 1) + frame.keys.card := by
      have h1 : s.size ≤ owned.keys.card + frame.keys.card := by
        unfold Store.size; rw [hheap, Finmap.keys_union]; exact Finset.card_union_le ..
      have h2 := hAt.stored.space
      rw [hAt.keys_eq, names, Finset.card_insert_of_notMem hAt.a_out] at h1
      have h3 := hAt.count
      unfold baseSpaceC; omega
    have hWork : work + w.credit ≤ st.image.credit + baseRate * logBudget (st.hist + 1) := by
      have hlog := Rebuild.logBudget_mono (show st.image.points.card ≤ st.hist + 1 by have := hAt.count; omega)
      have hpos : 1 ≤ logBudget (st.hist + 1) := Nat.le_add_right 1 _
      simp only [ResidentBase.editCost, Bool.false_eq_true, ite_false] at hpaid
      have hR : TrackedChain.rate + 50 ≤ baseRate := le_trans (le_max_left ..) (le_max_right ..)
      nlinarith only [hpaid, hlog, hpos, hR]
    let st' : BaseState := ⟨w, (baseHeap.insert st.abs p).ret, st.hist + 1⟩
    have hAbs' : baseHeap.rep st'.abs w.points st'.hist := by
      rw [hpts]; exact (baseHeap.insert_ok hAt.abs_rep p hfresh).1
    exact ⟨t, owned', st', work, run.mono le_rfl hSz, htHeap, htDis,
      baseAt_of_secondary htRep hexW htKeys htLk hNil' hAbs', rfl, hpts, rfl, hpres, hWork⟩
  delete_runs := by
    intro s owned frame r a st p hheap hdis hAt hmem hptr hx hy
    obtain ⟨t, owned', w, work, run, htHeap, htDis, htRep, hexW, htKeys, htLk, hNil', hpts, hpres, hpaid⟩ :=
      widen_edit_runs true s owned frame r a st p hheap hdis hAt hmem hptr hx hy
    have hSz : s.size + 8 + 6 * st.image.points.card ≤ baseSpaceC * (1 + st.hist) + frame.keys.card := by
      have h1 : s.size ≤ owned.keys.card + frame.keys.card := by
        unfold Store.size; rw [hheap, Finmap.keys_union]; exact Finset.card_union_le ..
      have h2 := hAt.stored.space
      rw [hAt.keys_eq, names, Finset.card_insert_of_notMem hAt.a_out] at h1
      have h3 := hAt.count
      unfold baseSpaceC; omega
    have hWork : work + w.credit ≤
        st.image.credit + baseRate * (st.hist * logBudget st.hist + logBudget (st.hist + 1)) := by
      have hc := hAt.count
      have hlog1 := Rebuild.logBudget_mono hc
      have hlog2 : logBudget st.image.points.card ≤ logBudget (st.hist + 1) :=
        Rebuild.logBudget_mono (by omega)
      have hpos2 : 1 ≤ logBudget (st.hist + 1) := Nat.le_add_right 1 _
      simp only [ResidentBase.editCost, ite_true] at hpaid
      have hmul : st.image.points.card * logBudget st.image.points.card ≤ st.hist * logBudget st.hist :=
        Nat.mul_le_mul hc hlog1
      have hsplit : ResidentBase.deleteRate * (1 + st.image.points.card) * logBudget st.image.points.card =
          ResidentBase.deleteRate * logBudget st.image.points.card +
          ResidentBase.deleteRate * (st.image.points.card * logBudget st.image.points.card) := by ring
      have h1 := Nat.mul_le_mul_left ResidentBase.deleteRate hlog2
      have h2 := Nat.mul_le_mul_left ResidentBase.deleteRate hmul
      have hR : ResidentBase.deleteRate + 60 ≤ baseRate := le_trans (le_max_right ..) (le_max_right ..)
      have h3 := Nat.mul_le_mul_right (st.hist * logBudget st.hist + logBudget (st.hist + 1)) hR
      nlinarith only [hpaid, hsplit, h1, h2, h3, hpos2]
    let st' : BaseState := ⟨w, (baseHeap.delete st.abs p).ret, st.hist⟩
    have hAbs' : baseHeap.rep st'.abs w.points st'.hist := by
      rw [hpts]; exact (baseHeap.delete_ok hAt.abs_rep p hmem).1
    exact ⟨t, owned', st', work, run.mono le_rfl hSz, htHeap, htDis,
      baseAt_of_secondary htRep hexW htKeys htLk hNil' hAbs', rfl, hpts, rfl, hpres, hWork⟩
  clear_runs := by
    intro s owned frame r a st hheap hdis hAt hptr
    have rep : SecondaryHeader.At (Barrier.projectN 6 s.heap) r a st.image st.hist :=
      hheap ▸ (hheap ▸ hAt).toSecondary
    let base : SecondaryHeader.Mem := ⟨(Store.base (R := 39) (K := 1) s).reg, Barrier.projectN 6 s.heap⟩
    obtain ⟨t6, run6, rep6, _, keys6, kept6, hdr6⟩ := SecondaryHeader.clear_runs base rep hptr
    have lift := clear_stable.runs (Barrier.extraN 6 s.heap) run6
    have banked := (RecordFields.routine SecondaryHeader.clear 6).bank_runs (s.extra (K := 1)) lift
    have eqS : (RecordFields.store (Barrier.extraN 6 s.heap) base).extend (s.extra (K := 1)) = s := by
      have h1 : RecordFields.store (Barrier.extraN 6 s.heap) base = s.base (K := 1) :=
        Store.mk.injEq .. |>.mpr ⟨rfl, Barrier.heap_projectN 6 s.heap⟩
      rw [h1, Store.extend_base]
    rw [eqS] at banked
    let t := (RecordFields.store (Barrier.extraN 6 s.heap) t6).extend (s.extra (K := 1))
    have hProj : Barrier.projectN 6 t.heap = t6.heap := Barrier.projectN_heap ..
    have hTKeys : t.heap.keys = s.heap.keys \ st.image.rows := by
      rw [← Barrier.projectN_keys 6 t.heap, hProj, keys6]; simp [base]
    have hEmptyNames : names emptyImage a = {a} := by
      simp [names, emptyImage, Image.rows, ResidentBase.emptyChart, ResidentBase.footprint]
    have hSub : names emptyImage a ⊆ t.heap.keys := by
      rw [hTKeys, hEmptyNames]
      have haS : a ∈ s.heap.keys := by
        rw [hheap, Finmap.keys_union]
        exact Finset.mem_union_left _ (hAt.keys_eq ▸ Finset.mem_insert_self ..)
      exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨haS, rep.header_external⟩)
    have hDiff : t.heap.keys \ names emptyImage a = frame.keys := by
      rw [hTKeys, hheap, Finmap.keys_union, hAt.keys_eq, hEmptyNames]
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton, names, Finset.mem_insert]
      constructor
      · rintro ⟨⟨(rfl | hr) | hf, hnr⟩, hna⟩
        · exact (hna rfl).elim
        · exact (hnr hr).elim
        · exact hf
      · intro hf
        have hnotOwn : i ∉ names st.image a := fun h => hdis i (Finmap.mem_keys.mp (hAt.keys_eq ▸ h)) (Finmap.mem_keys.mp hf)
        simp only [names, Finset.mem_insert, not_or] at hnotOwn
        exact ⟨⟨.inr hf, hnotOwn.2⟩, hnotOwn.1⟩
    have hKeepFrame : ∀ i ∈ frame.keys, t.heap.lookup i = frame.lookup i := by
      intro i hf
      have hnotOwn : i ∉ names st.image a := fun h => hdis i (Finmap.mem_keys.mp (hAt.keys_eq ▸ h)) (Finmap.mem_keys.mp hf)
      simp only [names, Finset.mem_insert, not_or] at hnotOwn
      change (RecordFields.heap (Barrier.extraN 6 s.heap) t6.heap).lookup i = frame.lookup i
      rw [RecordFields.lookup, kept6 i hnotOwn.1 hnotOwn.2]
      change Option.map (fun r => RecordFields.extend r (Barrier.extraN 6 s.heap i))
        ((Barrier.projectN 6 s.heap).lookup i) = frame.lookup i
      rw [← RecordFields.lookup, Barrier.heap_projectN 6 s.heap, hheap,
        Finmap.lookup_union_right (fun hm => hdis i hm (Finmap.mem_keys.mp hf))]
    obtain ⟨hTEq, hTDis, hTOwnKeys, hTOwnLk⟩ := split_rows hSub hDiff hKeepFrame
    let owned' := restrictRows t.heap (names emptyImage a) hSub
    have hCard : st.image.points.card ≤ owned.keys.card := by
      rw [hAt.keys_eq, names, Finset.card_insert_of_notMem rep.header_external,
        Image.points, ResidentBase.points_card rep.state.input]
      have hle : (InputRows.names st.image.inputs).card ≤ st.image.rows.card :=
        Finset.card_le_card Finset.subset_union_left
      have hnames : (InputRows.names st.image.inputs).card = st.image.inputs.length := by
        simp [InputRows.names, List.toFinset_card_of_nodup rep.state.input.unique]
      omega
    have hNil' : ∀ i ∈ owned'.keys, ∀ row, owned'.lookup i = some row →
        row 6 = .nil ∧ row 7 = .nil ∧ row 8 = .nil ∧ row 9 = .nil := by
      intro i hi row lk
      have hEqA : i = a := by
        have : i ∈ names emptyImage a := hTOwnKeys ▸ hi
        simpa [hEmptyNames] using this
      subst i
      obtain ⟨oldA, oldRd, _, h6, h7, h8, h9⟩ := hAt.header
      have haS : s.heap.lookup a = some oldA := by
        rw [hheap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some oldRd)]; exact oldRd
      have haT : t.heap.lookup a = some row := (hTOwnLk a hi).symm.trans lk
      change (RecordFields.heap (Barrier.extraN 6 s.heap) t6.heap).lookup a = some row at haT
      rw [RecordFields.lookup] at haT
      obtain ⟨row6, _, rfl⟩ := Option.map_eq_some_iff.mp haT
      exact ⟨by change (RecordFields.extend row6 _) (Fin.natAdd 6 0) = _; rw [RecordFields.last]; simpa [Barrier.extraN, haS, Barrier.extraRow] using h6,
             by change (RecordFields.extend row6 _) (Fin.natAdd 6 1) = _; rw [RecordFields.last]; simpa [Barrier.extraN, haS, Barrier.extraRow] using h7,
             by change (RecordFields.extend row6 _) (Fin.natAdd 6 2) = _; rw [RecordFields.last]; simpa [Barrier.extraN, haS, Barrier.extraRow] using h8,
             by change (RecordFields.extend row6 _) (Fin.natAdd 6 3) = _; rw [RecordFields.last]; simpa [Barrier.extraN, haS, Barrier.extraRow] using h9⟩
    have hHexEmpty : emptyImage.chart.rows.toFinset =
        NeighborPayload.active emptyImage.chart.tree emptyImage.chart.ids := by
      simp [emptyImage, ResidentBase.emptyChart, NeighborPayload.active, Columns.TreeMachine.names]
    have hBaseSize : base.size = s.size := by simp [base, Store.size]
    refine ⟨t, owned', 28 + 28 * st.image.points.card,
      banked.mono le_rfl (by omega), hTEq, hTDis,
      baseAt_of_secondary (hProj.symm ▸ rep6) hHexEmpty hTOwnKeys hTOwnLk hNil' baseHeap.empty_rep, ?_, ?_⟩
    · intro oldA newA hOld hNew
      have haOwn : a ∈ owned.keys := hAt.keys_eq ▸ Finset.mem_insert_self ..
      have haOwn' : a ∈ owned'.keys := hTOwnKeys ▸ Finset.mem_insert_self ..
      have haS : s.heap.lookup a = some oldA := by
        rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp haOwn)]; exact hOld
      have haT : t.heap.lookup a = some newA := (hTOwnLk a haOwn').symm.trans hNew
      have hBaseA : base.heap.lookup a = some (Barrier.projectRow 6 oldA) := by
        simp [base, haS]
      have hT6A := hdr6 _ hBaseA
      have hTA' : t.heap.lookup a =
          some (RecordFields.extend (published (Barrier.projectRow 6 oldA) emptyImage 0)
            (Barrier.extraRow 6 oldA)) := by
        change (RecordFields.heap (Barrier.extraN 6 s.heap) t6.heap).lookup a = _
        rw [RecordFields.lookup, hT6A, Option.map_some]
        simp only [Barrier.extraN, haS]
      rw [Option.some.inj (haT.symm.trans hTA')]
      refine ⟨?_, ?_, ?_, ?_⟩
      · change (RecordFields.extend _ _) (Fin.castAdd 6 (3 : Fin 6)) = oldA 3; rw [RecordFields.first]; rfl
      · change (RecordFields.extend _ _) (Fin.castAdd 6 (5 : Fin 6)) = oldA 5; rw [RecordFields.first]; rfl
      · change (RecordFields.extend _ _) (Fin.natAdd 6 (4 : Fin 6)) = oldA 10; rw [RecordFields.last]; rfl
      · change (RecordFields.extend _ _) (Fin.natAdd 6 (5 : Fin 6)) = oldA 11; rw [RecordFields.last]; rfl
    · unfold baseClearC; omega

end DCH.Unified.Outer
