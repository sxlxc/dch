module

public import DCH.Unified.Outer.BaseSecondary
public import DCH.Parametric.TicketTreePool
public import DCH.Parametric.TicketTreeDelete
public import DCH.Parametric.TicketTreeGrowth
public import DCH.Parametric.TicketTreePrice
public import DCH.Hull.ChartEpochPrepend
public import DCH.Queries.Stores
public import DCH.Hull.SingleChart
import Mathlib.Tactic

/-! Query widening at `F = 12`, live-point registry lifted cleanly from `F = 6`
to `F = 12`, and global rebuilding turning any `PhysSecondary hp X` (for
`hp : Parametric.Heap V logBudget`) into `SingleChart.Spec` and
`HullProgram.ExistsWithBounds`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Outer
open PointerMachine HeapFrame Parametric RecordFields Protection FingerTree.Code.Flow
open Primal.Physical Primal.Physical.ChartIndex Primal.Physical.ChartArena
open Primal.Physical.ChartIndex.Growth.Epoch
open DCH.Parametric.Outer
open Merger.Physical.BridgeCode (Script Atom assign ops load)
open VerticalFold (SmallReply smallPort)
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (Kept)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open scoped Classical

/-! ### Part 1: Widening 4-field queries (`Barrier.widenQuery`) to `4 + K` fields -/

private theorem guarded_of_closed {r : ℕ} {h : Rows 4} {root : Word}
    (closed : ChartIndex.Closed h root) (s : Store r 4) (keep : Kept h s.heap)
    (g : ℕ) (absent : g ∉ h.keys) (live : g ∈ s.heap.keys)
    (ports : ∀ i, s.reg i = root ∨ ∀ j, s.reg i ≠ .ptr j) :
    ∃ D, g ∈ D ∧ Guard D s := by
  obtain ⟨A, sub, ptr, rows⟩ := closed
  let D := s.heap.keys \ A
  have safe {w} (hw : ChartIndex.Within A w) : Avoid D w :=
    fun j hj eq => (Finset.mem_sdiff.mp hj).2 (hw j eq)
  refine ⟨D, Finset.mem_sdiff.mpr ⟨live, fun m => absent (sub m)⟩, Finset.sdiff_subset, ?_, ?_⟩
  · intro i
    rcases ports i with eq | abs_
    · rw [eq]; exact safe ptr
    · exact fun j _ => abs_ j
  · intro i row out rd f
    have local_ : i ∈ A := by
      by_contra miss
      exact out (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, miss⟩)
    obtain ⟨v, rv⟩ := Finmap.mem_iff.mp (sub local_)
    have eq := Option.some.inj ((keep i v rv).symm.trans rd)
    subst row
    exact safe (rows i local_ v rv f)

private theorem undo_barrier (K : ℕ) (h : Rows (4 + K)) {g : ℕ} (absent : g ∉ h.keys) :
    (RecordFields.heap (Barrier.extraN K h)
      ((Barrier.projectN K h).insert g (fun _ => .nil))).erase g = h := by
  have freshP : g ∉ (Barrier.projectN K h).keys := by simpa using absent
  have eq1 : RecordFields.cleared (Barrier.extraN K h) g = Barrier.extraN K h := by
    unfold RecordFields.cleared
    rw [← Barrier.extraN_outside K h absent, Function.update_eq_self]
  rw [← eq1, RecordFields.allocate (Barrier.extraN K h) (Barrier.projectN K h) g freshP,
    Barrier.heap_projectN K h]
  apply Finmap.ext_lookup
  intro i
  by_cases eq : i = g
  · subst i
    simp [Finmap.lookup_eq_none.mpr (show g ∉ h from by simpa [Finmap.mem_keys] using absent)]
  · simp [Finmap.lookup_erase_ne eq, Finmap.lookup_insert_of_ne _ eq]

private theorem cleared_port {d : ℕ} (s : Store (3 + d) 4) (i : Fin 3) :
    (ClearRegisters.clean s (ChartIndex.clearList d)).reg (smallPort d i) = s.reg (smallPort d i) := by
  have bound : ¬ 3 ≤ i.val := by omega
  simp [ClearRegisters.clean, ChartIndex.clearList, smallPort, bound]

private theorem cleared_guarded_ports {d : ℕ} (s : Store (3 + d) 4) (x y : ℝ)
    (left : s.reg (smallPort d 1) = .scalar x) (right : s.reg (smallPort d 2) = .scalar y)
    (j : Fin (3 + d)) :
    let z := ClearRegisters.clean s (ChartIndex.clearList d)
    z.reg j = s.reg (smallPort d 0) ∨ ∀ i, z.reg j ≠ .ptr i := by
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · dsimp only
    change (ClearRegisters.clean s (ChartIndex.clearList d)).reg (smallPort d a) = _ ∨
      ∀ i, (ClearRegisters.clean s (ChartIndex.clearList d)).reg (smallPort d a) ≠ .ptr i
    rw [cleared_port]
    fin_cases a
    · exact .inl rfl
    · exact .inr fun _ h => Word.noConfusion (left.symm.trans h)
    · exact .inr fun _ h => Word.noConfusion (right.symm.trans h)
  · simp [ClearRegisters.clean, ChartIndex.clearList]

private theorem smallPort_zero_eq (d : ℕ) :
    smallPort d 0 = (⟨0, by omega⟩ : Fin (3 + d)) := by
  ext; simp [smallPort]

/-- Execute `Barrier.widenQuery K P` on any 4-field read-only query routine `P`
whose root is closed inside a subheap `h` kept in `Barrier.projectN K s.heap`.
Preserves `s.heap` identically with zero assumptions on extra fields or caller frame. -/
theorem widenQuery_runs (K : ℕ) {d : ℕ} (P : Routine (3 + d) 4)
    (s : Store ((3 + d) + 1) (4 + K)) {h : Rows 4}
    (closed : ChartIndex.Closed h (s.reg (Fin.castAdd 1 (smallPort d 0))))
    (kept : Kept h (Barrier.projectN K s.heap))
    (p : Point) (x : s.reg (Fin.castAdd 1 (smallPort d 1)) = .scalar p.1)
    (y : s.reg (Fin.castAdd 1 (smallPort d 2)) = .scalar p.2)
    (time space : ℕ) (answer : Option Point → Prop)
    (call : ∀ z : Store (3 + d) 4, Kept h z.heap →
      z.reg (smallPort d 0) = s.reg (Fin.castAdd 1 (smallPort d 0)) →
      z.reg (smallPort d 1) = .scalar p.1 → z.reg (smallPort d 2) = .scalar p.2 →
      ∃ t a, P.Runs z t time (z.size + space) ∧ t.heap = z.heap ∧ SmallReply t a ∧ answer a) :
    ∃ u a, (Barrier.widenQuery K P).Runs s u (time + ChartIndex.widthCost d) (s.size + (space + 1)) ∧
      u.heap = s.heap ∧ SmallReply (Store.base (K := 1) u) a ∧ answer a := by
  let g := s.heap.keys.sup Nat.succ
  let gReg : Fin ((3 + d) + 1) := Fin.last (3 + d)
  let r0 : Fin (3 + d) := ⟨0, by omega⟩
  let scratch := ChartIndex.clearList d
  have fresh : g ∉ s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have freshP : g ∉ (Barrier.projectN K s.heap).keys := by simpa using fresh
  have oldH : ∀ i ∈ h.keys, i ∈ s.heap.keys := by
    intro i hi
    obtain ⟨v, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hi)
    have hmem : i ∈ (Barrier.projectN K s.heap).keys := Finmap.mem_of_lookup_eq_some (kept i v rd)
    simpa using hmem
  let m : Store ((3 + d) + 1) (4 + K) :=
    ⟨Function.update s.reg gReg (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 : (Barrier.allocReg gReg).Runs s m 1 (s.size + 1) := Barrier.allocReg_runs s gReg
  let base : Store (3 + d) 4 :=
    ⟨(Store.base (K := 1) s).reg, (Barrier.projectN K s.heap).insert g (fun _ => .nil)⟩
  have baseKeys : base.heap.keys = insert g s.heap.keys := by
    ext i
    rw [Finset.mem_insert, ← Barrier.projectN_keys K s.heap, Finmap.mem_keys, Finmap.mem_keys]
    exact Finmap.mem_insert
  have baseSize : base.size = s.size + 1 := by
    change base.heap.keys.card = s.heap.keys.card + 1
    rw [baseKeys, Finset.card_insert_of_notMem fresh]
  let z := ClearRegisters.clean base scratch
  have clr4 : ((ClearRegisters.code scratch).code r0).Runs base z (2 * scratch.length) base.size :=
    ClearRegisters.runs base scratch r0
  have clrL : (RecordFields.routine ((ClearRegisters.code scratch).code r0) K).Runs
      (RecordFields.store (Barrier.extraN K s.heap) base)
      (RecordFields.store (Barrier.extraN K s.heap) z) (2 * scratch.length) base.size :=
    (RecordFields.script_stable _ _).runs (Barrier.extraN K s.heap) clr4
  have keptZ : Kept h z.heap := by
    intro i v rd
    have hne : i ≠ g := fun eq => fresh (eq ▸ oldH i (Finmap.mem_of_lookup_eq_some rd))
    change ((Barrier.projectN K s.heap).insert g (fun _ => .nil)).lookup i = some v
    rw [Finmap.lookup_insert_of_ne _ hne]
    exact kept i v rd
  have gLiveZ : g ∈ z.heap.keys := by
    change g ∈ base.heap.keys; rw [baseKeys]; exact Finset.mem_insert_self ..
  have z0 : z.reg (smallPort d 0) = s.reg (Fin.castAdd 1 (smallPort d 0)) := cleared_port base 0
  have z1 : z.reg (smallPort d 1) = .scalar p.1 := (cleared_port base 1).trans x
  have z2 : z.reg (smallPort d 2) = .scalar p.2 := (cleared_port base 2).trans y
  obtain ⟨D, gInD, guardZ⟩ := guarded_of_closed closed z keptZ g (fun hi => fresh (oldH g hi)) gLiveZ
    (cleared_guarded_ports base p.1 p.2 x y)
  obtain ⟨t, ans, runP, tHeap, replyT, okAns⟩ := call z keptZ z0 z1 z2
  have blank : ∀ i, g < i → Barrier.extraN K s.heap i = fun _ => .nil := by
    intro i hi
    apply Barrier.extraN_outside K s.heap
    intro mem
    exact (not_le.mpr hi) (Nat.le_of_lt (Finset.le_sup (f := Nat.succ) mem))
  obtain ⟨liftP, _⟩ := Barrier.guarded_lift P K runP (Barrier.extraN K s.heap) blank gInD guardZ
  have seqL : (RecordFields.routine (Routine.seq r0 ((ClearRegisters.code scratch).code r0) P) K).Runs
      (RecordFields.store (Barrier.extraN K s.heap) base)
      (RecordFields.store (Barrier.extraN K s.heap) t)
      (2 * scratch.length + 1 + time) (max base.size (z.size + space)) := by
    rw [routine_seq]
    exact Routine.seq_runs r0 clrL liftP
  have mHeap : RecordFields.heap (Barrier.extraN K s.heap) base.heap = m.heap := by
    have eq1 : RecordFields.cleared (Barrier.extraN K s.heap) g = Barrier.extraN K s.heap := by
      unfold RecordFields.cleared
      rw [← Barrier.extraN_outside K s.heap fresh, Function.update_eq_self]
    change RecordFields.heap (Barrier.extraN K s.heap) ((Barrier.projectN K s.heap).insert g (fun _ => .nil)) =
      s.heap.insert g (fun _ => .nil)
    rw [← eq1, RecordFields.allocate (Barrier.extraN K s.heap) (Barrier.projectN K s.heap) g freshP,
      Barrier.heap_projectN K s.heap]
  have castNe (i : Fin (3 + d)) : Fin.castAdd 1 i ≠ gReg := by
    intro eq; have := congrArg Fin.val eq; simp [gReg] at this; omega
  have mBase : Store.base (K := 1) m = RecordFields.store (Barrier.extraN K s.heap) base := by
    refine Store.mk.injEq .. |>.mpr ⟨?_, mHeap.symm⟩
    funext i
    change Function.update s.reg gReg (.ptr g) (Fin.castAdd 1 i) = s.reg (Fin.castAdd 1 i)
    exact Function.update_of_ne (castNe i) ..
  have mExtra : Store.extra (K := 1) m = fun _ => .ptr g := by
    funext i; fin_cases i
    change Function.update s.reg gReg (.ptr g) (Fin.natAdd (3 + d) (0 : Fin 1)) = .ptr g
    have hl : Fin.natAdd (3 + d) (0 : Fin 1) = gReg := by ext; simp [gReg]
    rw [hl, Function.update_self]
  have step2 := Routine.bank_runs
    (RecordFields.routine (Routine.seq r0 ((ClearRegisters.code scratch).code r0) P) K)
    (fun _ : Fin 1 => Word.ptr g) seqL
  have eqStart : (RecordFields.store (Barrier.extraN K s.heap) base).extend (fun _ : Fin 1 => Word.ptr g) = m := by
    rw [← mBase, ← mExtra, Store.extend_base]
  rw [eqStart] at step2
  let mid := (RecordFields.store (Barrier.extraN K s.heap) t).extend (fun _ : Fin 1 => Word.ptr g)
  have tHeapBase : t.heap = base.heap := tHeap
  have gLiveMid : g ∈ mid.heap := by
    change g ∈ RecordFields.heap (Barrier.extraN K s.heap) t.heap
    rw [tHeapBase, mHeap]; exact Finmap.mem_insert.mpr (.inl rfl)
  have midPtr : mid.reg gReg = .ptr g := by
    have hl : gReg = Fin.natAdd (3 + d) (0 : Fin 1) := by ext; simp [gReg]
    rw [hl]; dsimp only [mid, Store.extend]; exact Fin.addCases_right ..
  let out : Store ((3 + d) + 1) (4 + K) := ⟨mid.reg, mid.heap.erase g⟩
  have step3 : (Barrier.freeReg gReg).Runs mid out 1 mid.size :=
    Barrier.freeReg_runs mid gReg midPtr gLiveMid
  have whole := Routine.seq_runs gReg step1 (Routine.seq_runs gReg step2 step3)
  have hOutHeap : out.heap = s.heap := by
    change (RecordFields.heap (Barrier.extraN K s.heap) t.heap).erase g = s.heap
    rw [tHeapBase]
    exact undo_barrier K s.heap fresh
  have hBaseOut : Store.base (K := 1) out = ⟨t.reg, out.heap⟩ := by
    refine Store.mk.injEq .. |>.mpr ⟨?_, rfl⟩
    funext i; dsimp only [Store.base, out, mid, Store.extend, RecordFields.store]
    exact Fin.addCases_left ..
  have hReply : SmallReply (Store.base (K := 1) out) ans := by
    rw [hBaseOut]
    cases ans with
    | none => exact replyT
    | some q => exact replyT
  have hZsize : z.size = s.size + 1 := baseSize
  have hMidSize : mid.size = s.size + 1 := by
    change (RecordFields.heap (Barrier.extraN K s.heap) t.heap).keys.card = s.size + 1
    rw [RecordFields.keys, tHeapBase]; exact baseSize
  refine ⟨out, ans, whole.mono ?_ ?_, hOutHeap, hReply, okAns⟩
  · unfold ChartIndex.widthCost; dsimp only [scratch]; omega
  · omega

/-- Execute `Barrier.widenQuery K (derefCode P)` when `reg 0 = .ptr a`, `a` is
a bridge header with `h.lookup a = some aRow`, and `aRow 0` is closed inside `h`.
Reads ONLY field `0` of `a` (before entering `Guard`), imposing zero assumptions
on `a[1..3]`, extra fields `4..4+K-1`, or caller `frame`. -/
theorem widenDerefQuery_runs (K : ℕ) {d : ℕ} (P : Routine (3 + d) 4)
    (s : Store ((3 + d) + 1) (4 + K)) {h : Rows 4} {a : ℕ} {aRow : Fin 4 → Word}
    (ptrA : s.reg (Fin.castAdd 1 (smallPort d 0)) = .ptr a)
    (rdA : h.lookup a = some aRow)
    (closed : ChartIndex.Closed h (aRow 0))
    (kept : Kept h (Barrier.projectN K s.heap))
    (p : Point) (x : s.reg (Fin.castAdd 1 (smallPort d 1)) = .scalar p.1)
    (y : s.reg (Fin.castAdd 1 (smallPort d 2)) = .scalar p.2)
    (time space : ℕ) (answer : Option Point → Prop)
    (call : ∀ z : Store (3 + d) 4, Kept h z.heap →
      z.reg (smallPort d 0) = aRow 0 →
      z.reg (smallPort d 1) = .scalar p.1 → z.reg (smallPort d 2) = .scalar p.2 →
      ∃ t ans, P.Runs z t time (z.size + space) ∧ t.heap = z.heap ∧ SmallReply t ans ∧ answer ans) :
    ∃ u ans, (Barrier.widenQuery K (derefCode P)).Runs s u
        (time + ChartIndex.widthCost d + 2) (s.size + (space + 1)) ∧
      u.heap = s.heap ∧ SmallReply (Store.base (K := 1) u) ans ∧ answer ans := by
  let g := s.heap.keys.sup Nat.succ
  let gReg : Fin ((3 + d) + 1) := Fin.last (3 + d)
  let r0 : Fin (3 + d) := ⟨0, by omega⟩
  let sp0 : Fin (3 + d) := smallPort d 0
  let scratch := ChartIndex.clearList d
  have hsp : sp0 = r0 := smallPort_zero_eq d
  have fresh : g ∉ s.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have freshP : g ∉ (Barrier.projectN K s.heap).keys := by simpa using fresh
  have oldH : ∀ i ∈ h.keys, i ∈ s.heap.keys := by
    intro i hi
    obtain ⟨v, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hi)
    have hmem : i ∈ (Barrier.projectN K s.heap).keys := Finmap.mem_of_lookup_eq_some (kept i v rd)
    simpa using hmem
  let m : Store ((3 + d) + 1) (4 + K) :=
    ⟨Function.update s.reg gReg (.ptr g), s.heap.insert g (fun _ => .nil)⟩
  have step1 : (Barrier.allocReg gReg).Runs s m 1 (s.size + 1) := Barrier.allocReg_runs s gReg
  let base : Store (3 + d) 4 :=
    ⟨(Store.base (K := 1) s).reg, (Barrier.projectN K s.heap).insert g (fun _ => .nil)⟩
  have baseKeys : base.heap.keys = insert g s.heap.keys := by
    ext i
    rw [Finset.mem_insert, ← Barrier.projectN_keys K s.heap, Finmap.mem_keys, Finmap.mem_keys]
    exact Finmap.mem_insert
  have baseSize : base.size = s.size + 1 := by
    change base.heap.keys.card = s.heap.keys.card + 1
    rw [baseKeys, Finset.card_insert_of_notMem fresh]
  let z := ClearRegisters.clean base scratch
  have clr4 : ((ClearRegisters.code scratch).code r0).Runs base z (2 * scratch.length) base.size :=
    ClearRegisters.runs base scratch r0
  have clrL : (RecordFields.routine ((ClearRegisters.code scratch).code r0) K).Runs
      (RecordFields.store (Barrier.extraN K s.heap) base)
      (RecordFields.store (Barrier.extraN K s.heap) z) (2 * scratch.length) base.size :=
    (RecordFields.script_stable _ _).runs (Barrier.extraN K s.heap) clr4
  have keptZ : Kept h z.heap := by
    intro i v rd
    have hne : i ≠ g := fun eq => fresh (eq ▸ oldH i (Finmap.mem_of_lookup_eq_some rd))
    change ((Barrier.projectN K s.heap).insert g (fun _ => .nil)).lookup i = some v
    rw [Finmap.lookup_insert_of_ne _ hne]
    exact kept i v rd
  have z0 : z.reg sp0 = .ptr a := (cleared_port base 0).trans ptrA
  have z1 : z.reg (smallPort d 1) = .scalar p.1 := (cleared_port base 1).trans x
  have z2 : z.reg (smallPort d 2) = .scalar p.2 := (cleared_port base 2).trans y
  have rdZ : z.heap.lookup a = some aRow := keptZ a aRow rdA
  let z' : Store (3 + d) 4 := z.put sp0 (aRow 0)
  have loadEv : (Merger.Physical.BridgeCode.load (F := 4) sp0 0 sp0).exec z = some z' := by
    simp [Merger.Physical.BridgeCode.load, Script.exec, Atom.exec, z0, rdZ, z']
  have load4 := ((Merger.Physical.BridgeCode.load (F := 4) sp0 0 sp0).sound sp0 loadEv).1
  have loadL : (RecordFields.routine ((Merger.Physical.BridgeCode.load (F := 4) sp0 0 sp0).code sp0) K).Runs
      (RecordFields.store (Barrier.extraN K s.heap) z)
      (RecordFields.store (Barrier.extraN K s.heap) z') 1 z.size :=
    (RecordFields.script_stable _ _).runs (Barrier.extraN K s.heap) load4
  have gLiveZ' : g ∈ z'.heap.keys := by
    change g ∈ base.heap.keys; rw [baseKeys]; exact Finset.mem_insert_self ..
  have hPortsZ' : ∀ j : Fin (3 + d), z'.reg j = aRow 0 ∨ ∀ i, z'.reg j ≠ .ptr i := by
    intro j
    by_cases eq : j = sp0
    · subst eq; left; simp [z', Store.put]
    · right
      have hne : z'.reg j = z.reg j := Function.update_of_ne eq ..
      rw [hne]
      rcases cleared_guarded_ports base p.1 p.2 x y j with h0 | hnp
      · exfalso
        have h1 : j.val < 3 ∨ 3 ≤ j.val := lt_or_ge j.val 3
        rcases h1 with hlt | hge
        · have hj : j = smallPort d ⟨j.val, hlt⟩ := by ext; simp [smallPort]
          rw [hj, cleared_port] at h0
          have hjne : (⟨j.val, hlt⟩ : Fin 3) ≠ 0 := by
            intro h; apply eq; rw [hj, h]
          have hcase : (⟨j.val, hlt⟩ : Fin 3) = 1 ∨ (⟨j.val, hlt⟩ : Fin 3) = 2 := by
            have := Fin.is_lt (⟨j.val, hlt⟩ : Fin 3); omega
          rcases hcase with h1' | h2'
          · rw [h1'] at h0; exact Word.noConfusion ((x.symm.trans h0).trans ptrA)
          · rw [h2'] at h0; exact Word.noConfusion ((y.symm.trans h0).trans ptrA)
        · have hnil : z.reg j = .nil := by simp [z, ClearRegisters.clean, scratch, ChartIndex.clearList, hge]
          exact Word.noConfusion ((hnil.symm.trans h0).trans ptrA)
      · exact hnp
  obtain ⟨D, gInD, guardZ'⟩ := guarded_of_closed closed z' keptZ g (fun hi => fresh (oldH g hi)) gLiveZ' hPortsZ'
  have z'0 : z'.reg (smallPort d 0) = aRow 0 := by simp [z', Store.put, sp0]
  have z'1 : z'.reg (smallPort d 1) = .scalar p.1 := by
    have hne : smallPort d 1 ≠ sp0 := by
      intro h; have := congrArg Fin.val h; simp [sp0, smallPort] at this
    exact (Function.update_of_ne hne (aRow 0) z.reg).trans z1
  have z'2 : z'.reg (smallPort d 2) = .scalar p.2 := by
    have hne : smallPort d 2 ≠ sp0 := by
      intro h; have := congrArg Fin.val h; simp [sp0, smallPort] at this
    exact (Function.update_of_ne hne (aRow 0) z.reg).trans z2
  obtain ⟨t, ans, runP, tHeap, replyT, okAns⟩ := call z' keptZ z'0 z'1 z'2
  have blank : ∀ i, g < i → Barrier.extraN K s.heap i = fun _ => .nil := by
    intro i hi
    apply Barrier.extraN_outside K s.heap
    intro mem
    exact (not_le.mpr hi) (Nat.le_of_lt (Finset.le_sup (f := Nat.succ) mem))
  obtain ⟨liftP, _⟩ := Barrier.guarded_lift P K runP (Barrier.extraN K s.heap) blank gInD guardZ'
  have derefL : (RecordFields.routine (derefCode P) K).Runs
      (RecordFields.store (Barrier.extraN K s.heap) z)
      (RecordFields.store (Barrier.extraN K s.heap) t) (1 + 1 + time) (max z.size (z'.size + space)) := by
    unfold derefCode
    rw [routine_seq]
    exact Routine.seq_runs sp0 loadL liftP
  have seqL : (RecordFields.routine (Routine.seq r0 ((ClearRegisters.code scratch).code r0) (derefCode P)) K).Runs
      (RecordFields.store (Barrier.extraN K s.heap) base)
      (RecordFields.store (Barrier.extraN K s.heap) t)
      (2 * scratch.length + 1 + (1 + 1 + time)) (max base.size (max z.size (z'.size + space))) := by
    rw [routine_seq]
    exact Routine.seq_runs r0 clrL derefL
  have mHeap : RecordFields.heap (Barrier.extraN K s.heap) base.heap = m.heap := by
    have eq1 : RecordFields.cleared (Barrier.extraN K s.heap) g = Barrier.extraN K s.heap := by
      unfold RecordFields.cleared
      rw [← Barrier.extraN_outside K s.heap fresh, Function.update_eq_self]
    change RecordFields.heap (Barrier.extraN K s.heap) ((Barrier.projectN K s.heap).insert g (fun _ => .nil)) =
      s.heap.insert g (fun _ => .nil)
    rw [← eq1, RecordFields.allocate (Barrier.extraN K s.heap) (Barrier.projectN K s.heap) g freshP,
      Barrier.heap_projectN K s.heap]
  have castNe (i : Fin (3 + d)) : Fin.castAdd 1 i ≠ gReg := by
    intro eq; have := congrArg Fin.val eq; simp [gReg] at this; omega
  have mBase : Store.base (K := 1) m = RecordFields.store (Barrier.extraN K s.heap) base := by
    refine Store.mk.injEq .. |>.mpr ⟨?_, mHeap.symm⟩
    funext i
    change Function.update s.reg gReg (.ptr g) (Fin.castAdd 1 i) = s.reg (Fin.castAdd 1 i)
    exact Function.update_of_ne (castNe i) ..
  have mExtra : Store.extra (K := 1) m = fun _ => .ptr g := by
    funext i; fin_cases i
    change Function.update s.reg gReg (.ptr g) (Fin.natAdd (3 + d) (0 : Fin 1)) = .ptr g
    have hl : Fin.natAdd (3 + d) (0 : Fin 1) = gReg := by ext; simp [gReg]
    rw [hl, Function.update_self]
  have step2 := Routine.bank_runs
    (RecordFields.routine (Routine.seq r0 ((ClearRegisters.code scratch).code r0) (derefCode P)) K)
    (fun _ : Fin 1 => Word.ptr g) seqL
  have eqStart : (RecordFields.store (Barrier.extraN K s.heap) base).extend (fun _ : Fin 1 => Word.ptr g) = m := by
    rw [← mBase, ← mExtra, Store.extend_base]
  rw [eqStart] at step2
  let mid := (RecordFields.store (Barrier.extraN K s.heap) t).extend (fun _ : Fin 1 => Word.ptr g)
  have tHeapBase : t.heap = base.heap := tHeap
  have gLiveMid : g ∈ mid.heap := by
    change g ∈ RecordFields.heap (Barrier.extraN K s.heap) t.heap
    rw [tHeapBase, mHeap]; exact Finmap.mem_insert.mpr (.inl rfl)
  have midPtr : mid.reg gReg = .ptr g := by
    have hl : gReg = Fin.natAdd (3 + d) (0 : Fin 1) := by ext; simp [gReg]
    rw [hl]; dsimp only [mid, Store.extend]; exact Fin.addCases_right ..
  let out : Store ((3 + d) + 1) (4 + K) := ⟨mid.reg, mid.heap.erase g⟩
  have step3 : (Barrier.freeReg gReg).Runs mid out 1 mid.size :=
    Barrier.freeReg_runs mid gReg midPtr gLiveMid
  have whole := Routine.seq_runs gReg step1 (Routine.seq_runs gReg step2 step3)
  have hOutHeap : out.heap = s.heap := by
    change (RecordFields.heap (Barrier.extraN K s.heap) t.heap).erase g = s.heap
    rw [tHeapBase]
    exact undo_barrier K s.heap fresh
  have hBaseOut : Store.base (K := 1) out = ⟨t.reg, out.heap⟩ := by
    refine Store.mk.injEq .. |>.mpr ⟨?_, rfl⟩
    funext i; dsimp only [Store.base, out, mid, Store.extend, RecordFields.store]
    exact Fin.addCases_left ..
  have hReply : SmallReply (Store.base (K := 1) out) ans := by
    rw [hBaseOut]
    cases ans with
    | none => exact replyT
    | some q => exact replyT
  have hZsize : z.size = s.size + 1 := baseSize
  have hZ'size : z'.size = s.size + 1 := baseSize
  have hMidSize : mid.size = s.size + 1 := by
    change (RecordFields.heap (Barrier.extraN K s.heap) t.heap).keys.card = s.size + 1
    rw [RecordFields.keys, tHeapBase]; exact baseSize
  refine ⟨out, ans, whole.mono ?_ ?_, hOutHeap, hReply, okAns⟩
  · unfold ChartIndex.widthCost; dsimp only [scratch]; omega
  · omega

/-! ### Part 2: Reachable-growth lifting and 12-field Live-Point Registry -/

private structure GrowingReachable {R F : ℕ} (P : Routine R F) : Type where
  S : Fin P.labels → Prop
  init : S P.first
  safe : ∀ pc, S pc → RecordFields.Allowed true (P.code pc)
  closed : ∀ {a b : P.machine.State}, S a.pc → P.machine.step a = some b → S b.pc

private theorem step_allowed_grow {M : PointerMachine} {s t : M.State}
    (safe : RecordFields.Allowed true (M.code s.pc)) (walk : M.step s = some t)
    (e : Extra K) (ready : RecordFields.Supported e s.heap) :
    stepExtra s e = e ∧ RecordFields.Supported e t.heap := by
  by_cases alloc : ∃ r n, M.code s.pc = .alloc r n
  · obtain ⟨r, n, op⟩ := alloc
    have same : e s.fresh = fun _ => .nil := ready _ (fresh_not_mem s)
    constructor
    · simp [stepExtra, op, RecordFields.cleared, ← same, Function.update_eq_self]
    · simp [PointerMachine.step, op] at walk
      subst t
      intro i miss
      apply ready i
      intro hi
      exact miss (Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (.inr (Finmap.mem_keys.mp hi))))
  · have plain : Arena.Plain (M.code s.pc) := by
      cases op : M.code s.pc <;> simp_all [Arena.Plain, RecordFields.Allowed]
    have eq := Arena.ordinary_keys walk plain
    constructor
    · cases op : M.code s.pc <;> simp_all [stepExtra, Arena.Plain]
    · intro i hi; rw [eq] at hi; exact ready i hi

private theorem GrowingReachable.runs {R F K : ℕ} {P : Routine R F}
    (gr : GrowingReachable P) (e : Extra K) {s t : Store R F} {k p}
    (ready : RecordFields.Supported e s.heap) (run : P.Runs s t k p) :
    (RecordFields.routine P K).Runs (RecordFields.store e s) (RecordFields.store e t) k p := by
  have lift {a b : P.machine.State} {n c} (path : Trace P.machine a b n c)
      (ha : gr.S a.pc) (supp : RecordFields.Supported e a.heap) :
      Trace (RecordFields.machine P.machine K) (RecordFields.state e a) (RecordFields.state e b) n c := by
    induction path with
    | refl a =>
      exact (Trace.refl (RecordFields.state e a)).weaken le_rfl
        (by change (RecordFields.heap e a.heap).keys.card ≤ _; rw [RecordFields.keys])
    | @step a b u n c taken _ ih =>
      obtain ⟨eq, more⟩ := step_allowed_grow (gr.safe a.pc ha) taken e supp
      have ev := RecordFields.step e taken
      rw [eq] at ev
      exact (Trace.step ev (ih (gr.closed ha taken) more)).weaken le_rfl
        (by change max (RecordFields.heap e a.heap).keys.card c ≤ _; rw [RecordFields.keys])
    | weaken _ ht hp ih => exact (ih ha supp).weaken ht hp
  obtain ⟨j, halt, path⟩ := run
  exact ⟨j, by simp [RecordFields.routine, halt, RecordFields.fields], lift path gr.init ready⟩

private def GrowingReachable.of_growing {R F : ℕ} {P : Routine R F} (ok : RecordFields.Growing P) :
    GrowingReachable P :=
  ⟨fun _ => True, trivial, fun pc _ => ok pc, fun _ _ => trivial⟩

private theorem nextPC_of_rename {M : PointerMachine} {L₁ : ℕ} {f : Fin L₁ → Fin M.labels}
    {op : Instruction (Fin M.registers) (Fin M.fields) (Fin L₁)}
    {a b : M.State} (hop : M.code a.pc = FingerTree.Code.Link.rename f op)
    (st : M.step a = some b) :
    ∃ l : Fin L₁, b.pc = f l := by
  cases op with
  | halt => simp [PointerMachine.step, hop, FingerTree.Code.Link.rename] at st
  | clear _ next | constant _ _ next | copy _ _ next | alloc _ next =>
    simp [PointerMachine.step, hop, FingerTree.Code.Link.rename] at st
    subst b; exact ⟨next, rfl⟩
  | arithmetic _ x y _ next =>
    cases hx : a.reg x <;> cases hy : a.reg y <;>
      simp [PointerMachine.step, hop, FingerTree.Code.Link.rename, hx, hy] at st
    subst b; exact ⟨next, rfl⟩
  | equal x y yes no =>
    simp [PointerMachine.step, hop, FingerTree.Code.Link.rename] at st
    subst b; split <;> [exact ⟨yes, rfl⟩; exact ⟨no, rfl⟩]
  | less x y yes no =>
    cases hx : a.reg x <;> cases hy : a.reg y <;>
      simp [PointerMachine.step, hop, FingerTree.Code.Link.rename, hx, hy] at st
    subst b; split <;> [exact ⟨yes, rfl⟩; exact ⟨no, rfl⟩]
  | read p _ _ next | write p _ _ next =>
    cases hp : a.reg p <;> simp [PointerMachine.step, hop, FingerTree.Code.Link.rename, hp] at st
    rename_i addr
    cases rd : a.heap.lookup addr <;> simp [rd] at st
    subst b; exact ⟨next, rfl⟩
  | release p next =>
    cases hp : a.reg p <;> simp [PointerMachine.step, hop, FingerTree.Code.Link.rename, hp] at st
    rename_i addr
    by_cases hl : addr ∈ a.heap <;> simp [guard, hl] at st
    subst b; exact ⟨next, rfl⟩

private theorem step_rename {R F : ℕ} {P Q : Routine R F} (f : Fin P.labels → Fin Q.labels)
    {i : Fin P.labels} {j : Fin Q.labels} {reg : Fin R → Word} {heap : Rows F}
    {b : Q.machine.State} (hcode : Q.code j = FingerTree.Code.Link.rename f (P.code i))
    (st : Q.machine.step ⟨j, reg, heap⟩ = some b) :
    ∃ a' : P.machine.State, P.machine.step ⟨i, reg, heap⟩ = some a' ∧ b.pc = f a'.pc := by
  cases op : P.code i with
  | halt => simp [PointerMachine.step, Routine.machine, hcode, op, FingerTree.Code.Link.rename] at st
  | clear _ next | constant _ _ next | copy _ _ next | alloc _ next =>
    simp [PointerMachine.step, Routine.machine, hcode, op, FingerTree.Code.Link.rename] at st
    subst b; exact ⟨_, by simp only [PointerMachine.step, Routine.machine, op]; rfl, rfl⟩
  | equal x y yes no =>
    simp [PointerMachine.step, Routine.machine, hcode, op, FingerTree.Code.Link.rename] at st
    subst b
    refine ⟨_, by simp only [PointerMachine.step, Routine.machine, op]; rfl, ?_⟩
    split <;> rfl
  | arithmetic aop x y dst next =>
    cases hx : reg x <;> cases hy : reg y <;>
      simp [PointerMachine.step, Routine.machine, hcode, op, FingerTree.Code.Link.rename, hx, hy] at st
    subst b; exact ⟨_, by simp only [PointerMachine.step, Routine.machine, op, hx, hy]; rfl, rfl⟩
  | less x y yes no =>
    cases hx : reg x <;> cases hy : reg y <;>
      simp [PointerMachine.step, Routine.machine, hcode, op, FingerTree.Code.Link.rename, hx, hy] at st
    subst b
    refine ⟨_, by simp only [PointerMachine.step, Routine.machine, op, hx, hy]; rfl, ?_⟩
    split <;> rfl
  | read p fld dst next | write p fld src next =>
    cases hp : reg p <;>
      simp [PointerMachine.step, Routine.machine, hcode, op, FingerTree.Code.Link.rename, hp] at st
    rename_i addr
    cases rd : heap.lookup addr <;> simp [rd] at st
    subst b; exact ⟨_, by simp only [PointerMachine.step, Routine.machine, op, hp, rd]; rfl, rfl⟩
  | release p next =>
    cases hp : reg p <;>
      simp [PointerMachine.step, Routine.machine, hcode, op, FingerTree.Code.Link.rename, hp] at st
    rename_i addr
    by_cases hl : addr ∈ heap <;> simp [guard, hl] at st
    subst b; exact ⟨_, by simp only [PointerMachine.step, Routine.machine, op, hp, guard, hl]; rfl, rfl⟩

private def GrowingReachable.seq {R F : ℕ} {P Q : Routine R F}
    (r : Fin R) (gP : GrowingReachable P) (gQ : GrowingReachable Q) :
    GrowingReachable (Routine.seq r P Q) := by
  refine ⟨Fin.addCases gP.S gQ.S, by simp [Routine.seq, gP.init], ?_, ?_⟩
  · intro pc hpc
    refine Fin.addCases (motive := fun x => Fin.addCases gP.S gQ.S x →
        RecordFields.Allowed true ((Routine.seq r P Q).code x))
      (fun i hi => ?_) (fun i hi => ?_) pc hpc
    · rw [Fin.addCases_left] at hi
      have h := gP.safe i hi
      simp only [Routine.seq, Fin.addCases_left]
      cases op : P.code i <;> simp_all [RecordFields.Allowed, FingerTree.Code.Link.rename]
    · rw [Fin.addCases_right] at hi
      have h := gQ.safe i hi
      simp only [Routine.seq, Fin.addCases_right]
      cases op : Q.code i <;> simp_all [RecordFields.Allowed, FingerTree.Code.Link.rename]
  · intro a b ha st
    rcases a with ⟨pc, reg, heap⟩
    dsimp only at ha
    refine Fin.addCases (motive := fun x => Fin.addCases gP.S gQ.S x →
        (Routine.seq r P Q).machine.step ⟨x, reg, heap⟩ = some b → Fin.addCases gP.S gQ.S b.pc)
      (fun i hi st' => ?_) (fun i hi st' => ?_) pc ha st
    · simp only [Fin.addCases_left] at hi
      cases op : P.code i with
      | halt =>
        have hcode : (Routine.seq r P Q).code (Fin.castAdd Q.labels i) =
            .equal r r (Fin.natAdd P.labels Q.first) (Fin.natAdd P.labels Q.first) := by
          simp [Routine.seq, op]
        simp [PointerMachine.step, Routine.machine, hcode] at st'
        subst b
        change Fin.addCases gP.S gQ.S (Fin.natAdd P.labels Q.first)
        rw [Fin.addCases_right]; exact gQ.init
      | _ =>
        have hcode : (Routine.seq r P Q).code (Fin.castAdd Q.labels i) =
            FingerTree.Code.Link.rename (Fin.castAdd Q.labels) (P.code i) := by
          simp [Routine.seq, op]
        obtain ⟨a', stP, hpc⟩ := step_rename (P := P) (Q := Routine.seq r P Q) (Fin.castAdd Q.labels) hcode st'
        rw [hpc]
        change Fin.addCases gP.S gQ.S (Fin.castAdd Q.labels a'.pc)
        rw [Fin.addCases_left]
        exact gP.closed hi stP
    · simp only [Fin.addCases_right] at hi
      have hcode : (Routine.seq r P Q).code (Fin.natAdd P.labels i) =
          FingerTree.Code.Link.rename (Fin.natAdd P.labels) (Q.code i) := by
        simp [Routine.seq]
      obtain ⟨a', stQ, hpc⟩ := step_rename (P := Q) (Q := Routine.seq r P Q) (Fin.natAdd P.labels) hcode st'
      rw [hpc]
      change Fin.addCases gP.S gQ.S (Fin.natAdd P.labels a'.pc)
      rw [Fin.addCases_right]
      exact gQ.closed hi stQ

private def GrowingReachable.bank {R F : ℕ} (K : ℕ) {P : Routine R F}
    (gP : GrowingReachable P) : GrowingReachable (P.bank K) := by
  refine ⟨gP.S, gP.init, fun pc hpc => ?_, fun {a b} ha st => ?_⟩
  · have h := gP.safe pc hpc
    change RecordFields.Allowed true ((P.code pc).registers (Fin.castAdd K))
    cases op : P.code pc <;> simp_all [Instruction.registers, RecordFields.Allowed]
  · rcases a with ⟨pc, reg, heap⟩
    let a0 : P.machine.State := ⟨pc, fun i => reg (Fin.castAdd K i), heap⟩
    have hstepP : ∃ a', P.machine.step a0 = some a' ∧ b.pc = a'.pc := by
      cases op : P.code pc with
      | halt => simp [PointerMachine.step, Routine.machine, Routine.bank, op, Instruction.registers] at st
      | clear _ next | constant _ _ next | copy _ _ next | alloc _ next =>
        simp [PointerMachine.step, Routine.machine, Routine.bank, op, Instruction.registers] at st
        cases Option.some.inj st
        exact ⟨_, by simp only [PointerMachine.step, Routine.machine, op, a0]; rfl, rfl⟩
      | equal x y yes no =>
        simp [PointerMachine.step, Routine.machine, Routine.bank, op, Instruction.registers] at st
        cases Option.some.inj st
        refine ⟨_, by simp only [PointerMachine.step, Routine.machine, op, a0]; rfl, ?_⟩
        split <;> rfl
      | arithmetic aop x y dst next =>
        cases hx : reg (Fin.castAdd K x) <;> cases hy : reg (Fin.castAdd K y) <;>
          simp [PointerMachine.step, Routine.machine, Routine.bank, op, Instruction.registers, hx, hy] at st
        cases Option.some.inj st
        exact ⟨_, by simp only [PointerMachine.step, Routine.machine, op, a0, hx, hy]; rfl, rfl⟩
      | less x y yes no =>
        cases hx : reg (Fin.castAdd K x) <;> cases hy : reg (Fin.castAdd K y) <;>
          simp [PointerMachine.step, Routine.machine, Routine.bank, op, Instruction.registers, hx, hy] at st
        cases Option.some.inj st
        refine ⟨_, by simp only [PointerMachine.step, Routine.machine, op, a0, hx, hy]; rfl, ?_⟩
        split <;> rfl
      | read p fld dst next | write p fld src next =>
        cases hp : reg (Fin.castAdd K p) <;>
          simp [PointerMachine.step, Routine.machine, Routine.bank, op, Instruction.registers, hp] at st
        rename_i addr
        cases rd : heap.lookup addr <;> simp [rd] at st
        cases Option.some.inj st
        exact ⟨_, by simp only [PointerMachine.step, Routine.machine, op, a0, hp, rd]; rfl, rfl⟩
      | release p next =>
        cases hp : reg (Fin.castAdd K p) <;>
          simp [PointerMachine.step, Routine.machine, Routine.bank, op, Instruction.registers, hp] at st
        rename_i addr
        by_cases hl : addr ∈ heap <;> simp [guard, hl] at st
        cases Option.some.inj st
        exact ⟨_, by simp only [PointerMachine.step, Routine.machine, op, a0, hp, guard, hl]; rfl, rfl⟩
    obtain ⟨a', stP, hpc⟩ := hstepP
    rw [hpc]
    exact gP.closed ha stP

private def NoReleaseSite {R F : ℕ} : Arena.Site R F → Prop
  | .inl _ => True
  | .inr ⟨_, .inl _⟩ => True
  | .inr ⟨_, .inr _⟩ => False

private theorem alloc_code_growing {R F : ℕ} (r : Fin R) :
    RecordFields.Growing (Arena.alloc (R := R) (F := F) r) := by
  have bp : RecordFields.Growing (Arena.blankPtr (R := R) (F := F) (Arena.port r)) := by
    intro i; fin_cases i <;> trivial
  exact bp.seq (RecordFields.script_effect true _ _) _

private def GrowingReachable.arena {R F : ℕ} (P : Routine R F)
    (growth : ∀ pc, AllocationPhase.allowed true (P.code pc)) :
    GrowingReachable (Arena.program P) := by
  let S : Fin (Arena.program P).labels → Prop :=
    fun pc => NoReleaseSite ((Fintype.equivFin (Arena.Pos P)).symm pc).2
  have hS_label (i : Fin P.labels) (site : Arena.Site R F) :
      S (Arena.label P i site) ↔ NoReleaseSite site := by
    simp [S, Arena.label]
  refine ⟨S, by change S (Arena.label P P.first (.inl ())); rw [hS_label]; trivial, ?_, ?_⟩
  · intro pc hpc
    have eqpc : pc = Arena.label P ((Fintype.equivFin (Arena.Pos P)).symm pc).1
        ((Fintype.equivFin (Arena.Pos P)).symm pc).2 :=
      ((Fintype.equivFin (Arena.Pos P)).apply_symm_apply pc).symm
    rw [eqpc, Arena.at_label]
    generalize hpos : (Fintype.equivFin (Arena.Pos P)).symm pc = pos at hpc ⊢
    rcases pos with ⟨i, site⟩
    cases site with
    | inl u =>
      simp only [Arena.body, Arena.dispatch]
      have gi := growth i
      cases op : P.code i <;> simp [AllocationPhase.allowed, op] at gi
      all_goals
        first
        | exact trivial
        | (simp [Arena.ordinary, Routine.bank, RecordFields.routine, op, RecordFields.fields,
            Instruction.registers, FingerTree.Code.Link.rename, RecordFields.Allowed])
    | inr p =>
      rcases p with ⟨r, l | l⟩
      · simp only [Arena.body]
        have ha := alloc_code_growing (F := F) r l
        cases op : (Arena.alloc (F := F) r).code l <;>
          simp only [op, RecordFields.Allowed, FingerTree.Code.Link.rename, Arena.jump] at ha ⊢
        exact ha
      · simp only [S, hpos, NoReleaseSite] at hpc
  · intro a b ha st
    have eqpc : a.pc = Arena.label P ((Fintype.equivFin (Arena.Pos P)).symm a.pc).1
        ((Fintype.equivFin (Arena.Pos P)).symm a.pc).2 :=
      ((Fintype.equivFin (Arena.Pos P)).apply_symm_apply a.pc).symm
    have hcode : (Arena.program P).code a.pc =
        Arena.body P ((Fintype.equivFin (Arena.Pos P)).symm a.pc).1
          ((Fintype.equivFin (Arena.Pos P)).symm a.pc).2 := by
      conv_lhs => rw [eqpc]
      exact Arena.at_label P _ _
    generalize hpos : (Fintype.equivFin (Arena.Pos P)).symm a.pc = pos at ha hcode
    rcases pos with ⟨i, site⟩
    cases site with
    | inl u =>
      simp only [Arena.body, Arena.dispatch] at hcode
      have gi := growth i
      cases op : P.code i with
      | release _ _ => simp [AllocationPhase.allowed, op] at gi
      | alloc r _ =>
        simp only [op] at hcode
        simp [PointerMachine.step, Routine.machine, hcode, Arena.jump] at st
        subst b
        exact (hS_label i (.inr ⟨r, .inl _⟩)).mpr trivial
      | halt =>
        simp only [op] at hcode
        simp [PointerMachine.step, Routine.machine, hcode, Arena.ordinary, Routine.bank,
          RecordFields.routine, RecordFields.fields, Instruction.registers,
          FingerTree.Code.Link.rename, op] at st
      | clear _ _ | constant _ _ _ | copy _ _ _ | arithmetic _ _ _ _ _ | equal _ _ _ _ | less _ _ _ _ | read _ _ _ _ | write _ _ _ _ =>
        simp only [op] at hcode
        have ⟨l, hl⟩ := nextPC_of_rename (f := Arena.entry P)
          (op := (Arena.ordinary P).code i) hcode st
        rw [hl]; exact (hS_label l (.inl ())).mpr trivial
    | inr p =>
      rcases p with ⟨r, l | l⟩
      · simp only [Arena.body] at hcode
        cases op : (Arena.alloc (F := F) r).code l with
        | halt =>
          simp only [op] at hcode
          simp [PointerMachine.step, Routine.machine, hcode, Arena.jump] at st
          subst b
          unfold Arena.continuation
          cases P.code i <;> exact (hS_label _ (.inl ())).mpr trivial
        | _ =>
          simp only [op] at hcode
          have ⟨l', hl'⟩ := nextPC_of_rename (f := Arena.allocPC P i r)
            (op := (Arena.alloc (F := F) r).code l) (by rw [op]; exact hcode) st
          rw [hl']; exact (hS_label i (.inr ⟨r, .inl l'⟩)).mpr trivial
      · simp only [S, hpos, NoReleaseSite] at ha

private def ticketTree_augment_growing :
    GrowingReachable Catalog.TicketTree.augment := by
  have hBegin : RecordFields.Growing Catalog.TicketTree.begin_ :=
    (RecordFields.script_effect true _ _).seq (RecordFields.script_effect true _ _) _
  have hStitch : RecordFields.Growing (Catalog.TicketTree.stitch.code 0) :=
    RecordFields.script_effect true _ _
  have hIssue : GrowingReachable Catalog.TicketTree.issue :=
    (GrowingReachable.of_growing hBegin).seq 0
      (GrowingReachable.arena Catalog.TicketTree.intern Catalog.TicketTree.grows)
  exact (hIssue.bank 1).seq 0 (GrowingReachable.of_growing hStitch)

private theorem stable_routine {R F K : ℕ} {P : Routine R F} (ok : RecordFields.Stable P) :
    RecordFields.Stable (RecordFields.routine P K) := by
  intro pc
  have h := ok pc
  cases op : P.code pc <;> simp_all [RecordFields.routine, RecordFields.fields, RecordFields.Allowed]

private theorem ticketTree_owner_stable : RecordFields.Stable Catalog.TicketTree.owner := by
  have hBegin : RecordFields.Stable Catalog.TicketTree.begin_ :=
    (RecordFields.script_stable _ _).seq (RecordFields.script_stable _ _) _
  have hSearch : RecordFields.Stable Catalog.TicketTree.search :=
    stable_routine (Catalog.TicketTree.stable_find.bank 7)
  have hRead : RecordFields.Stable (Atom.read 5 2 18 : Atom 23 6).code := by
    intro i; fin_cases i <;> trivial
  exact hBegin.seq (hSearch.seq hRead 0) 0

private theorem roster_push_growing : RecordFields.Growing Roster.push := by
  have bp : RecordFields.Growing (Arena.blankPtr (R := 4) (F := 4) 6) := by
    intro i; fin_cases i <;> trivial
  exact bp.seq (RecordFields.script_effect true _ _) _

private theorem roster_splice_stable : RecordFields.Stable (Roster.splice.code 7) :=
  RecordFields.script_stable _ _

private theorem arena_sweep0_stable : RecordFields.Stable (Arena.sweepFrom 0 4 5) := by
  intro i; fin_cases i <;> trivial

/-- Live-point list reading predicate at `F = 12` (fields `0, 1, 2` match `Roster.At`). -/
def Entries12 (h : Rows 12) : Word → List Point → Prop
  | w, [] => w = .nil
  | w, p :: ps => ∃ i row, w = .ptr i ∧ h.lookup i = some row ∧
      row 0 = .scalar p.1 ∧ row 1 = .scalar p.2 ∧ Entries12 h (row 2) ps

theorem Entries12.mono {h k : Rows 12} {w : Word} {ps : List Point}
    (e : Entries12 h w ps) (keep : ∀ i row, h.lookup i = some row → k.lookup i = some row) :
    Entries12 k w ps := by
  induction ps generalizing w with
  | nil => exact e
  | cons p ps ih =>
    obtain ⟨i, row, rfl, rd, hx, hy, rest⟩ := e
    exact ⟨i, row, rfl, keep i row rd, hx, hy, ih rest⟩

theorem Entries12.of_entries6 {h : Rows 12} {w : Word} {ps : List Point}
    (e : Growth.Entries (Barrier.projectN 6 h) w ps) : Entries12 h w ps := by
  induction ps generalizing w with
  | nil => exact e
  | cons p ps ih =>
    obtain ⟨i, row6, rfl, rd6, hx, hy, rest⟩ := e
    rw [Barrier.projectN_lookup] at rd6
    obtain ⟨row12, rd12, rfl⟩ := Option.map_eq_some_iff.mp rd6
    exact ⟨i, row12, rfl, rd12, hx, hy, ih rest⟩

/-- Abstract witness for the 12-field live-point registry (combining `TicketTree`
and `Roster` on one shared subheap `regOwn` with a unified field-5 release spine). -/
structure RegState where
  d : Catalog.TicketTree.Directory
  b : Catalog.TicketBook
  owners : Kinetic.LineMap.Table
  values : Roster.Value
  links : Extra 2
  live : List ℕ
  all_ : List ℕ

def regEmptyState : RegState :=
  ⟨Catalog.TicketTree.empty, Catalog.TicketBook.empty, ∅, fun _ => (0, 0), fun _ _ => .nil, [], []⟩

/-- Representation invariant for the 12-field live-point registry. -/
structure RegAt (regOwn : Rows 12) (B : Finset Point) (hist : ℕ)
    (ttRoot ttCount ttPow liveHead allHead : Word) (rs : RegState) : Prop where
  ttAt : Catalog.TicketTree.At (Arena.project (Barrier.projectN 6 regOwn)) rs.d rs.b
  ttRootEq : ttRoot = Columns.TreeMachine.root rs.d.tree
  ttNums : (rs.b.next = 0 ∧ ttCount = .nil ∧ ttPow = .nil) ∨
    (ttCount = .scalar rs.b.next ∧ ttPow = .scalar (Perturb.serialExponent 3 rs.b.next))
  ttUnique : Catalog.TicketTree.Unique rs.d rs.b
  ttMatches : Catalog.TicketTree.Matches rs.d rs.owners id
  histBound : rs.b.next ≤ hist
  roster : Roster.At (Barrier.projectN 6 regOwn) rs.values rs.links rs.live
  liveHeadEq : liveHead = Arena.front rs.live .nil
  liveNodup : (rs.live.map rs.values).Nodup
  livePts : (rs.live.map rs.values).toFinset = B
  liveOwned : ∀ i ∈ rs.live, rs.owners.find? (toLex (rs.values i)) = some i
  disjointArea : Disjoint rs.d.area rs.live.toFinset
  pool : Catalog.TicketTree.Pool (Barrier.projectN 6 regOwn) rs.all_ allHead none
  cardBound : regOwn.keys.card ≤ 3 * hist

theorem regAt_empty : RegAt ∅ ∅ 0 .nil .nil .nil .nil .nil regEmptyState := by
  have hp6 : Barrier.projectN (F := 6) 6 ∅ = ∅ := by
    apply Finmap.ext_lookup; intro i; simp
  have hp4 : Arena.project (F := 4) (Barrier.projectN (F := 6) 6 ∅) = ∅ := by
    rw [hp6]; apply Finmap.ext_lookup; intro i; simp
  refine ⟨hp4.symm ▸ Catalog.TicketTree.empty_at _, rfl, .inl ⟨rfl, rfl, rfl⟩,
    Catalog.TicketTree.Unique.empty, Catalog.TicketTree.matches_empty id, le_rfl,
    ⟨fun _ h => by simp [regEmptyState] at h, trivial, List.nodup_nil⟩,
    rfl, List.nodup_nil, by simp [regEmptyState], fun _ h => by simp [regEmptyState] at h,
    by simp [regEmptyState], ⟨trivial, List.nodup_nil, by simp [regEmptyState, hp6, Arena.covered], rfl⟩, by simp⟩

theorem RegAt.entries12 {regOwn : Rows 12} {B hist ttRoot ttCount ttPow liveHead allHead rs}
    (h : RegAt regOwn B hist ttRoot ttCount ttPow liveHead allHead rs) :
    ∃ ps : List Point, Entries12 regOwn liveHead ps ∧ ps.Nodup ∧ ps.toFinset = B := by
  refine ⟨rs.live.map rs.values, ?_, h.liveNodup, h.livePts⟩
  apply Entries12.of_entries6
  rw [h.liveHeadEq]
  exact h.roster.entries

/-! Registry 27-register routines at `F = 12`:
- `0`: `ttRoot`, `16`: `ttCount`, `17`: `ttPow`, `23`: `allHead`, `24`: `liveHead`,
  `25`: `p.1`, `26`: `p.2` -/

def regPushMap : Fin 8 ↪ Fin 27 where
  toFun := ![24, 25, 26, 19, 20, 21, 22, 1]
  inj' := by decide

def regSpliceMap : Fin 8 ↪ Fin 27 where
  toFun := ![24, 19, 20, 23, 21, 22, 18, 1]
  inj' := by decide

def regPrepAdd : Script 27 12 :=
  ops [.assignment (.clear 19), .assignment (.copy 25 6), .assignment (.copy 26 13)]

def regBindAdd : Script 27 12 :=
  ops [.write 18 2 22, .assignment (.copy 19 23)]

/-- Insert fresh point `p` (in regs `25, 26`) into the 12-field registry. -/
def regAdd : Routine 27 12 :=
  .seq 0 (regPrepAdd.code 0)
    (.seq 0 ((RecordFields.routine Catalog.TicketTree.augment 6).bank 3)
      (.seq 0 (RegisterMap.program (RecordFields.routine Roster.push 6) regPushMap)
        (regBindAdd.code 0)))

def regPrepRem : Script 27 12 :=
  ops [.assignment (.copy 25 6), .assignment (.copy 26 13)]

/-- Remove live point `p` (in regs `25, 26`) from the 12-field registry. -/
def regRemove : Routine 27 12 :=
  .seq 0 (regPrepRem.code 0)
    (.seq 0 ((RecordFields.routine Catalog.TicketTree.owner 6).bank 4)
      (RegisterMap.program (RecordFields.routine (Roster.splice.code 7) 6) regSpliceMap))

/-- Bulk-release every row owned by the 12-field registry along field 5. -/
def regSweep : Routine 4 12 :=
  RecordFields.routine (Arena.sweepFrom 0 4 5) 6

private theorem heap_union_extra {k6 f6 : Rows 6} (e : Extra 6) :
    RecordFields.heap e (k6 ∪ f6) = RecordFields.heap e k6 ∪ RecordFields.heap e f6 := by
  apply Finmap.ext_lookup
  intro i
  by_cases hi : i ∈ k6
  · have hi' : i ∈ RecordFields.heap e k6 := by
      rw [← Finmap.mem_keys, RecordFields.keys]; exact Finmap.mem_keys.mpr hi
    rw [RecordFields.lookup, Finmap.lookup_union_left hi, Finmap.lookup_union_left hi', RecordFields.lookup]
  · have hi' : i ∉ RecordFields.heap e k6 := by
      rw [← Finmap.mem_keys, RecordFields.keys]; exact fun m => hi (Finmap.mem_keys.mp m)
    rw [RecordFields.lookup, Finmap.lookup_union_right hi, Finmap.lookup_union_right hi', RecordFields.lookup]

private theorem heap_frame_eq {h regOwn frame : Rows 12} (hheap : h = regOwn ∪ frame)
    (dis : regOwn.Disjoint frame) :
    RecordFields.heap (Barrier.extraN 6 h) (Barrier.projectN 6 frame) = frame := by
  subst hheap
  apply Finmap.ext_lookup
  intro i
  rw [RecordFields.lookup, Barrier.projectN_lookup]
  cases rd : frame.lookup i with
  | none => rfl
  | some row =>
    have hiF : i ∈ frame := Finmap.mem_of_lookup_eq_some rd
    have hnotO : i ∉ regOwn := fun h => dis i h hiF
    have hU : (regOwn ∪ frame).lookup i = some row := by
      rw [Finmap.lookup_union_right hnotO, rd]
    simp only [Option.map_some, Barrier.extraN, hU, Barrier.extend_split]

private theorem heap_disjoint_extra {k6 f6 : Rows 6} (e : Extra 6) (dis : k6.Disjoint f6) :
    (RecordFields.heap e k6).Disjoint (RecordFields.heap e f6) := by
  intro i h1 h2
  have m1 : i ∈ k6 := Finmap.mem_keys.mp (by simpa [RecordFields.keys] using Finmap.mem_keys.mpr h1)
  have m2 : i ∈ f6 := Finmap.mem_keys.mp (by simpa [RecordFields.keys] using Finmap.mem_keys.mpr h2)
  exact dis i m1 m2

private theorem regAdd_cost_le {h d b hist} (rep : Catalog.TicketTree.At h d b) (hle : b.next ≤ hist) :
    85 + 18 * Catalog.TicketTree.cost d ≤ (18 * Catalog.TicketTree.factor + 85) * logBudget hist := by
  have hc := (Catalog.TicketTree.cost_le rep).trans (Nat.mul_le_mul_left Catalog.TicketTree.factor (Rebuild.logBudget_mono hle))
  have pos : 1 ≤ logBudget hist := Nat.le_add_right 1 _
  have h1 := Nat.mul_le_mul_left 18 hc
  have h2 := Nat.mul_le_mul_left 85 pos
  nlinarith only [h1, h2]

theorem regAdd_runs (s : Store 27 12) {regOwn frame : Rows 12} {B : Finset Point} {hist : ℕ}
    {rs : RegState} {p : Point}
    (hheap : s.heap = regOwn ∪ frame) (hdis : regOwn.Disjoint frame)
    (hReg : RegAt regOwn B hist (s.reg 0) (s.reg 16) (s.reg 17) (s.reg 24) (s.reg 23) rs)
    (hfresh : p ∉ B) (hx : s.reg 25 = .scalar p.1) (hy : s.reg 26 = .scalar p.2) :
    ∃ t regOwn' rs' work,
      regAdd.Runs s t work (s.size + 3) ∧
      t.heap = regOwn' ∪ frame ∧ regOwn'.Disjoint frame ∧
      RegAt regOwn' (Insert.insert p B) (hist + 1)
        (t.reg 0) (t.reg 16) (t.reg 17) (t.reg 24) (t.reg 23) rs' ∧
      work ≤ (18 * Catalog.TicketTree.factor + 85) * logBudget hist := by
  -- Step 1: regPrepAdd
  let s1 : Store 27 12 := ((s.put 19 .nil).put 6 (s.reg 25)).put 13 (s.reg 26)
  have ev1 : regPrepAdd.exec s = some s1 := by
    simp [regPrepAdd, ops, Script.exec, Atom.exec, Assignment.eval, s1, Store.put]
  have run1 := (regPrepAdd.sound 0 ev1).1
  -- Step 2: Catalog.TicketTree.augment lifted to F = 12
  let h6 := Barrier.projectN 6 regOwn
  let f6 := Barrier.projectN 6 frame
  have hdis6 : h6.Disjoint f6 := Barrier.projectN_disjoint 6 hdis
  let e1 := Barrier.extraN 6 s.heap
  let s1b : Catalog.TicketTree.Wide := ⟨(Store.base (R := 24) (K := 3) s1).reg, h6 ∪ f6⟩
  have hS1Heap : s1b.heap = h6 ∪ f6 := rfl
  have hLoc1 : Catalog.TicketTree.Local h6 (Catalog.TicketTree.core s1b) rs.d rs.b := by
    refine ⟨hReg.ttAt, ?_, ?_⟩
    · unfold Catalog.TicketTree.Numbers
      have h16 : (Catalog.TicketTree.core s1b).reg 16 = s.reg 16 := rfl
      have h17 : (Catalog.TicketTree.core s1b).reg 17 = s.reg 17 := rfl
      rw [h16, h17]; exact hReg.ttNums
    · exact hReg.ttRootEq
  have hStart19 : s1b.reg 19 = .nil := rfl
  have hPool1 : Catalog.TicketTree.Pool h6 rs.all_ (s1b.reg 23) none := hReg.pool
  have hX6 : s1b.reg 6 = .scalar p.1 := hx
  have hY13 : s1b.reg 13 = .scalar p.2 := hy
  obtain ⟨t2_6, k2_6, eDir, zs2, aug6, ht2Heap, hdis2_6, hExt2, hLoc2, hPool2, hUniq2, hMatch2,
      tid, htidIds, htidReg, htidCoord⟩ :=
    Catalog.TicketTree.augment_runs s1b hS1Heap hdis6 hLoc1 hStart19 hPool1 hX6 hY13 hReg.ttUnique hReg.ttMatches
  have hGrAug := ticketTree_augment_growing
  have supp1 : RecordFields.Supported e1 s1b.heap := by
    intro i hi
    apply Barrier.extraN_outside 6 s.heap
    intro hmem
    apply hi
    rw [hS1Heap, ← Barrier.projectN_union, ← hheap, Barrier.projectN_keys]
    exact hmem
  have aug12 := hGrAug.runs e1 supp1 aug6
  have augBank := (RecordFields.routine Catalog.TicketTree.augment 6).bank_runs (Store.extra (R := 24) (K := 3) s1) aug12
  have eqS1 : (RecordFields.store e1 s1b).extend (Store.extra (R := 24) (K := 3) s1) = s1 := by
    have h1 : RecordFields.store e1 s1b = Store.base (R := 24) (K := 3) s1 := by
      refine Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
      change RecordFields.heap e1 (h6 ∪ f6) = s.heap
      rw [← Barrier.projectN_union, ← hheap, Barrier.heap_projectN]
    rw [h1, Store.extend_base]
  rw [eqS1] at augBank
  let s2 : Store 27 12 := (RecordFields.store e1 t2_6).extend (Store.extra (R := 24) (K := 3) s1)
  let regOwn2 : Rows 12 := RecordFields.heap e1 k2_6
  have hS2Heap : s2.heap = regOwn2 ∪ frame := by
    change RecordFields.heap e1 t2_6.heap = regOwn2 ∪ frame
    rw [ht2Heap, heap_union_extra e1, heap_frame_eq hheap hdis]
  have hDis2 : regOwn2.Disjoint frame := by
    have h := heap_disjoint_extra e1 hdis2_6
    rwa [heap_frame_eq hheap hdis] at h
  have hProj2 : Barrier.projectN 6 regOwn2 = k2_6 := Barrier.projectN_heap e1 k2_6
  have hRoster2 : Roster.At k2_6 rs.values rs.links rs.live := by
    refine ⟨fun i hi => ?_, hReg.roster.chain, hReg.roster.nodup⟩
    obtain ⟨r, rd, x0, y1, n2, p3⟩ := hReg.roster.rows i hi
    have hiH6 : i ∈ h6.keys := Finmap.mem_of_lookup_eq_some rd
    have hiNotD : i ∉ rs.d.area := Finset.disjoint_right.mp hReg.disjointArea (List.mem_toFinset.mpr hi)
    exact ⟨r, (hExt2.kept i hiH6 hiNotD).1.trans rd, x0, y1, n2, p3⟩
  have hDisArea2 : Disjoint eDir.area rs.live.toFinset := by
    refine Finset.disjoint_right.mpr fun i hi => ?_
    have hiH6 : i ∈ h6.keys := Finmap.mem_keys.mpr (hReg.roster.rows.allocated (List.mem_toFinset.mp hi))
    have hiNotD : i ∉ rs.d.area := Finset.disjoint_right.mp hReg.disjointArea hi
    exact (hExt2.kept i hiH6 hiNotD).2
  -- Step 3: Roster.push lifted to F = 12 via regPushMap
  let s2Push12 : Store 8 12 := RegisterMap.gather regPushMap s2
  let e2 := Barrier.extraN 6 s2.heap
  let s2Push6 : Roster.Mem := ⟨s2Push12.reg, k2_6 ∪ f6⟩
  have hPushHeap6 : s2Push6.heap = k2_6 ∪ f6 := rfl
  have hS2Reg (i : Fin 24) : s2.reg (Fin.castAdd 3 i) = t2_6.reg i := by
    dsimp only [s2, Store.extend, RecordFields.store]; exact Fin.addCases_left ..
  have hS2Hi (i : Fin 3) : s2.reg (Fin.natAdd 24 i) = s1.reg (Fin.natAdd 24 i) := by
    dsimp only [s2, Store.extend, RecordFields.store]; exact Fin.addCases_right ..
  have hS2_24 : s2.reg 24 = s.reg 24 := hS2Hi 0
  have hS2_25 : s2.reg 25 = .scalar p.1 := (hS2Hi 1).trans hx
  have hS2_26 : s2.reg 26 = .scalar p.2 := (hS2Hi 2).trans hy
  have hS2_19 : s2.reg 19 = t2_6.reg 19 := hS2Reg 19
  have hS2_18 : s2.reg 18 = .ptr tid := (hS2Reg 18).trans htidReg
  have hPush0 : s2Push6.reg 0 = Arena.front rs.live .nil := hS2_24.trans hReg.liveHeadEq
  have hPush1 : s2Push6.reg 1 = .scalar p.1 := hS2_25
  have hPush2 : s2Push6.reg 2 = .scalar p.2 := hS2_26
  have hPush3 : s2Push6.reg 3 = Arena.front zs2 .nil := hS2_19.trans hPool2.head
  obtain ⟨t3_6, push6, ht3Heap, ht3_0, ht3_3, ht3_6, hcidNotK2, hcidNotF, hChg3, hRost3⟩ :=
    Roster.push_runs s2Push6 p hPushHeap6 hRoster2 hPush0 hPush1 hPush2
  let cid := Roster.address s2Push6
  let rowCid := Roster.row p (Arena.front rs.live .nil) (s2Push6.reg 4) (s2Push6.reg 3)
  let k3_6 := Roster.linked k2_6 cid rowCid rs.live
  have supp2 : RecordFields.Supported e2 s2Push6.heap := by
    intro i hi
    apply Barrier.extraN_outside 6 s2.heap
    intro hmem
    apply hi
    rw [hPushHeap6, ← hProj2, ← Barrier.projectN_union, ← hS2Heap, Barrier.projectN_keys]
    exact hmem
  have push12 := roster_push_growing.runs e2 supp2 push6
  have eqS2Push : RecordFields.store e2 s2Push6 = s2Push12 := by
    refine Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
    change RecordFields.heap e2 (k2_6 ∪ f6) = s2.heap
    rw [← hProj2, ← Barrier.projectN_union, ← hS2Heap, Barrier.heap_projectN]
  rw [eqS2Push] at push12
  have run3 := RegisterMap.runs (RecordFields.routine Roster.push 6) regPushMap s2.reg push12
  rw [RegisterMap.store_gather] at run3
  let s3 : Store 27 12 := RegisterMap.store regPushMap s2.reg (RecordFields.store e2 t3_6)
  have hDis3_6 : k3_6.Disjoint f6 := by
    refine hChg3.disjoint ?_
    intro i hi
    rcases Finmap.mem_insert.mp hi with rfl | hOld
    · exact hcidNotF
    · exact hdis2_6 i hOld
  let regOwn3 : Rows 12 := RecordFields.heap e2 k3_6
  have hFrameEq2 : RecordFields.heap e2 f6 = frame := heap_frame_eq hS2Heap hDis2
  have hS3Heap : s3.heap = regOwn3 ∪ frame := by
    change RecordFields.heap e2 t3_6.heap = regOwn3 ∪ frame
    rw [ht3Heap, heap_union_extra e2, hFrameEq2]
  have hDis3 : regOwn3.Disjoint frame := by
    have h := heap_disjoint_extra e2 hDis3_6
    rwa [hFrameEq2] at h
  have hcidNotLive : cid ∉ rs.live := fun hi => hcidNotK2 (hRoster2.rows.allocated hi)
  have hcidNotZs2 : cid ∉ zs2 := by
    intro hi
    have hmem : cid ∈ k2_6.keys := hPool2.keys ▸ (by simpa [Arena.covered] using List.mem_toFinset.mpr hi)
    exact hcidNotK2 (Finmap.mem_keys.mp hmem)
  have hPool3 : Catalog.TicketTree.Pool k3_6 (cid :: zs2) (.ptr cid) none := by
    have hOldSp : Arena.SpineAt (F := 4) 5 (k2_6.insert cid rowCid) zs2 := by
      have path := hPool2.chain
      generalize zs2 = ys at hcidNotZs2 path ⊢
      induction ys with
      | nil => trivial
      | cons b ys ih =>
        obtain ⟨⟨r, rd, lk⟩, tl⟩ := path
        obtain ⟨hne, hno⟩ := not_or.mp (mt List.mem_cons.mpr hcidNotZs2)
        exact ⟨⟨r, (Finmap.lookup_insert_of_ne _ (Ne.symm hne)).trans rd, lk⟩, ih hno tl⟩
    have hSp : Arena.SpineAt (F := 4) 5 (k2_6.insert cid rowCid) (cid :: zs2) :=
      ⟨⟨rowCid, Finmap.lookup_insert _, hPush3⟩, hOldSp⟩
    refine ⟨hChg3.spine hSp, List.nodup_cons.mpr ⟨hcidNotZs2, hPool2.nodup⟩, ?_, rfl⟩
    change (cid :: zs2).toFinset = k3_6.keys
    rw [hChg3.keys, List.toFinset_cons]
    have hpk : zs2.toFinset = k2_6.keys := by simpa [Arena.covered] using hPool2.keys
    rw [hpk]; ext i; simp [cid, Finmap.mem_keys]
  have hK3EqK2 : ∀ i ∈ eDir.area, k3_6.lookup i = k2_6.lookup i := by
    intro i hi
    have hiLive : i ∈ k2_6.keys := hLoc2.model.areaKeys hi
    have hne : i ≠ cid := fun eq => hcidNotK2 (Finmap.mem_keys.mp (by change cid ∈ k2_6.keys; rw [← eq]; exact hiLive))
    have hnotL : i ∉ cid :: rs.live := by
      rw [List.mem_cons, not_or]
      exact ⟨hne, fun h => Finset.disjoint_left.mp hDisArea2 hi (List.mem_toFinset.mpr h)⟩
    exact (hChg3.outside i hnotL).trans (Finmap.lookup_insert_of_ne _ hne)
  have hTTAt3 : Catalog.TicketTree.At (Arena.project k3_6) eDir (rs.b.intern p).ret := by
    have hSame4 : ∀ i ∈ eDir.area, (Arena.project k3_6).lookup i = (Arena.project k2_6).lookup i := fun i hi => by
      rw [Arena.project_lookup, Arena.project_lookup, hK3EqK2 i hi]
    have hRows : Catalog.TicketTree.Records (Arena.project k3_6) eDir := fun i hi =>
      (hSame4 i (Finset.mem_union_left _ hi)).trans (hLoc2.model.rows i hi)
    refine ⟨⟨hLoc2.model.index.stored.mono (fun i hi => hSame4 i (Finset.mem_union_right _ hi)),
      hLoc2.model.index.separate, Catalog.TicketTree.table_of_records hRows,
      hLoc2.model.index.references, hLoc2.model.index.disjoint⟩, hLoc2.model.model, hRows, hLoc2.model.count⟩
  have hS3_0 : s3.reg 0 = t2_6.reg 0 :=
    (RegisterMap.outside regPushMap s2.reg t3_6.reg (by intro j; fin_cases j <;> decide)).trans (hS2Reg 0)
  have hS3_16 : s3.reg 16 = t2_6.reg 16 :=
    (RegisterMap.outside regPushMap s2.reg t3_6.reg (by intro j; fin_cases j <;> decide)).trans (hS2Reg 16)
  have hS3_17 : s3.reg 17 = t2_6.reg 17 :=
    (RegisterMap.outside regPushMap s2.reg t3_6.reg (by intro j; fin_cases j <;> decide)).trans (hS2Reg 17)
  have hS3_24 : s3.reg 24 = .ptr cid := by
    have h := RegisterMap.inside regPushMap s2.reg t3_6.reg 0
    exact h.trans ht3_0
  have hS3_19 : s3.reg 19 = .ptr cid := by
    have h := RegisterMap.inside regPushMap s2.reg t3_6.reg 3
    exact h.trans ht3_3
  have hS3_22 : s3.reg 22 = .ptr cid := by
    have h := RegisterMap.inside regPushMap s2.reg t3_6.reg 6
    exact h.trans ht3_6
  have hS3_18 : s3.reg 18 = .ptr tid :=
    (RegisterMap.outside regPushMap s2.reg t3_6.reg (by intro j; fin_cases j <;> decide)).trans hS2_18
  -- Step 4: regBindAdd (.write 18 2 22 ; .copy 19 23)
  have htidLiveK3 : tid ∈ k3_6.keys := hTTAt3.areaKeys (Finset.mem_union_left _ htidIds)
  obtain ⟨rowTid6, rdTid6⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp htidLiveK3)
  have hProj3 : Barrier.projectN 6 regOwn3 = k3_6 := Barrier.projectN_heap e2 k3_6
  have rdTid12 : regOwn3.lookup tid = some (RecordFields.extend rowTid6 (e2 tid)) := by
    change (RecordFields.heap e2 k3_6).lookup tid = _
    rw [RecordFields.lookup, rdTid6, Option.map_some]
  have rdTidU : (regOwn3 ∪ frame).lookup tid = some (RecordFields.extend rowTid6 (e2 tid)) := by
    rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rdTid12), rdTid12]
  let regOwn4 : Rows 12 := regOwn3.insert tid (Function.update (RecordFields.extend rowTid6 (e2 tid)) 2 (.ptr cid))
  let s4 : Store 27 12 := ⟨Function.update s3.reg 23 (s3.reg 19), regOwn4 ∪ frame⟩
  have ev4 : regBindAdd.exec s3 = some s4 := by
    simp [regBindAdd, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hS3_18, hS3_22, hS3Heap, rdTidU, Finmap.insert_union, regOwn4, s4]
  have run4 := (regBindAdd.sound 0 ev4).1
  have hRegOwn4Keys : regOwn4.keys = regOwn3.keys := by
    ext i; simp only [regOwn4, Finmap.mem_keys, Finmap.mem_insert]
    exact ⟨fun h => h.elim (fun eq => eq ▸ Finmap.mem_of_lookup_eq_some rdTid12) id, Or.inr⟩
  have hDis4 : regOwn4.Disjoint frame := by
    intro i hi; exact hDis3 i (Finmap.mem_keys.mp (hRegOwn4Keys ▸ Finmap.mem_keys.mpr hi))
  have hProj4 : Barrier.projectN 6 regOwn4 = Catalog.TicketTree.patch k3_6 tid rowTid6 (.ptr cid) := by
    apply Finmap.ext_lookup
    intro i
    rw [Barrier.projectN_lookup]
    by_cases eq : i = tid
    · subst i
      simp only [regOwn4, Catalog.TicketTree.patch, Finmap.lookup_insert, Option.map_some]
      congr 1; funext j
      change Function.update (RecordFields.extend rowTid6 (e2 tid)) 2 (.ptr cid) (Fin.castAdd 6 j) =
        Function.update rowTid6 2 (.ptr cid) j
      by_cases hj : j = 2
      · subst hj; simp
      · have hj' : Fin.castAdd 6 j ≠ (2 : Fin 12) := fun eq =>
          hj (Fin.ext (by have := congrArg Fin.val eq; simpa using this))
        rw [Function.update_of_ne hj', Function.update_of_ne hj, RecordFields.first]
    · simp only [regOwn4, Catalog.TicketTree.patch, Finmap.lookup_insert_of_ne _ eq]
      rw [← Barrier.projectN_lookup, hProj3]
  have hTTAt4 : Catalog.TicketTree.At (Arena.project (Barrier.projectN 6 regOwn4))
      (eDir.bind tid (.ptr cid)) (rs.b.intern p).ret := by
    rw [hProj4]; exact hTTAt3.bound htidIds rdTid6 (.ptr cid)
  have hDisArea4 : Disjoint (eDir.bind tid (.ptr cid)).area (cid :: rs.live).toFinset := by
    unfold Catalog.TicketTree.Directory.area Catalog.TicketTree.Directory.bind
    simp only [List.toFinset_cons, Finset.disjoint_insert_right]
    exact ⟨fun hi => hcidNotK2 (Finmap.mem_keys.mp (hLoc2.model.areaKeys hi)), hDisArea2⟩
  have htidNotLive4 : tid ∉ cid :: rs.live := fun h =>
    Finset.disjoint_left.mp hDisArea4 (Finset.mem_union_left _ htidIds) (List.mem_toFinset.mpr h)
  have hRost4 : Roster.At (Barrier.projectN 6 regOwn4)
      (Function.update rs.values cid p) (Arena.inserted rs.links rs.live cid) (cid :: rs.live) := by
    rw [hProj4]
    refine ⟨fun i hi => ?_, hRost3.chain, hRost3.nodup⟩
    have hne : i ≠ tid := fun eq => htidNotLive4 (eq ▸ hi)
    obtain ⟨r, rd, h0, h1, h2, h3⟩ := hRost3.rows i hi
    exact ⟨r, (Finmap.lookup_insert_of_ne _ hne).trans rd, h0, h1, h2, h3⟩
  have hPool4 : Catalog.TicketTree.Pool (Barrier.projectN 6 regOwn4) (cid :: zs2) (.ptr cid) none := by
    rw [hProj4]
    have hSp : Arena.SpineAt (F := 4) 5 (Catalog.TicketTree.patch k3_6 tid rowTid6 (.ptr cid)) (cid :: zs2) := by
      have path := hPool3.chain
      generalize (cid :: zs2) = ys at path ⊢
      induction ys with
      | nil => trivial
      | cons a ys ih =>
        obtain ⟨⟨r, rd, lk⟩, tl⟩ := path
        by_cases eq : a = tid
        · subst eq
          cases Option.some.inj (rd.symm.trans rdTid6)
          refine ⟨⟨Function.update rowTid6 2 (.ptr cid), Finmap.lookup_insert _, ?_⟩, ih tl⟩
          exact (Function.update_of_ne (by decide : (5 : Fin 6) ≠ 2) ..).trans lk
        · exact ⟨⟨r, (Finmap.lookup_insert_of_ne _ eq).trans rd, lk⟩, ih tl⟩
    refine ⟨hSp, hPool3.nodup, ?_, hPool3.head⟩
    rw [Catalog.TicketTree.patch_keys rdTid6 (.ptr cid)]
    exact hPool3.keys
  have hUniq4 : Catalog.TicketTree.Unique (eDir.bind tid (.ptr cid)) (rs.b.intern p).ret :=
    ⟨hUniq2.named, hUniq2.unique⟩
  have hMatch4 : Catalog.TicketTree.Matches (eDir.bind tid (.ptr cid))
      (Kinetic.LineMap.write rs.owners p cid).ret id :=
    hMatch2.publish htidCoord htidIds cid id (fun _ _ _ _ => rfl)
  have hNextLe : (rs.b.intern p).ret.next ≤ hist + 1 :=
    (rs.b.intern_ok p).2.2.1.trans (Nat.succ_le_succ hReg.histBound)
  have hValuesMap : (cid :: rs.live).map (Function.update rs.values cid p) = p :: rs.live.map rs.values := by
    rw [List.map_cons, Function.update_self]
    congr 1
    exact List.map_congr_left fun i hi => Function.update_of_ne (fun eq : i = cid => hcidNotLive (eq ▸ hi)) ..
  have hNodup4 : ((cid :: rs.live).map (Function.update rs.values cid p)).Nodup := by
    rw [hValuesMap, List.nodup_cons]
    exact ⟨fun hm => hfresh (hReg.livePts ▸ List.mem_toFinset.mpr hm), hReg.liveNodup⟩
  have hPts4 : ((cid :: rs.live).map (Function.update rs.values cid p)).toFinset = Insert.insert p B := by
    rw [hValuesMap, List.toFinset_cons, hReg.livePts]
  have hOwned4 : ∀ i ∈ cid :: rs.live,
      (Kinetic.LineMap.write rs.owners p cid).ret.find?
        (toLex (Function.update rs.values cid p i)) = some i := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hrest
    · rw [Function.update_self, Kinetic.LineMap.read_write]; simp
    · have hne : i ≠ cid := fun eq => hcidNotLive (eq ▸ hrest)
      rw [Function.update_of_ne hne, Kinetic.LineMap.read_write]
      have hnep : rs.values i ≠ p := fun eq => hfresh (hReg.livePts ▸ List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨i, hrest, eq⟩))
      rw [ite_eq_right hnep]
      exact hReg.liveOwned i hrest
  have hCard4 : regOwn4.keys.card ≤ 3 * (hist + 1) := by
    rw [hRegOwn4Keys]
    have hc3 : regOwn3.keys.card = k3_6.keys.card := congrArg Finset.card (RecordFields.keys ..)
    have hc2 : k2_6.keys.card ≤ h6.keys.card + 2 := hExt2.bound
    have hc3' : k3_6.keys.card = k2_6.keys.card + 1 := by
      rw [hChg3.keys]
      have hki : (k2_6.insert cid rowCid).keys = insert cid k2_6.keys := by
        ext j; simp [Finmap.mem_keys]
      rw [hki, Finset.card_insert_of_notMem (by simpa [Finmap.mem_keys] using hcidNotK2)]
    have hc1 : h6.keys.card = regOwn.keys.card := congrArg Finset.card (Barrier.projectN_keys 6 regOwn)
    have := hReg.cardBound
    omega
  -- Combine all 4 steps
  have whole := Routine.seq_runs 0 run1 (Routine.seq_runs 0 augBank (Routine.seq_runs 0 run3 run4))
  have hS1Size : s1.size = s.size := rfl
  have hS1bSize : s1b.size = s.size := by
    change (h6 ∪ f6).keys.card = s.heap.keys.card
    rw [← Barrier.projectN_union, ← hheap, Barrier.projectN_keys]
  have hS2Size : s2.size ≤ s.size + 2 := by
    have : s2.size ≤ s1b.size + 2 := augBank.output_size; omega
  have hPushSize : s2Push6.size = s2.size := by
    change (k2_6 ∪ f6).keys.card = s2.heap.keys.card
    rw [← hProj2, ← Barrier.projectN_union, ← hS2Heap, Barrier.projectN_keys]
  have hS3Size : s3.size ≤ s.size + 3 := by
    have : s3.size ≤ s2Push6.size + 1 := run3.output_size; omega
  have hCost := regAdd_cost_le hReg.ttAt hReg.histBound
  have hS4_0 : s4.reg 0 = Columns.TreeMachine.root eDir.tree := by
    change Function.update s3.reg 23 (s3.reg 19) 0 = _
    rw [Function.update_of_ne (by decide : (0 : Fin 27) ≠ 23), hS3_0]; exact hLoc2.root_
  have hS4_16 : s4.reg 16 = t2_6.reg 16 := by
    change Function.update s3.reg 23 (s3.reg 19) 16 = _
    rw [Function.update_of_ne (by decide : (16 : Fin 27) ≠ 23), hS3_16]
  have hS4_17 : s4.reg 17 = t2_6.reg 17 := by
    change Function.update s3.reg 23 (s3.reg 19) 17 = _
    rw [Function.update_of_ne (by decide : (17 : Fin 27) ≠ 23), hS3_17]
  have hS4_24 : s4.reg 24 = .ptr cid := by
    change Function.update s3.reg 23 (s3.reg 19) 24 = _
    rw [Function.update_of_ne (by decide : (24 : Fin 27) ≠ 23), hS3_24]
  have hS4_23 : s4.reg 23 = .ptr cid := by
    change Function.update s3.reg 23 (s3.reg 19) 23 = _
    rw [Function.update_self, hS3_19]
  have hNums4 : ((rs.b.intern p).ret.next = 0 ∧ s4.reg 16 = .nil ∧ s4.reg 17 = .nil) ∨
      (s4.reg 16 = .scalar (rs.b.intern p).ret.next ∧
       s4.reg 17 = .scalar (Perturb.serialExponent 3 (rs.b.intern p).ret.next)) := by
    rw [hS4_16, hS4_17]; exact hLoc2.count
  let rs' : RegState := ⟨eDir.bind tid (.ptr cid), (rs.b.intern p).ret,
    (Kinetic.LineMap.write rs.owners p cid).ret, Function.update rs.values cid p,
    Arena.inserted rs.links rs.live cid, cid :: rs.live, cid :: zs2⟩
  refine ⟨s4, regOwn4, rs', _, whole.mono le_rfl ?_, rfl, hDis4,
    ⟨hTTAt4, hS4_0, hNums4, hUniq4, hMatch4, hNextLe, hRost4, hS4_24,
     hNodup4, hPts4, hOwned4, hDisArea4, hS4_23.symm ▸ hPool4, hCard4⟩, ?_⟩
  · omega
  · have hc1 : regPrepAdd.cost = 6 := by decide
    have hc2 : regBindAdd.cost = 4 := by decide
    omega

theorem regRemove_runs (s : Store 27 12) {regOwn frame : Rows 12} {B : Finset Point} {hist : ℕ}
    {rs : RegState} {p : Point}
    (hheap : s.heap = regOwn ∪ frame) (hdis : regOwn.Disjoint frame)
    (hReg : RegAt regOwn B hist (s.reg 0) (s.reg 16) (s.reg 17) (s.reg 24) (s.reg 23) rs)
    (hmem : p ∈ B) (hx : s.reg 25 = .scalar p.1) (hy : s.reg 26 = .scalar p.2) :
    ∃ t regOwn' rs' work,
      regRemove.Runs s t work s.size ∧
      t.heap = regOwn' ∪ frame ∧ regOwn'.Disjoint frame ∧
      RegAt regOwn' (B.erase p) hist
        (t.reg 0) (t.reg 16) (t.reg 17) (t.reg 24) (t.reg 23) rs' ∧
      work ≤ (Catalog.TicketTree.factor + 80) * logBudget hist := by
  -- Find the live cell `cid` for `p`
  have hpList : p ∈ rs.live.map rs.values := List.mem_toFinset.mp (hReg.livePts.symm ▸ hmem)
  obtain ⟨cid, hcidMem, hcidVal⟩ := List.mem_map.mp hpList
  have hcidOwn : rs.owners.find? (toLex p) = some cid := hcidVal ▸ hReg.liveOwned cid hcidMem
  -- Step 1: regPrepRem
  let s1 : Store 27 12 := (s.put 6 (s.reg 25)).put 13 (s.reg 26)
  have ev1 : regPrepRem.exec s = some s1 := by
    simp [regPrepRem, ops, Script.exec, Atom.exec, Assignment.eval, s1, Store.put]
  have run1 := (regPrepRem.sound 0 ev1).1
  -- Step 2: Catalog.TicketTree.owner lifted to F = 12 (Stable!)
  let h6 := Barrier.projectN 6 regOwn
  let f6 := Barrier.projectN 6 frame
  have hdis6 : h6.Disjoint f6 := Barrier.projectN_disjoint 6 hdis
  let e1 := Barrier.extraN 6 s.heap
  let s1b : Catalog.TicketTree.Full := ⟨(Store.base (R := 23) (K := 4) s1).reg, h6 ∪ f6⟩
  have hLoc1 : Catalog.TicketTree.Local h6 s1b rs.d rs.b := by
    refine ⟨hReg.ttAt, ?_, hReg.ttRootEq⟩
    unfold Catalog.TicketTree.Numbers; exact hReg.ttNums
  obtain ⟨t2_6, own6, ht2Heap, hLoc2, ht2_18, _, _, _, _⟩ :=
    Catalog.TicketTree.owner_runs s1b rfl hdis6 hLoc1 hx hy hReg.ttUnique hReg.ttMatches hcidOwn
  have own12 := ticketTree_owner_stable.runs e1 own6
  have ownBank := (RecordFields.routine Catalog.TicketTree.owner 6).bank_runs (Store.extra (R := 23) (K := 4) s1) own12
  have eqS1 : (RecordFields.store e1 s1b).extend (Store.extra (R := 23) (K := 4) s1) = s1 := by
    have h1 : RecordFields.store e1 s1b = Store.base (R := 23) (K := 4) s1 := by
      refine Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
      change RecordFields.heap e1 (h6 ∪ f6) = s.heap
      rw [← Barrier.projectN_union, ← hheap, Barrier.heap_projectN]
    rw [h1, Store.extend_base]
  rw [eqS1] at ownBank
  let s2 : Store 27 12 := (RecordFields.store e1 t2_6).extend (Store.extra (R := 23) (K := 4) s1)
  have hS2Heap : s2.heap = regOwn ∪ frame := by
    change RecordFields.heap e1 t2_6.heap = regOwn ∪ frame
    rw [ht2Heap, show s1b.heap = h6 ∪ f6 from rfl, ← Barrier.projectN_union, ← hheap, Barrier.heap_projectN, hheap]
  have hS2Reg (i : Fin 23) : s2.reg (Fin.castAdd 4 i) = t2_6.reg i := by
    dsimp only [s2, Store.extend, RecordFields.store]; exact Fin.addCases_left ..
  have hS2Hi (i : Fin 4) : s2.reg (Fin.natAdd 23 i) = s1.reg (Fin.natAdd 23 i) := by
    dsimp only [s2, Store.extend, RecordFields.store]; exact Fin.addCases_right ..
  have hS2_23 : s2.reg 23 = s.reg 23 := hS2Hi 0
  have hS2_24 : s2.reg 24 = s.reg 24 := hS2Hi 1
  have hS2_18 : s2.reg 18 = .ptr cid := (hS2Reg 18).trans ht2_18
  -- Step 3: Roster.splice lifted to F = 12 via regSpliceMap (Stable!)
  obtain ⟨pre, post, hLiveEq⟩ := List.append_of_mem hcidMem
  let s2Spl12 : Store 8 12 := RegisterMap.gather regSpliceMap s2
  let s2Spl6 : Roster.Mem := ⟨s2Spl12.reg, h6 ∪ f6⟩
  have hRostSplit : Roster.At h6 rs.values rs.links (pre ++ cid :: post) := hLiveEq ▸ hReg.roster
  have hSpl0 : s2Spl6.reg 0 = Arena.front (pre ++ cid :: post) .nil :=
    hS2_24.trans (hLiveEq ▸ hReg.liveHeadEq)
  have hSpl6 : s2Spl6.reg 6 = .ptr cid := hS2_18
  obtain ⟨t3_6, spl6, ht3Heap, ht3_0, ht3_3, hChg3, hRost3⟩ :=
    Roster.splice_runs s2Spl6 rfl hRostSplit hSpl0 hSpl6
  have spl12 := roster_splice_stable.runs e1 spl6
  have eqS2Spl : RecordFields.store e1 s2Spl6 = s2Spl12 := by
    refine Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
    change RecordFields.heap e1 (h6 ∪ f6) = s2.heap
    rw [hS2Heap, ← Barrier.projectN_union, ← hheap, Barrier.heap_projectN, hheap]
  rw [eqS2Spl] at spl12
  have run3 := RegisterMap.runs (RecordFields.routine (Roster.splice.code 7) 6) regSpliceMap s2.reg spl12
  rw [RegisterMap.store_gather] at run3
  let s3 : Store 27 12 := RegisterMap.store regSpliceMap s2.reg (RecordFields.store e1 t3_6)
  let k3_6 := Roster.excise h6 pre post
  have hDis3_6 : k3_6.Disjoint f6 := hChg3.disjoint hdis6
  let regOwn3 : Rows 12 := RecordFields.heap e1 k3_6
  have hS3Heap : s3.heap = regOwn3 ∪ frame := by
    change RecordFields.heap e1 t3_6.heap = regOwn3 ∪ frame
    rw [ht3Heap, heap_union_extra e1, heap_frame_eq hheap hdis]
  have hDis3 : regOwn3.Disjoint frame := by
    have h := heap_disjoint_extra e1 hDis3_6
    rwa [heap_frame_eq hheap hdis] at h
  have hProj3 : Barrier.projectN 6 regOwn3 = k3_6 := Barrier.projectN_heap e1 k3_6
  -- Verify RegAt invariants on regOwn3
  have hK3EqH6 : ∀ i ∈ rs.d.area, k3_6.lookup i = h6.lookup i := by
    intro i hi
    have hnotL : i ∉ pre ++ cid :: post := fun h =>
      Finset.disjoint_left.mp hReg.disjointArea hi (List.mem_toFinset.mpr (hLiveEq ▸ h))
    exact hChg3.outside i hnotL
  have hTTAt3 : Catalog.TicketTree.At (Arena.project (Barrier.projectN 6 regOwn3)) rs.d rs.b := by
    rw [hProj3]
    have hSame4 : ∀ i ∈ rs.d.area, (Arena.project k3_6).lookup i = (Arena.project h6).lookup i := fun i hi => by
      rw [Arena.project_lookup, Arena.project_lookup, hK3EqH6 i hi]
    have hRows : Catalog.TicketTree.Records (Arena.project k3_6) rs.d := fun i hi =>
      (hSame4 i (Finset.mem_union_left _ hi)).trans (hReg.ttAt.rows i hi)
    refine ⟨⟨hReg.ttAt.index.stored.mono (fun i hi => hSame4 i (Finset.mem_union_right _ hi)),
      hReg.ttAt.index.separate, Catalog.TicketTree.table_of_records hRows,
      hReg.ttAt.index.references, hReg.ttAt.index.disjoint⟩, hReg.ttAt.model, hRows, hReg.ttAt.count⟩
  have hS3_0 : s3.reg 0 = Columns.TreeMachine.root rs.d.tree :=
    (RegisterMap.outside regSpliceMap s2.reg t3_6.reg (by intro j; fin_cases j <;> decide)).trans
      ((hS2Reg 0).trans hLoc2.root_)
  have hS3_16 : s3.reg 16 = t2_6.reg 16 :=
    (RegisterMap.outside regSpliceMap s2.reg t3_6.reg (by intro j; fin_cases j <;> decide)).trans (hS2Reg 16)
  have hS3_17 : s3.reg 17 = t2_6.reg 17 :=
    (RegisterMap.outside regSpliceMap s2.reg t3_6.reg (by intro j; fin_cases j <;> decide)).trans (hS2Reg 17)
  have hS3_24 : s3.reg 24 = Arena.front (pre ++ post) .nil :=
    (RegisterMap.inside regSpliceMap s2.reg t3_6.reg 0).trans ht3_0
  have hS3_23 : s3.reg 23 = s.reg 23 :=
    (RegisterMap.inside regSpliceMap s2.reg t3_6.reg 3).trans (ht3_3.trans hS2_23)
  have hNums3 : (rs.b.next = 0 ∧ s3.reg 16 = .nil ∧ s3.reg 17 = .nil) ∨
      (s3.reg 16 = .scalar rs.b.next ∧
       s3.reg 17 = .scalar (Perturb.serialExponent 3 rs.b.next)) := by
    rw [hS3_16, hS3_17]; exact hLoc2.count
  have hSubLive : ∀ i ∈ pre ++ post, i ∈ rs.live := by
    intro i hi
    rw [hLiveEq]
    rcases List.mem_append.mp hi with hl | hr
    · exact List.mem_append_left _ hl
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hr)
  have hNodup3 : ((pre ++ post).map rs.values).Nodup := by
    have hnd := hReg.liveNodup
    rw [hLiveEq, List.map_append, List.map_cons] at hnd
    rw [List.map_append]
    exact hnd.sublist ((List.Sublist.cons _ (List.Sublist.refl _)).append_left _)
  have hPts3 : ((pre ++ post).map rs.values).toFinset = B.erase p := by
    have hnd := hReg.liveNodup
    rw [hLiveEq, List.map_append, List.map_cons, hcidVal] at hnd
    have hNotIn : p ∉ (pre ++ post).map rs.values := by
      rw [List.map_append, List.mem_append, not_or]
      have ha := List.nodup_append.mp hnd
      exact ⟨fun h => ha.2.2 p h p List.mem_cons_self rfl, (List.nodup_cons.mp ha.2.1).1⟩
    rw [← hReg.livePts, hLiveEq]
    ext q
    simp only [Finset.mem_erase, List.mem_toFinset, List.map_append, List.map_cons, hcidVal,
      List.mem_append, List.mem_cons]
    constructor
    · intro hq
      refine ⟨fun eq => hNotIn (by rw [List.map_append, List.mem_append]; exact eq ▸ hq), ?_⟩
      exact hq.imp_right Or.inr
    · rintro ⟨hne, hl | (rfl | hr)⟩
      · exact .inl hl
      · exact (hne rfl).elim
      · exact .inr hr
  have hPool3 : Catalog.TicketTree.Pool (Barrier.projectN 6 regOwn3) rs.all_ (s3.reg 23) none := by
    rw [hProj3, hS3_23]
    exact ⟨hChg3.spine hReg.pool.chain, hReg.pool.nodup, hReg.pool.keys.trans hChg3.keys.symm, hReg.pool.head⟩
  have hCard3 : regOwn3.keys.card ≤ 3 * hist := by
    have h1 : regOwn3.keys.card = k3_6.keys.card := congrArg Finset.card (RecordFields.keys ..)
    have h2 : k3_6.keys.card = h6.keys.card := congrArg Finset.card hChg3.keys
    have h3 : h6.keys.card = regOwn.keys.card := congrArg Finset.card (Barrier.projectN_keys 6 regOwn)
    have := hReg.cardBound
    omega
  have whole := Routine.seq_runs 0 run1 (Routine.seq_runs 0 ownBank run3)
  have hS1bSize : s1b.size = s.size := by
    change (h6 ∪ f6).keys.card = s.heap.keys.card
    rw [← Barrier.projectN_union, ← hheap, Barrier.projectN_keys]
  have hSplSize : s2Spl6.size = s.size := hS1bSize
  have hFee : Catalog.TicketTree.fee rs.d.tree.depth ≤ Catalog.TicketTree.factor * logBudget hist := by
    have h1 : Catalog.TicketTree.fee rs.d.tree.depth ≤ Catalog.TicketTree.cost rs.d := by
      unfold Catalog.TicketTree.cost; omega
    exact h1.trans ((Catalog.TicketTree.cost_le hReg.ttAt).trans
      (Nat.mul_le_mul_left Catalog.TicketTree.factor (Rebuild.logBudget_mono hReg.histBound)))
  have hPos : 1 ≤ logBudget hist := Nat.le_add_right 1 _
  let rs' : RegState := ⟨rs.d, rs.b, rs.owners, rs.values,
    Arena.unlinked rs.links pre post, pre ++ post, rs.all_⟩
  refine ⟨s3, regOwn3, rs', _, whole.mono le_rfl ?_, hS3Heap, hDis3,
    ⟨hTTAt3, hS3_0, hNums3, hReg.ttUnique, hReg.ttMatches, hReg.histBound,
     hProj3.symm ▸ hRost3, hS3_24, hNodup3, hPts3, fun i hi => hReg.liveOwned i (hSubLive i hi),
     Finset.disjoint_right.mpr (fun i hi => Finset.disjoint_right.mp hReg.disjointArea
       (List.mem_toFinset.mpr (hSubLive i (List.mem_toFinset.mp hi)))),
     hPool3, hCard3⟩, ?_⟩
  · omega
  · have hc : regPrepRem.cost = 4 := by decide
    have h80 := Nat.mul_le_mul_left 80 hPos
    nlinarith only [hFee, h80, hc]

private theorem clearedRows_union_disjoint {F : ℕ} {h frame : Rows F} {xs : List ℕ}
    (dis : h.Disjoint frame) (hxs : xs.toFinset = h.keys) :
    Arena.clearedRows (h ∪ frame) xs = frame := by
  have aux : ∀ (ys : List ℕ) (k : Rows F) (i : ℕ),
      (Arena.clearedRows k ys).lookup i = if i ∈ ys then none else k.lookup i := by
    intro ys
    induction ys with
    | nil => intro k i; simp [Arena.clearedRows]
    | cons a ys ih =>
      intro k i
      change (Arena.clearedRows (k.erase a) ys).lookup i = _
      rw [ih (k.erase a) i]
      by_cases hy : i ∈ ys
      · simp [hy]
      · by_cases eq : i = a
        · subst eq; simp [hy]
        · simp [hy, eq, Finmap.lookup_erase_ne eq]
  apply Finmap.ext_lookup
  intro i
  rw [aux]
  by_cases hi : i ∈ xs
  · rw [ite_eq_left hi]
    have hInH : i ∈ h := Finmap.mem_keys.mp (hxs ▸ List.mem_toFinset.mpr hi)
    exact (Finmap.lookup_eq_none.mpr (fun hF => dis i hInH hF)).symm
  · rw [ite_eq_right hi]
    have hNotH : i ∉ h := fun hm => hi (List.mem_toFinset.mp (hxs.symm ▸ Finmap.mem_keys.mpr hm))
    exact Finmap.lookup_union_right hNotH

theorem regSweep_runs (s : Store 4 12) {regOwn frame : Rows 12} {all_ : List ℕ}
    (hheap : s.heap = regOwn ∪ frame) (hdis : regOwn.Disjoint frame)
    (hPool : Catalog.TicketTree.Pool (Barrier.projectN 6 regOwn) all_ (s.reg 0) none)
    (hNil : s.reg 3 = .nil) :
    ∃ t, regSweep.Runs s t (4 * regOwn.keys.card + 1) s.size ∧ t.heap = frame := by
  let h6 := Barrier.projectN 6 regOwn
  let f6 := Barrier.projectN 6 frame
  have hdis6 : h6.Disjoint f6 := Barrier.projectN_disjoint 6 hdis
  let e := Barrier.extraN 6 s.heap
  let s6 : Arena.Mem 0 4 := ⟨s.reg, h6 ∪ f6⟩
  have hSp : Arena.SpineAt (F := 4) 5 s6.heap all_ := by
    have path := hPool.chain
    have hsub : ∀ i ∈ all_, i ∈ h6 := fun i hi =>
      Finmap.mem_keys.mp (hPool.keys ▸ (by simpa [Arena.covered] using List.mem_toFinset.mpr hi))
    generalize all_ = ys at path hsub ⊢
    induction ys with
    | nil => trivial
    | cons a ys ih =>
      obtain ⟨⟨r, rd, lk⟩, tl⟩ := path
      refine ⟨⟨r, ?_, lk⟩, ih tl (fun i hi => hsub i (List.mem_cons_of_mem _ hi))⟩
      change (h6 ∪ f6).lookup a = some r
      rw [Finmap.lookup_union_left (hsub a List.mem_cons_self), rd]
  obtain ⟨t6, run6, ht6Heap, _, _, _⟩ :=
    Arena.sweepFrom_runs (R := 0) (F := 4) (5 : Fin 6) s6 all_ hPool.nodup hSp hPool.head hNil
  have lift := arena_sweep0_stable.runs e run6
  have eqS : RecordFields.store e s6 = s := by
    refine Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
    change RecordFields.heap e (h6 ∪ f6) = s.heap
    rw [← Barrier.projectN_union, ← hheap, Barrier.heap_projectN]
  rw [eqS] at lift
  have hAllKeys : all_.toFinset = h6.keys := by rw [← hPool.keys]; simp [Arena.covered]
  have hLen : all_.length = regOwn.keys.card := by
    rw [← List.toFinset_card_of_nodup hPool.nodup, hAllKeys, Barrier.projectN_keys]
  have hS6Size : s6.size = s.size := by
    change (h6 ∪ f6).keys.card = s.heap.keys.card
    rw [← Barrier.projectN_union, ← hheap, Barrier.projectN_keys]
  have hT6Heap : t6.heap = f6 := ht6Heap.trans (clearedRows_union_disjoint hdis6 hAllKeys)
  refine ⟨RecordFields.store e t6, hLen ▸ hS6Size ▸ lift, ?_⟩
  change RecordFields.heap e t6.heap = frame
  rw [hT6Heap]
  exact heap_frame_eq hheap hdis

/-! ### Part 3: Global Rebuilding Program at `F = 12` -/

section GlobalBuild

variable {V : Type} {hp : Parametric.Heap V logBudget} {X : ChartIndex.Index hp}

/-- Scratch window size wide enough for `S`, the 27-reg registry, and both queries. -/
def workW (S : PhysSecondary hp X) : ℕ :=
  max (max S.regs 27) (max ((3 + X.kv) + 1) ((3 + X.kc) + 1))

/-- Private register count (`8` persistent state + `workW S` scratch + `8` saved/temp). -/
def privK (S : PhysSecondary hp X) : ℕ :=
  8 + (workW S + 8)

private abbrev GMem (S : PhysSecondary hp X) := Memory (privK S) 12
private abbrev GCode (S : PhysSecondary hp X) := Routine (9 + privK S) 12
private abbrev GScript (S : PhysSecondary hp X) := Script (9 + privK S) 12

private abbrev singleRow (r : ℕ) (row : Fin 12 → Word) : Rows 12 :=
  @Finmap.singleton ℕ (fun _ => Fin 12 → Word) r row

private def pub (S : PhysSecondary hp X) (i : Fin 9) : Fin (9 + privK S) := port i

private def stPriv (S : PhysSecondary hp X) (i : Fin 8) : Fin (privK S) :=
  ⟨i.val, by unfold privK; omega⟩

private def stReg (S : PhysSecondary hp X) (i : Fin 8) : Fin (9 + privK S) :=
  Fin.natAdd 9 (stPriv S i)

private abbrev rAnchor (S : PhysSecondary hp X) := stReg S 0
private abbrev rLive (S : PhysSecondary hp X) := stReg S 1
private abbrev rHist (S : PhysSecondary hp X) := stReg S 2
private abbrev rTTRoot (S : PhysSecondary hp X) := stReg S 3
private abbrev rTTCount (S : PhysSecondary hp X) := stReg S 4
private abbrev rTTPow (S : PhysSecondary hp X) := stReg S 5
private abbrev rLiveHead (S : PhysSecondary hp X) := stReg S 6
private abbrev rAllHead (S : PhysSecondary hp X) := stReg S 7

private def subEmb (S : PhysSecondary hp X) {m : ℕ} (hm : m ≤ workW S) :
    Fin m ↪ Fin (9 + privK S) where
  toFun i := ⟨17 + i.val, by unfold privK; omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; simp at this; omega)

private def tmpReg (S : PhysSecondary hp X) (i : Fin 8) : Fin (9 + privK S) :=
  ⟨17 + workW S + i.val, by unfold privK; omega⟩

private abbrev tAux (S : PhysSecondary hp X) := tmpReg S 0
private abbrev tX (S : PhysSecondary hp X) := tmpReg S 1
private abbrev tY (S : PhysSecondary hp X) := tmpReg S 2
private abbrev tOldAnchor (S : PhysSecondary hp X) := tmpReg S 3
private abbrev tOldAll (S : PhysSecondary hp X) := tmpReg S 4
private abbrev tCur (S : PhysSecondary hp X) := tmpReg S 5
private abbrev tRem (S : PhysSecondary hp X) := tmpReg S 6
private abbrev tZero (S : PhysSecondary hp X) := tmpReg S 7

private theorem subEmb_ne_pub (S : PhysSecondary hp X) {m} (hm : m ≤ workW S)
    (a : Fin m) (j : Fin 9) : subEmb S hm a ≠ pub S j := by
  intro h
  have h1 : (subEmb S hm a).val = 17 + a.val := rfl
  have h2 : (pub S j).val = j.val := rfl
  have h3 := congrArg Fin.val h
  omega

private theorem subEmb_ne_st (S : PhysSecondary hp X) {m} (hm : m ≤ workW S)
    (a : Fin m) (j : Fin 8) : subEmb S hm a ≠ stReg S j := by
  intro h
  have h1 : (subEmb S hm a).val = 17 + a.val := rfl
  have h2 : (stReg S j).val = 9 + j.val := rfl
  have h3 := congrArg Fin.val h
  omega

private theorem subEmb_ne_tmp (S : PhysSecondary hp X) {m} (hm : m ≤ workW S)
    (a : Fin m) (j : Fin 8) : subEmb S hm a ≠ tmpReg S j := by
  intro h
  have h1 : (subEmb S hm a).val = 17 + a.val := rfl
  have h2 : (tmpReg S j).val = 17 + workW S + j.val := rfl
  have h3 := congrArg Fin.val h
  omega

private theorem stReg_ne_pub (S : PhysSecondary hp X) (i : Fin 8) (j : Fin 9) :
    stReg S i ≠ pub S j := by
  intro h
  have h1 : (stReg S i).val = 9 + i.val := rfl
  have h2 : (pub S j).val = j.val := rfl
  have h3 := congrArg Fin.val h
  omega

private theorem tmpReg_ne_pub (S : PhysSecondary hp X) (i : Fin 8) (j : Fin 9) :
    tmpReg S i ≠ pub S j := by
  intro h
  have h1 : (tmpReg S i).val = 17 + workW S + i.val := rfl
  have h2 : (pub S j).val = j.val := rfl
  have h3 := congrArg Fin.val h
  omega

private theorem tmpReg_ne_st (S : PhysSecondary hp X) (i j : Fin 8) :
    tmpReg S i ≠ stReg S j := by
  intro h
  have h1 : (tmpReg S i).val = 17 + workW S + i.val := rfl
  have h2 : (stReg S j).val = 9 + j.val := rfl
  have h3 := congrArg Fin.val h
  omega

private theorem stReg_inj (S : PhysSecondary hp X) {i j : Fin 8} (h : stReg S i = stReg S j) : i = j :=
  Fin.ext (by have h1 := congrArg Fin.val h; change 9 + i.val = 9 + j.val at h1; omega)

private theorem tmpReg_inj (S : PhysSecondary hp X) {i j : Fin 8} (h : tmpReg S i = tmpReg S j) : i = j :=
  Fin.ext (by have h1 := congrArg Fin.val h; change 17 + workW S + i.val = 17 + workW S + j.val at h1; omega)

private abbrev subS (S : PhysSecondary hp X) : Fin S.regs ↪ Fin (9 + privK S) :=
  subEmb S (le_trans (le_max_left ..) (le_max_left ..))

private abbrev subReg (S : PhysSecondary hp X) : Fin 27 ↪ Fin (9 + privK S) :=
  subEmb S (le_trans (le_max_right ..) (le_max_left ..))

private abbrev subSw (S : PhysSecondary hp X) : Fin 4 ↪ Fin (9 + privK S) :=
  subEmb S (le_trans (by decide : 4 ≤ 27) (le_trans (le_max_right ..) (le_max_left ..)))

private abbrev subQV (S : PhysSecondary hp X) : Fin ((3 + X.kv) + 1) ↪ Fin (9 + privK S) :=
  subEmb S (le_trans (le_max_left ..) (le_max_right ..))

private abbrev subQC (S : PhysSecondary hp X) : Fin ((3 + X.kc) + 1) ↪ Fin (9 + privK S) :=
  subEmb S (le_trans (le_max_right ..) (le_max_right ..))

private abbrev stVals (S : PhysSecondary hp X) (s : GMem S) : Fin 8 → Word :=
  fun i => s.reg (stReg S i)

/-- Invariant for an active resident secondary + live-point registry anchored at a
12-field directory-node row `r`, independent of `rLive`. -/
private structure ActiveState (S : PhysSecondary hp X) (h : Rows 12) (B : Finset Point) (hist : ℕ)
    (regs : Fin 8 → Word) (owned : Rows 12) (secCr : ℕ) : Type where
  r : ℕ
  a : ℕ
  rRow : Fin 12 → Word
  st : S.State
  secOwn : Rows 12
  regOwn : Rows 12
  rs : RegState
  hOwn : owned = singleRow r rRow ∪ (secOwn ∪ regOwn)
  hDisR : (singleRow r rRow).Disjoint (secOwn ∪ regOwn)
  hDisSR : secOwn.Disjoint regOwn
  hR1 : rRow 1 = .ptr a
  hR2 : rRow 2 = .ptr a
  hSec : S.At h r a st secOwn
  hPts : S.points st = B
  hHist : S.history st = hist
  hCr : S.credit st = secCr
  hReg : RegAt regOwn B hist (regs 3) (regs 4) (regs 5) (regs 6) (regs 7) rs
  hReg0 : regs 0 = .ptr r
  hReg2 : regs 2 = .scalar hist

private theorem ActiveState.r_lookup {S : PhysSecondary hp X} {h B hist regs owned secCr}
    (act : ActiveState S h B hist regs owned secCr) :
    owned.lookup act.r = some act.rRow := by
  rcases act with ⟨r, a, rRow, st, secOwn, regOwn, rs, hOwn, _⟩
  dsimp only
  rw [hOwn, Finmap.lookup_union_left (by simp [singleRow]), Finmap.lookup_singleton_eq]

private def ActiveState.reframe {S : PhysSecondary hp X} {h h' B hist regs owned secCr}
    (act : ActiveState S h B hist regs owned secCr)
    (hlk : h'.lookup act.r = some act.rRow) :
    ActiveState S h' B hist regs owned secCr :=
  ⟨act.r, act.a, act.rRow, act.st, act.secOwn, act.regOwn, act.rs,
   act.hOwn, act.hDisR, act.hDisSR, act.hR1, act.hR2,
   S.at_congr act.hSec ⟨act.rRow, hlk, act.hR1, act.hR2⟩ (fun _ _ => rfl)
     (fun oldA rd => ⟨oldA, rd, fun _ _ _ _ _ => rfl⟩),
   act.hPts, act.hHist, act.hCr, act.hReg, act.hReg0, act.hReg2⟩

private def ActiveState.of_union {S : PhysSecondary hp X} {h B hist regs owned frame secCr}
    (act : ActiveState S h B hist regs owned secCr) :
    ActiveState S (owned ∪ frame) B hist regs owned secCr :=
  act.reframe (by rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some act.r_lookup), act.r_lookup])

private def ActiveState.to_owned {S : PhysSecondary hp X} {h B hist regs owned secCr}
    (act : ActiveState S h B hist regs owned secCr) :
    ActiveState S owned B hist regs owned secCr :=
  act.reframe act.r_lookup

private theorem ActiveState.card_le {S : PhysSecondary hp X} {h B hist regs owned secCr}
    (act : ActiveState S h B hist regs owned secCr) :
    owned.keys.card ≤ 1 + S.spaceC * (1 + hist) + 3 * hist := by
  rw [act.hOwn, Finmap.keys_union, Finmap.keys_union]
  have h1 := Finset.card_union_le (singleRow act.r act.rRow).keys (act.secOwn.keys ∪ act.regOwn.keys)
  have h2 := Finset.card_union_le act.secOwn.keys act.regOwn.keys
  have hs : (singleRow act.r act.rRow).keys.card = 1 := by simp [singleRow]
  have hsec := S.live_space act.hSec
  rw [act.hHist] at hsec
  have hreg := act.hReg.cardBound
  omega

private theorem union_assoc_rows {F : ℕ} (a b c : Rows F) : (a ∪ b) ∪ c = a ∪ (b ∪ c) := by
  apply Finmap.ext_lookup
  intro i
  by_cases ha : i ∈ a
  · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl ha)),
        Finmap.lookup_union_left ha, Finmap.lookup_union_left ha]
  · rw [Finmap.lookup_union_right ha]
    by_cases hb : i ∈ b
    · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hb)),
          Finmap.lookup_union_right ha, Finmap.lookup_union_left hb]
    · rw [Finmap.lookup_union_right (by simp [Finmap.mem_union, ha, hb]),
          Finmap.lookup_union_right hb]

private theorem union_comm_disjoint {F : ℕ} {a b : Rows F} (dis : a.Disjoint b) : a ∪ b = b ∪ a := by
  apply Finmap.ext_lookup
  intro i
  by_cases ha : i ∈ a
  · have hnb : i ∉ b := fun hb => dis i ha hb
    rw [Finmap.lookup_union_left ha, Finmap.lookup_union_right hnb]
  · by_cases hb : i ∈ b
    · rw [Finmap.lookup_union_right ha, Finmap.lookup_union_left hb]
    · rw [Finmap.lookup_union_right ha, Finmap.lookup_union_right hb,
          Finmap.lookup_eq_none.mpr ha, Finmap.lookup_eq_none.mpr hb]

private theorem union_card_le {F : ℕ} (a b : Rows F) : (a ∪ b).keys.card ≤ a.keys.card + b.keys.card := by
  rw [Finmap.keys_union]; exact Finset.card_union_le ..

private theorem disjoint_union_left_iff {F : ℕ} {a b c : Rows F} :
    (a ∪ b).Disjoint c ↔ a.Disjoint c ∧ b.Disjoint c := by
  constructor
  · intro h; exact ⟨fun i ha hc => h i (Finmap.mem_union.mpr (.inl ha)) hc,
                    fun i hb hc => h i (Finmap.mem_union.mpr (.inr hb)) hc⟩
  · rintro ⟨ha, hb⟩ i hab hc
    rcases Finmap.mem_union.mp hab with h | h
    · exact ha i h hc
    · exact hb i h hc

private theorem disjoint_union_right_iff {F : ℕ} {a b c : Rows F} :
    a.Disjoint (b ∪ c) ↔ a.Disjoint b ∧ a.Disjoint c := by
  constructor
  · intro h; exact ⟨fun i ha hb => h i ha (Finmap.mem_union.mpr (.inl hb)),
                    fun i ha hc => h i ha (Finmap.mem_union.mpr (.inr hc))⟩
  · rintro ⟨hb, hc⟩ i ha hbc
    rcases Finmap.mem_union.mp hbc with h | h
    · exact hb i ha h
    · exact hc i ha h

/-! #### Subroutine 1: `initFresh` -/

private def initPrep (S : PhysSecondary hp X) : GScript S :=
  assign (.copy (rAnchor S) (subS S ⟨0, by have := S.hregs; omega⟩))

private def initPost (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.constant 0 (rHist S)), .assignment (.clear (rTTRoot S)),
    .assignment (.clear (rTTCount S)), .assignment (.clear (rTTPow S)),
    .assignment (.clear (rLiveHead S)), .assignment (.clear (rAllHead S))]

private def initFresh (S : PhysSecondary hp X) : GCode S :=
  .seq (pub S 0) (Barrier.allocReg (rAnchor S))
    (.seq (pub S 0) ((initPrep S).code (pub S 0))
      (.seq (pub S 0) (RegisterMap.program S.create (subS S))
        ((initPost S).code (pub S 0))))

private theorem initFresh_runs (S : PhysSecondary hp X) (s : GMem S) {frame : Rows 12}
    (hheap : s.heap = frame) :
    ∃ t newOwn work,
      (initFresh S).Runs s t work (S.spaceC + 1 + frame.keys.card) ∧
      t.heap = newOwn ∪ frame ∧ newOwn.Disjoint frame ∧
      Nonempty (ActiveState S t.heap ∅ 0 (stVals S t) newOwn 0) ∧
      t.reg (rLive S) = s.reg (rLive S) ∧
      (∀ i : Fin 8, t.reg (tmpReg S i) = s.reg (tmpReg S i)) ∧
      (∀ i : Fin 9, t.reg (pub S i) = s.reg (pub S i)) ∧
      work ≤ S.rate + 20 := by
  let r := s.heap.keys.sup Nat.succ
  have rFresh : r ∉ frame.keys := by
    rw [← hheap]; exact fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  let s1 : GMem S := ⟨Function.update s.reg (rAnchor S) (.ptr r), s.heap.insert r (fun _ => .nil)⟩
  have step1 := Barrier.allocReg_runs s (rAnchor S)
  let s2 : GMem S := s1.put (subS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)
  have ev2 : (initPrep S).exec s1 = some s2 := by
    simp [initPrep, assign, Script.exec, Atom.exec, Assignment.eval, s1, s2, Store.put]
  have step2 := ((initPrep S).sound (pub S 0) ev2).1
  let frame1 : Rows 12 := frame.insert r (fun _ => .nil)
  have hS2Heap : s2.heap = frame1 := by simp [s2, s1, Store.put, hheap, frame1]
  have hS2Sub : (RegisterMap.gather (subS S) s2).reg ⟨0, by have := S.hregs; omega⟩ = .ptr r := by
    simp [RegisterMap.gather, s2, Store.put]
  obtain ⟨u3, a, secOwn, workC, runC, hu3Heap, hDisSec1, hAtSec, _, _, hWorkC⟩ :=
    S.create_runs (RegisterMap.gather (subS S) s2) frame1 r (fun _ => .nil) hS2Heap
      (Finmap.lookup_insert _) hS2Sub
  have step3 := RegisterMap.runs S.create (subS S) s2.reg runC
  rw [RegisterMap.store_gather] at step3
  let s3 : GMem S := RegisterMap.store (subS S) s2.reg u3
  let rRow' : Fin 12 → Word := Function.update (Function.update (fun _ => .nil) 1 (.ptr a)) 2 (.ptr a)
  have hFrame1Eq : frame1.insert r rRow' = singleRow r rRow' ∪ frame := by
    apply Finmap.ext_lookup
    intro i
    by_cases eq : i = r
    · subst i; simp [frame1, singleRow]
    · rw [Finmap.lookup_insert_of_ne _ eq, Finmap.lookup_union_right (by simp [singleRow, eq])]
      exact Finmap.lookup_insert_of_ne _ eq
  have hDisSecR : (singleRow r rRow').Disjoint secOwn := by
    intro i h1 h2
    have eq : i = r := Finset.mem_singleton.mp (by simpa [singleRow] using Finmap.mem_keys.mpr h1)
    subst i
    exact hDisSec1 r h2 (Finmap.mem_insert.mpr (.inl rfl))
  have hDisSecF : secOwn.Disjoint frame := by
    intro i h1 h2
    exact hDisSec1 i h1 (Finmap.mem_insert.mpr (.inr h2))
  have hDisRF : (singleRow r rRow').Disjoint frame := by
    intro i h1 h2
    have eq : i = r := Finset.mem_singleton.mp (by simpa [singleRow] using Finmap.mem_keys.mpr h1)
    subst i; exact rFresh (Finmap.mem_keys.mpr h2)
  let newOwn : Rows 12 := singleRow r rRow' ∪ (secOwn ∪ ∅)
  have hNewOwnEq : newOwn = singleRow r rRow' ∪ secOwn := by
    simp [newOwn]
  have hS3Heap : s3.heap = newOwn ∪ frame := by
    change u3.heap = newOwn ∪ frame
    rw [hu3Heap, hFrame1Eq, ← union_assoc_rows, union_comm_disjoint hDisSecR.symm, hNewOwnEq]
  have hDisNew : newOwn.Disjoint frame := by
    rw [hNewOwnEq, disjoint_union_left_iff]; exact ⟨hDisRF, hDisSecF⟩
  let s4 : GMem S := ((((((s3.put (rHist S) (.scalar 0)).put (rTTRoot S) .nil).put (rTTCount S) .nil).put
    (rTTPow S) .nil).put (rLiveHead S) .nil).put (rAllHead S) .nil)
  have ev4 : (initPost S).exec s3 = some s4 := by
    simp [initPost, ops, Script.exec, Atom.exec, Assignment.eval, s4, Store.put]
  have step4 := ((initPost S).sound (pub S 0) ev4).1
  have whole := Routine.seq_runs (pub S 0) step1
    (Routine.seq_runs (pub S 0) step2 (Routine.seq_runs (pub S 0) step3 step4))
  have hF1Card : frame1.keys.card = frame.keys.card + 1 := by
    have hk : frame1.keys = insert r frame.keys := by ext i; simp [frame1, Finmap.mem_keys]
    rw [hk, Finset.card_insert_of_notMem rFresh]
  have hS1Size : s1.size = frame.keys.card + 1 := by
    change s2.heap.keys.card = _; rw [hS2Heap]; exact hF1Card
  have hS3Size : s3.size ≤ S.spaceC + 1 + frame.keys.card := by
    have h := step3.output_size
    change s3.size ≤ S.spaceC + frame1.keys.card at h
    omega
  have hS3_st (j : Fin 8) : s3.reg (stReg S j) = s1.reg (stReg S j) := by
    have h1 := RegisterMap.outside (subS S) s2.reg u3.reg (fun a => subEmb_ne_st S _ a j)
    have h2 : s2.reg (stReg S j) = s1.reg (stReg S j) :=
      Function.update_of_ne (subEmb_ne_st S _ ⟨0, by have := S.hregs; omega⟩ j).symm ..
    exact h1.trans h2
  have hS3_tmp (j : Fin 8) : s3.reg (tmpReg S j) = s.reg (tmpReg S j) := by
    have h1 := RegisterMap.outside (subS S) s2.reg u3.reg (fun a => subEmb_ne_tmp S _ a j)
    have h2 : s2.reg (tmpReg S j) = s1.reg (tmpReg S j) :=
      Function.update_of_ne (subEmb_ne_tmp S _ ⟨0, by have := S.hregs; omega⟩ j).symm ..
    have h3 : s1.reg (tmpReg S j) = s.reg (tmpReg S j) :=
      Function.update_of_ne (tmpReg_ne_st S j 0) ..
    exact h1.trans (h2.trans h3)
  have hS3_pub (j : Fin 9) : s3.reg (pub S j) = s.reg (pub S j) := by
    have h1 := RegisterMap.outside (subS S) s2.reg u3.reg (fun a => subEmb_ne_pub S _ a j)
    have h2 : s2.reg (pub S j) = s1.reg (pub S j) :=
      Function.update_of_ne (subEmb_ne_pub S _ ⟨0, by have := S.hregs; omega⟩ j).symm ..
    have h3 : s1.reg (pub S j) = s.reg (pub S j) :=
      Function.update_of_ne (stReg_ne_pub S 0 j).symm ..
    exact h1.trans (h2.trans h3)
  have hStNe (i j : Fin 8) (h : i ≠ j) : stReg S i ≠ stReg S j := fun eq => h (stReg_inj S eq)
  have hS4_0 : s4.reg (rAnchor S) = .ptr r := by
    dsimp only [s4, Store.put]
    simp [hStNe, hS3_st 0, s1]
  have hS4_1 : s4.reg (rLive S) = s.reg (rLive S) := by
    dsimp only [s4, Store.put]
    simp [hStNe, hS3_st 1, s1]
  have hS4_2 : s4.reg (rHist S) = .scalar 0 := by
    dsimp only [s4, Store.put]
    simp [hStNe]
  have hS4_3 : s4.reg (rTTRoot S) = .nil := by
    dsimp only [s4, Store.put]; simp [hStNe]
  have hS4_4 : s4.reg (rTTCount S) = .nil := by
    dsimp only [s4, Store.put]; simp [hStNe]
  have hS4_5 : s4.reg (rTTPow S) = .nil := by
    dsimp only [s4, Store.put]; simp [hStNe]
  have hS4_6 : s4.reg (rLiveHead S) = .nil := by
    dsimp only [s4, Store.put]; simp [hStNe]
  have hS4_7 : s4.reg (rAllHead S) = .nil := by
    simp [s4, Store.put]
  have hS4_tmp (j : Fin 8) : s4.reg (tmpReg S j) = s.reg (tmpReg S j) := by
    dsimp only [s4, Store.put]
    simp [tmpReg_ne_st, hS3_tmp j]
  have hS4_pub (j : Fin 9) : s4.reg (pub S j) = s.reg (pub S j) := by
    dsimp only [s4, Store.put]
    simp [(stReg_ne_pub S _ j).symm, hS3_pub j]
  obtain ⟨_, hEmptyPts, hEmptyHist, hEmptyCr⟩ := S.empty_spec
  refine ⟨s4, newOwn, _, whole.mono le_rfl ?_, hS3Heap, hDisNew,
    ⟨⟨r, a, rRow', S.emptyState, secOwn, ∅, regEmptyState, rfl,
     by simpa using hDisSecR, (Finmap.disjoint_empty secOwn).symm, by simp [rRow'], by simp [rRow'],
     hAtSec, hEmptyPts, hEmptyHist, hEmptyCr,
     by simpa [hS4_3, hS4_4, hS4_5, hS4_6, hS4_7] using regAt_empty,
     hS4_0, hS4_2.trans (by simp)⟩⟩,
    hS4_1, hS4_tmp, hS4_pub, ?_⟩
  · have hsz : s.size = frame.keys.card := by simp [Store.size, hheap]
    change max (s.size + 1) (max s1.size (max (S.spaceC + frame1.keys.card) s3.size)) ≤ _
    omega
  · have hc1 : (initPrep S).cost = 1 := rfl
    have hc2 : (initPost S).cost = 12 := rfl
    change 1 + 1 + ((initPrep S).cost + 1 + (workC + 1 + (initPost S).cost)) ≤ _
    omega

/-! #### Subroutine 2: `insertOne` (shared by public insert and rebuild loop) -/

private def insertPrepS (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.copy (rAnchor S) (subS S ⟨0, by have := S.hregs; omega⟩)),
       .assignment (.copy (tX S) (subS S ⟨1, by have := S.hregs; omega⟩)),
       .assignment (.copy (tY S) (subS S ⟨2, by have := S.hregs; omega⟩))]

private def regLoadArgs (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.copy (rTTRoot S) (subReg S 0)),
       .assignment (.copy (rTTCount S) (subReg S 16)),
       .assignment (.copy (rTTPow S) (subReg S 17)),
       .assignment (.copy (rAllHead S) (subReg S 23)),
       .assignment (.copy (rLiveHead S) (subReg S 24)),
       .assignment (.copy (tX S) (subReg S 25)),
       .assignment (.copy (tY S) (subReg S 26))]

private def regSaveAndIncHist (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.copy (subReg S 0) (rTTRoot S)),
       .assignment (.copy (subReg S 16) (rTTCount S)),
       .assignment (.copy (subReg S 17) (rTTPow S)),
       .assignment (.copy (subReg S 23) (rAllHead S)),
       .assignment (.copy (subReg S 24) (rLiveHead S)),
       .assignment (.constant 1 (tAux S)),
       .assignment (.arithmetic .add (rHist S) (tAux S) (rHist S))]

private def insertOne (S : PhysSecondary hp X) : GCode S :=
  .seq (pub S 0) ((insertPrepS S).code (pub S 0))
    (.seq (pub S 0) (RegisterMap.program S.insert (subS S))
      (.seq (pub S 0) ((regLoadArgs S).code (pub S 0))
        (.seq (pub S 0) (RegisterMap.program regAdd (subReg S))
          ((regSaveAndIncHist S).code (pub S 0)))))

private def insertOneC (S : PhysSecondary hp X) : ℕ :=
  S.rate + 18 * Catalog.TicketTree.factor + 140

private theorem insertOne_runs (S : PhysSecondary hp X) (s : GMem S)
    {B : Finset Point} {hist secCr : ℕ} {owned frame : Rows 12} {p : Point}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (act : ActiveState S s.heap B hist (stVals S s) owned secCr)
    (hfresh : p ∉ B) (hx : s.reg (tX S) = .scalar p.1) (hy : s.reg (tY S) = .scalar p.2) :
    ∃ t owned' secCr' work,
      (insertOne S).Runs s t work ((S.spaceC + 3) * (1 + hist + 1) + 4 + frame.keys.card) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      Nonempty (ActiveState S t.heap (Insert.insert p B) (hist + 1) (stVals S t) owned' secCr') ∧
      t.reg (rAnchor S) = s.reg (rAnchor S) ∧
      t.reg (rLive S) = s.reg (rLive S) ∧
      (∀ i : Fin 8, i ≠ 0 → t.reg (tmpReg S i) = s.reg (tmpReg S i)) ∧
      (∀ i : Fin 9, t.reg (pub S i) = s.reg (pub S i)) ∧
      work + secCr' ≤ secCr + insertOneC S * logBudget (hist + 1) := by
  let anchor := singleRow act.r act.rRow
  have hDisRS : anchor.Disjoint act.secOwn := (disjoint_union_right_iff.mp act.hDisR).1
  have hDisRR : anchor.Disjoint act.regOwn := (disjoint_union_right_iff.mp act.hDisR).2
  have hDisRF : anchor.Disjoint frame := (disjoint_union_left_iff.mp (act.hOwn ▸ hdis)).1
  have hDisSF : act.secOwn.Disjoint frame := (disjoint_union_left_iff.mp (disjoint_union_left_iff.mp (act.hOwn ▸ hdis)).2).1
  have hDisRegF : act.regOwn.Disjoint frame := (disjoint_union_left_iff.mp (disjoint_union_left_iff.mp (act.hOwn ▸ hdis)).2).2
  -- Step 1: insertPrepS
  let s1 : GMem S :=
    ((s.put (subS S ⟨0, by have := S.hregs; omega⟩) (s.reg (rAnchor S))).put
      (subS S ⟨1, by have := S.hregs; omega⟩) (s.reg (tX S))).put
      (subS S ⟨2, by have := S.hregs; omega⟩) (s.reg (tY S))
  have ev1 : (insertPrepS S).exec s = some s1 := by
    simp [insertPrepS, ops, Script.exec, Atom.exec, Assignment.eval, s1, Store.put,
      (subEmb_ne_tmp S _ _ _).symm]
  have step1 := ((insertPrepS S).sound (pub S 0) ev1).1
  -- Step 2: S.insert with frameS = anchor ∪ (regOwn ∪ frame)
  let frameS : Rows 12 := anchor ∪ (act.regOwn ∪ frame)
  have hDisSecFrameS : act.secOwn.Disjoint frameS :=
    disjoint_union_right_iff.mpr ⟨hDisRS.symm, disjoint_union_right_iff.mpr ⟨act.hDisSR, hDisSF⟩⟩
  have hS1Heap : s1.heap = act.secOwn ∪ frameS :=
    calc s1.heap = owned ∪ frame := hheap
      _ = (anchor ∪ (act.secOwn ∪ act.regOwn)) ∪ frame := congrArg (· ∪ frame) act.hOwn
      _ = act.secOwn ∪ frameS := by
        rw [union_assoc_rows, union_assoc_rows, ← union_assoc_rows anchor act.secOwn _,
          union_comm_disjoint hDisRS, union_assoc_rows]
  have hS1Sub0 : (RegisterMap.gather (subS S) s1).reg ⟨0, by have := S.hregs; omega⟩ = .ptr act.r := by
    have n01 : (⟨0, by have := S.hregs; omega⟩ : Fin S.regs) ≠ ⟨1, by have := S.hregs; omega⟩ := by intro h; cases h
    have n02 : (⟨0, by have := S.hregs; omega⟩ : Fin S.regs) ≠ ⟨2, by have := S.hregs; omega⟩ := by intro h; cases h
    simp [RegisterMap.gather, s1, Store.put, (subS S).injective.ne n01, (subS S).injective.ne n02, act.hReg0]
  have hS1Sub1 : (RegisterMap.gather (subS S) s1).reg ⟨1, by have := S.hregs; omega⟩ = .scalar p.1 := by
    have n12 : (⟨1, by have := S.hregs; omega⟩ : Fin S.regs) ≠ ⟨2, by have := S.hregs; omega⟩ := by intro h; cases h
    simp [RegisterMap.gather, s1, Store.put, (subS S).injective.ne n12, hx]
  have hS1Sub2 : (RegisterMap.gather (subS S) s1).reg ⟨2, by have := S.hregs; omega⟩ = .scalar p.2 := by
    simp [RegisterMap.gather, s1, Store.put, hy]
  obtain ⟨u2, secOwn', st', workS, runS, hu2Heap, hDisSec'FrameS, hAtSec', _, hPts', hHist', _, hWorkS⟩ :=
    S.insert_runs (RegisterMap.gather (subS S) s1) act.secOwn frameS act.r act.a act.st p
      hS1Heap hDisSecFrameS act.hSec (act.hPts.symm ▸ hfresh) hS1Sub0 hS1Sub1 hS1Sub2
  have step2 := RegisterMap.runs S.insert (subS S) s1.reg runS
  rw [RegisterMap.store_gather] at step2
  let s2 : GMem S := RegisterMap.store (subS S) s1.reg u2
  have hS2_st (j : Fin 8) : s2.reg (stReg S j) = s.reg (stReg S j) := by
    have h1 := RegisterMap.outside (subS S) s1.reg u2.reg (fun a => subEmb_ne_st S _ a j)
    have h2 : s1.reg (stReg S j) = s.reg (stReg S j) := by
      simp [s1, Store.put, (subEmb_ne_st S _ _ j).symm]
    exact h1.trans h2
  have hS2_tmp (j : Fin 8) : s2.reg (tmpReg S j) = s.reg (tmpReg S j) := by
    have h1 := RegisterMap.outside (subS S) s1.reg u2.reg (fun a => subEmb_ne_tmp S _ a j)
    have h2 : s1.reg (tmpReg S j) = s.reg (tmpReg S j) := by
      simp [s1, Store.put, (subEmb_ne_tmp S _ _ j).symm]
    exact h1.trans h2
  have hS2_pub (j : Fin 9) : s2.reg (pub S j) = s.reg (pub S j) := by
    have h1 := RegisterMap.outside (subS S) s1.reg u2.reg (fun a => subEmb_ne_pub S _ a j)
    have h2 : s1.reg (pub S j) = s.reg (pub S j) := by
      simp [s1, Store.put, (subEmb_ne_pub S _ _ j).symm]
    exact h1.trans h2
  -- Step 3: regLoadArgs
  let s3 : GMem S :=
    ((((((s2.put (subReg S 0) (s2.reg (rTTRoot S))).put
      (subReg S 16) (s2.reg (rTTCount S))).put
      (subReg S 17) (s2.reg (rTTPow S))).put
      (subReg S 23) (s2.reg (rAllHead S))).put
      (subReg S 24) (s2.reg (rLiveHead S))).put
      (subReg S 25) (s2.reg (tX S))).put
      (subReg S 26) (s2.reg (tY S))
  have ev3 : (regLoadArgs S).exec s2 = some s3 := by
    simp [regLoadArgs, ops, Script.exec, Atom.exec, Assignment.eval, s3, Store.put,
      (subEmb_ne_st S _ _ _).symm, (subEmb_ne_tmp S _ _ _).symm]
  have step3 := ((regLoadArgs S).sound (pub S 0) ev3).1
  -- Step 4: regAdd with frameR = anchor ∪ (secOwn' ∪ frame)
  have hDisSec'R : anchor.Disjoint secOwn' := (disjoint_union_right_iff.mp hDisSec'FrameS).1.symm
  have hDisSec'Reg : secOwn'.Disjoint act.regOwn := (disjoint_union_right_iff.mp (disjoint_union_right_iff.mp hDisSec'FrameS).2).1
  have hDisSec'F : secOwn'.Disjoint frame := (disjoint_union_right_iff.mp (disjoint_union_right_iff.mp hDisSec'FrameS).2).2
  let frameR : Rows 12 := anchor ∪ (secOwn' ∪ frame)
  have hDisRegFrameR : act.regOwn.Disjoint frameR :=
    disjoint_union_right_iff.mpr ⟨hDisRR.symm, disjoint_union_right_iff.mpr ⟨hDisSec'Reg.symm, hDisRegF⟩⟩
  have hS3Heap : s3.heap = act.regOwn ∪ frameR := by
    change u2.heap = _
    rw [hu2Heap, show frameS = anchor ∪ (act.regOwn ∪ frame) from rfl,
      ← union_assoc_rows secOwn' anchor _, union_comm_disjoint hDisSec'R.symm,
      union_assoc_rows, ← union_assoc_rows secOwn' act.regOwn _, union_comm_disjoint hDisSec'Reg,
      union_assoc_rows, ← union_assoc_rows anchor act.regOwn _, union_comm_disjoint hDisRR,
      union_assoc_rows]
  have hSubRegEq (i j : Fin 27) : (subReg S i = subReg S j) ↔ i = j := (subReg S).injective.eq_iff
  have hRegAt3 : RegAt act.regOwn B hist
      ((RegisterMap.gather (subReg S) s3).reg 0)
      ((RegisterMap.gather (subReg S) s3).reg 16)
      ((RegisterMap.gather (subReg S) s3).reg 17)
      ((RegisterMap.gather (subReg S) s3).reg 24)
      ((RegisterMap.gather (subReg S) s3).reg 23) act.rs := by
    have h0 : (RegisterMap.gather (subReg S) s3).reg 0 = s.reg (rTTRoot S) := by
      simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_st 3]
    have h16 : (RegisterMap.gather (subReg S) s3).reg 16 = s.reg (rTTCount S) := by
      simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_st 4]
    have h17 : (RegisterMap.gather (subReg S) s3).reg 17 = s.reg (rTTPow S) := by
      simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_st 5]
    have h24 : (RegisterMap.gather (subReg S) s3).reg 24 = s.reg (rLiveHead S) := by
      simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_st 6]
    have h23 : (RegisterMap.gather (subReg S) s3).reg 23 = s.reg (rAllHead S) := by
      simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_st 7]
    rw [h0, h16, h17, h24, h23]; exact act.hReg
  have hG3X : (RegisterMap.gather (subReg S) s3).reg 25 = .scalar p.1 := by
    simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_tmp 1, hx]
  have hG3Y : (RegisterMap.gather (subReg S) s3).reg 26 = .scalar p.2 := by
    simp [RegisterMap.gather, s3, Store.put, hS2_tmp 2, hy]
  obtain ⟨u4, regOwn', rs', workR, runR, hu4Heap, hDisReg'FrameR, hRegAt', hWorkR⟩ :=
    regAdd_runs (RegisterMap.gather (subReg S) s3) hS3Heap hDisRegFrameR hRegAt3 hfresh hG3X hG3Y
  have step4 := RegisterMap.runs regAdd (subReg S) s3.reg runR
  rw [RegisterMap.store_gather] at step4
  let s4 : GMem S := RegisterMap.store (subReg S) s3.reg u4
  have hDisReg'R : anchor.Disjoint regOwn' := (disjoint_union_right_iff.mp hDisReg'FrameR).1.symm
  have hDisReg'Sec' : secOwn'.Disjoint regOwn' := (disjoint_union_right_iff.mp (disjoint_union_right_iff.mp hDisReg'FrameR).2).1.symm
  have hDisReg'F : regOwn'.Disjoint frame := (disjoint_union_right_iff.mp (disjoint_union_right_iff.mp hDisReg'FrameR).2).2
  let owned' : Rows 12 := anchor ∪ (secOwn' ∪ regOwn')
  have hDisOwn'F : owned'.Disjoint frame :=
    disjoint_union_left_iff.mpr ⟨hDisRF, disjoint_union_left_iff.mpr ⟨hDisSec'F, hDisReg'F⟩⟩
  have hS4Heap : s4.heap = owned' ∪ frame := by
    change u4.heap = _
    rw [hu4Heap, show frameR = anchor ∪ (secOwn' ∪ frame) from rfl,
      ← union_assoc_rows regOwn' anchor _, union_comm_disjoint hDisReg'R.symm,
      union_assoc_rows, ← union_assoc_rows regOwn' secOwn' _, union_comm_disjoint hDisReg'Sec'.symm,
      ← union_assoc_rows anchor (secOwn' ∪ regOwn') frame]
  -- Step 5: regSaveAndIncHist
  have hS4_st (j : Fin 8) : s4.reg (stReg S j) = s.reg (stReg S j) := by
    have h1 := RegisterMap.outside (subReg S) s3.reg u4.reg (fun a => subEmb_ne_st S _ a j)
    have h2 : s3.reg (stReg S j) = s2.reg (stReg S j) := by
      simp [s3, Store.put, (subEmb_ne_st S _ _ j).symm]
    exact h1.trans (h2.trans (hS2_st j))
  have hS4_tmp (j : Fin 8) : s4.reg (tmpReg S j) = s.reg (tmpReg S j) := by
    have h1 := RegisterMap.outside (subReg S) s3.reg u4.reg (fun a => subEmb_ne_tmp S _ a j)
    have h2 : s3.reg (tmpReg S j) = s2.reg (tmpReg S j) := by
      simp [s3, Store.put, (subEmb_ne_tmp S _ _ j).symm]
    exact h1.trans (h2.trans (hS2_tmp j))
  have hS4_pub (j : Fin 9) : s4.reg (pub S j) = s.reg (pub S j) := by
    have h1 := RegisterMap.outside (subReg S) s3.reg u4.reg (fun a => subEmb_ne_pub S _ a j)
    have h2 : s3.reg (pub S j) = s2.reg (pub S j) := by
      simp [s3, Store.put, (subEmb_ne_pub S _ _ j).symm]
    exact h1.trans (h2.trans (hS2_pub j))
  have hS4_sub (k : Fin 27) : s4.reg (subReg S k) = u4.reg k :=
    RegisterMap.inside (subReg S) s3.reg u4.reg k
  let s5 : GMem S :=
    (((((((s4.put (rTTRoot S) (u4.reg 0)).put
      (rTTCount S) (u4.reg 16)).put
      (rTTPow S) (u4.reg 17)).put
      (rAllHead S) (u4.reg 23)).put
      (rLiveHead S) (u4.reg 24)).put
      (tAux S) (.scalar 1)).put
      (rHist S) (.scalar (hist + 1)))
  have hStNe (i j : Fin 8) (h : i ≠ j) : stReg S i ≠ stReg S j := fun eq => h (stReg_inj S eq)
  have hHistS4 : s4.reg (rHist S) = .scalar hist := (hS4_st 2).trans act.hReg2
  have ev5 : (regSaveAndIncHist S).exec s4 = some s5 := by
    simp [regSaveAndIncHist, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval,
      s5, Store.put, hS4_sub, hHistS4, hStNe, subEmb_ne_st S, (tmpReg_ne_st S _ _).symm]
  have step5 := ((regSaveAndIncHist S).sound (pub S 0) ev5).1
  have whole := Routine.seq_runs (pub S 0) step1
    (Routine.seq_runs (pub S 0) step2
      (Routine.seq_runs (pub S 0) step3 (Routine.seq_runs (pub S 0) step4 step5)))
  -- Peak space bound
  have hFrameSCard : frameS.keys.card ≤ 1 + 3 * hist + frame.keys.card := by
    have h1 : frameS.keys.card ≤ anchor.keys.card + (act.regOwn ∪ frame).keys.card :=
      union_card_le anchor (act.regOwn ∪ frame)
    have h2 := union_card_le act.regOwn frame
    have ha : anchor.keys.card = 1 := by simp [anchor]
    have hr := act.hReg.cardBound
    omega
  have hS0Size : s.size ≤ 1 + S.spaceC * (1 + hist) + 3 * hist + frame.keys.card := by
    have h1 : s.size ≤ owned.keys.card + frame.keys.card := by
      unfold Store.size; rw [hheap]; exact union_card_le ..
    have h2 := act.card_le; omega
  have hS2Size : s2.size ≤ 1 + S.spaceC * (1 + hist + 1) + 3 * hist + frame.keys.card := by
    have h1 : s2.size ≤ secOwn'.keys.card + frameS.keys.card := by
      change u2.heap.keys.card ≤ _; rw [hu2Heap]; exact union_card_le ..
    have h2 := S.live_space hAtSec'; rw [hHist', act.hHist] at h2
    nlinarith
  have hS4Size : s4.size ≤ (S.spaceC + 3) * (1 + hist + 1) + 4 + frame.keys.card := by
    have := step4.output_size; change s4.size ≤ s3.size + 3 at this
    have : s3.size = s2.size := rfl
    nlinarith
  -- Reframe S.At onto s5.heap = owned' ∪ frame
  have hRlk5 : s5.heap.lookup act.r = some act.rRow := by
    change s4.heap.lookup act.r = some act.rRow
    rw [hS4Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (by simp [anchor]))),
        Finmap.lookup_union_left (by simp [anchor]), Finmap.lookup_singleton_eq]
  have hAtSec5 : S.At s5.heap act.r act.a st' secOwn' :=
    S.at_congr hAtSec' ⟨act.rRow, hRlk5, act.hR1, act.hR2⟩ (fun _ _ => rfl)
      (fun oldA rd => ⟨oldA, rd, fun _ _ _ _ _ => rfl⟩)
  have hS5_st0 : s5.reg (rAnchor S) = s.reg (rAnchor S) := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm, hS4_st 0]
  have hS5_st1 : s5.reg (rLive S) = s.reg (rLive S) := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm, hS4_st 1]
  have hS5_st2 : s5.reg (rHist S) = .scalar (hist + 1) := by dsimp only [s5, Store.put]; simp
  have hS5_st3 : s5.reg (rTTRoot S) = u4.reg 0 := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm]
  have hS5_st4 : s5.reg (rTTCount S) = u4.reg 16 := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm]
  have hS5_st5 : s5.reg (rTTPow S) = u4.reg 17 := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm]
  have hS5_st6 : s5.reg (rLiveHead S) = u4.reg 24 := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm]
  have hS5_st7 : s5.reg (rAllHead S) = u4.reg 23 := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm]
  have hS5_tmp (i : Fin 8) (hi : i ≠ 0) : s5.reg (tmpReg S i) = s.reg (tmpReg S i) := by
    have hne : tmpReg S i ≠ tAux S := fun eq => hi (tmpReg_inj S eq)
    dsimp only [s5, Store.put]
    simp [hne, tmpReg_ne_st, hS4_tmp i]
  have hS5_pub (i : Fin 9) : s5.reg (pub S i) = s.reg (pub S i) := by
    dsimp only [s5, Store.put]
    simp [(stReg_ne_pub S _ i).symm, (tmpReg_ne_pub S _ i).symm, hS4_pub i]
  refine ⟨s5, owned', S.credit st', _, whole.mono le_rfl ?_, hS4Heap, hDisOwn'F,
    ⟨⟨act.r, act.a, act.rRow, st', secOwn', regOwn', rs', rfl,
     disjoint_union_right_iff.mpr ⟨hDisSec'R, hDisReg'R⟩, hDisReg'Sec',
     act.hR1, act.hR2, hAtSec5, hPts'.trans (by rw [act.hPts]),
     hHist'.trans (by rw [act.hHist]), rfl,
     by simpa [hS5_st3, hS5_st4, hS5_st5, hS5_st6, hS5_st7] using hRegAt',
     hS5_st0.trans act.hReg0, hS5_st2.trans (by simp)⟩⟩,
    hS5_st0, hS5_st1, hS5_tmp, hS5_pub, ?_⟩
  · have hP2 : S.spaceC * (1 + S.history act.st + 1) + frameS.keys.card ≤
        (S.spaceC + 3) * (1 + hist + 1) + 4 + frame.keys.card := by
      rw [act.hHist]; nlinarith
    have hP4 : s3.size + 3 ≤ (S.spaceC + 3) * (1 + hist + 1) + 4 + frame.keys.card := by
      change s2.size + 3 ≤ _; nlinarith
    change max s.size (max (S.spaceC * (1 + S.history act.st + 1) + frameS.keys.card)
      (max s2.size (max (s3.size + 3) s4.size))) ≤ _
    have : s.size ≤ (S.spaceC + 3) * (1 + hist + 1) + 4 + frame.keys.card := by nlinarith
    have : s2.size ≤ (S.spaceC + 3) * (1 + hist + 1) + 4 + frame.keys.card := by nlinarith
    omega
  · have hc1 : (insertPrepS S).cost = 6 := rfl
    have hc3 : (regLoadArgs S).cost = 14 := rfl
    have hc5 : (regSaveAndIncHist S).cost = 14 := rfl
    have hlog : logBudget hist ≤ logBudget (hist + 1) := Rebuild.logBudget_mono (Nat.le_succ _)
    have hpos : 1 ≤ logBudget (hist + 1) := Nat.le_add_right 1 _
    rw [act.hHist, act.hCr] at hWorkS
    have hR' : workR ≤ (18 * Catalog.TicketTree.factor + 85) * logBudget (hist + 1) :=
      hWorkR.trans (Nat.mul_le_mul_left _ hlog)
    change (insertPrepS S).cost + 1 + (workS + 1 + ((regLoadArgs S).cost + 1 +
      (workR + 1 + (regSaveAndIncHist S).cost))) + S.credit st' ≤ _
    unfold insertOneC
    nlinarith only [hWorkS, hR', hc1, hc3, hc5, hpos]

/-! #### Subroutine 3: `deleteOne` -/

private def regSaveAndDecLive (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.copy (subReg S 0) (rTTRoot S)),
       .assignment (.copy (subReg S 16) (rTTCount S)),
       .assignment (.copy (subReg S 17) (rTTPow S)),
       .assignment (.copy (subReg S 23) (rAllHead S)),
       .assignment (.copy (subReg S 24) (rLiveHead S)),
       .assignment (.constant 1 (tAux S)),
       .assignment (.arithmetic .sub (rLive S) (tAux S) (rLive S))]

private def deleteOne (S : PhysSecondary hp X) : GCode S :=
  .seq (pub S 0) ((insertPrepS S).code (pub S 0))
    (.seq (pub S 0) (RegisterMap.program S.delete (subS S))
      (.seq (pub S 0) ((regLoadArgs S).code (pub S 0))
        (.seq (pub S 0) (RegisterMap.program regRemove (subReg S))
          ((regSaveAndDecLive S).code (pub S 0)))))

private def deleteOneC (S : PhysSecondary hp X) : ℕ :=
  2 * S.rate + Catalog.TicketTree.factor + 140

private theorem deleteOne_runs (S : PhysSecondary hp X) (s : GMem S)
    {B : Finset Point} {hist secCr : ℕ} {owned frame : Rows 12} {p : Point}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (act : ActiveState S s.heap B hist (stVals S s) owned secCr)
    (hLive : s.reg (rLive S) = .scalar B.card)
    (hmem : p ∈ B) (hx : s.reg (tX S) = .scalar p.1) (hy : s.reg (tY S) = .scalar p.2) :
    ∃ t owned' secCr' work,
      (deleteOne S).Runs s t work ((S.spaceC + 3) * (1 + hist) + 1 + frame.keys.card) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      Nonempty (ActiveState S t.heap (B.erase p) hist (stVals S t) owned' secCr') ∧
      t.reg (rLive S) = .scalar (B.erase p).card ∧
      work + secCr' ≤ secCr + deleteOneC S * logBudget (hist + 1) := by
  let anchor := singleRow act.r act.rRow
  have hDisRS : anchor.Disjoint act.secOwn := (disjoint_union_right_iff.mp act.hDisR).1
  have hDisRR : anchor.Disjoint act.regOwn := (disjoint_union_right_iff.mp act.hDisR).2
  have hDisRF : anchor.Disjoint frame := (disjoint_union_left_iff.mp (act.hOwn ▸ hdis)).1
  have hDisSF : act.secOwn.Disjoint frame := (disjoint_union_left_iff.mp (disjoint_union_left_iff.mp (act.hOwn ▸ hdis)).2).1
  have hDisRegF : act.regOwn.Disjoint frame := (disjoint_union_left_iff.mp (disjoint_union_left_iff.mp (act.hOwn ▸ hdis)).2).2
  -- Step 1: insertPrepS
  let s1 : GMem S :=
    ((s.put (subS S ⟨0, by have := S.hregs; omega⟩) (s.reg (rAnchor S))).put
      (subS S ⟨1, by have := S.hregs; omega⟩) (s.reg (tX S))).put
      (subS S ⟨2, by have := S.hregs; omega⟩) (s.reg (tY S))
  have ev1 : (insertPrepS S).exec s = some s1 := by
    simp [insertPrepS, ops, Script.exec, Atom.exec, Assignment.eval, s1, Store.put,
      (subEmb_ne_tmp S _ _ _).symm]
  have step1 := ((insertPrepS S).sound (pub S 0) ev1).1
  -- Step 2: S.delete
  let frameS : Rows 12 := anchor ∪ (act.regOwn ∪ frame)
  have hDisSecFrameS : act.secOwn.Disjoint frameS :=
    disjoint_union_right_iff.mpr ⟨hDisRS.symm, disjoint_union_right_iff.mpr ⟨act.hDisSR, hDisSF⟩⟩
  have hS1Heap : s1.heap = act.secOwn ∪ frameS :=
    calc s1.heap = owned ∪ frame := hheap
      _ = (anchor ∪ (act.secOwn ∪ act.regOwn)) ∪ frame := congrArg (· ∪ frame) act.hOwn
      _ = act.secOwn ∪ frameS := by
        rw [union_assoc_rows, union_assoc_rows, ← union_assoc_rows anchor act.secOwn _,
          union_comm_disjoint hDisRS, union_assoc_rows]
  have hS1Sub0 : (RegisterMap.gather (subS S) s1).reg ⟨0, by have := S.hregs; omega⟩ = .ptr act.r := by
    have n01 : (⟨0, by have := S.hregs; omega⟩ : Fin S.regs) ≠ ⟨1, by have := S.hregs; omega⟩ := by intro h; cases h
    have n02 : (⟨0, by have := S.hregs; omega⟩ : Fin S.regs) ≠ ⟨2, by have := S.hregs; omega⟩ := by intro h; cases h
    simp [RegisterMap.gather, s1, Store.put, (subS S).injective.ne n01, (subS S).injective.ne n02, act.hReg0]
  have hS1Sub1 : (RegisterMap.gather (subS S) s1).reg ⟨1, by have := S.hregs; omega⟩ = .scalar p.1 := by
    have n12 : (⟨1, by have := S.hregs; omega⟩ : Fin S.regs) ≠ ⟨2, by have := S.hregs; omega⟩ := by intro h; cases h
    simp [RegisterMap.gather, s1, Store.put, (subS S).injective.ne n12, hx]
  have hS1Sub2 : (RegisterMap.gather (subS S) s1).reg ⟨2, by have := S.hregs; omega⟩ = .scalar p.2 := by
    simp [RegisterMap.gather, s1, Store.put, hy]
  obtain ⟨u2, secOwn', st', workS, runS, hu2Heap, hDisSec'FrameS, hAtSec', _, hPts', hHist', _, hWorkS⟩ :=
    S.delete_runs (RegisterMap.gather (subS S) s1) act.secOwn frameS act.r act.a act.st p
      hS1Heap hDisSecFrameS act.hSec (act.hPts.symm ▸ hmem) hS1Sub0 hS1Sub1 hS1Sub2
  have step2 := RegisterMap.runs S.delete (subS S) s1.reg runS
  rw [RegisterMap.store_gather] at step2
  let s2 : GMem S := RegisterMap.store (subS S) s1.reg u2
  have hS2_st (j : Fin 8) : s2.reg (stReg S j) = s.reg (stReg S j) := by
    have h1 := RegisterMap.outside (subS S) s1.reg u2.reg (fun a => subEmb_ne_st S _ a j)
    have h2 : s1.reg (stReg S j) = s.reg (stReg S j) := by
      simp [s1, Store.put, (subEmb_ne_st S _ _ j).symm]
    exact h1.trans h2
  have hS2_tmp (j : Fin 8) : s2.reg (tmpReg S j) = s.reg (tmpReg S j) := by
    have h1 := RegisterMap.outside (subS S) s1.reg u2.reg (fun a => subEmb_ne_tmp S _ a j)
    have h2 : s1.reg (tmpReg S j) = s.reg (tmpReg S j) := by
      simp [s1, Store.put, (subEmb_ne_tmp S _ _ j).symm]
    exact h1.trans h2
  -- Step 3: regLoadArgs
  let s3 : GMem S :=
    ((((((s2.put (subReg S 0) (s2.reg (rTTRoot S))).put
      (subReg S 16) (s2.reg (rTTCount S))).put
      (subReg S 17) (s2.reg (rTTPow S))).put
      (subReg S 23) (s2.reg (rAllHead S))).put
      (subReg S 24) (s2.reg (rLiveHead S))).put
      (subReg S 25) (s2.reg (tX S))).put
      (subReg S 26) (s2.reg (tY S))
  have ev3 : (regLoadArgs S).exec s2 = some s3 := by
    simp [regLoadArgs, ops, Script.exec, Atom.exec, Assignment.eval, s3, Store.put,
      (subEmb_ne_st S _ _ _).symm, (subEmb_ne_tmp S _ _ _).symm]
  have step3 := ((regLoadArgs S).sound (pub S 0) ev3).1
  -- Step 4: regRemove
  have hDisSec'R : anchor.Disjoint secOwn' := (disjoint_union_right_iff.mp hDisSec'FrameS).1.symm
  have hDisSec'Reg : secOwn'.Disjoint act.regOwn := (disjoint_union_right_iff.mp (disjoint_union_right_iff.mp hDisSec'FrameS).2).1
  have hDisSec'F : secOwn'.Disjoint frame := (disjoint_union_right_iff.mp (disjoint_union_right_iff.mp hDisSec'FrameS).2).2
  let frameR : Rows 12 := anchor ∪ (secOwn' ∪ frame)
  have hDisRegFrameR : act.regOwn.Disjoint frameR :=
    disjoint_union_right_iff.mpr ⟨hDisRR.symm, disjoint_union_right_iff.mpr ⟨hDisSec'Reg.symm, hDisRegF⟩⟩
  have hS3Heap : s3.heap = act.regOwn ∪ frameR := by
    change u2.heap = _
    rw [hu2Heap, show frameS = anchor ∪ (act.regOwn ∪ frame) from rfl,
      ← union_assoc_rows secOwn' anchor _, union_comm_disjoint hDisSec'R.symm,
      union_assoc_rows, ← union_assoc_rows secOwn' act.regOwn _, union_comm_disjoint hDisSec'Reg,
      union_assoc_rows, ← union_assoc_rows anchor act.regOwn _, union_comm_disjoint hDisRR,
      union_assoc_rows]
  have hSubRegEq (i j : Fin 27) : (subReg S i = subReg S j) ↔ i = j := (subReg S).injective.eq_iff
  have hRegAt3 : RegAt act.regOwn B hist
      ((RegisterMap.gather (subReg S) s3).reg 0)
      ((RegisterMap.gather (subReg S) s3).reg 16)
      ((RegisterMap.gather (subReg S) s3).reg 17)
      ((RegisterMap.gather (subReg S) s3).reg 24)
      ((RegisterMap.gather (subReg S) s3).reg 23) act.rs := by
    have h0 : (RegisterMap.gather (subReg S) s3).reg 0 = s.reg (rTTRoot S) := by
      simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_st 3]
    have h16 : (RegisterMap.gather (subReg S) s3).reg 16 = s.reg (rTTCount S) := by
      simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_st 4]
    have h17 : (RegisterMap.gather (subReg S) s3).reg 17 = s.reg (rTTPow S) := by
      simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_st 5]
    have h24 : (RegisterMap.gather (subReg S) s3).reg 24 = s.reg (rLiveHead S) := by
      simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_st 6]
    have h23 : (RegisterMap.gather (subReg S) s3).reg 23 = s.reg (rAllHead S) := by
      simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_st 7]
    rw [h0, h16, h17, h24, h23]; exact act.hReg
  have hG3X : (RegisterMap.gather (subReg S) s3).reg 25 = .scalar p.1 := by
    simp [RegisterMap.gather, s3, Store.put, hSubRegEq, hS2_tmp 1, hx]
  have hG3Y : (RegisterMap.gather (subReg S) s3).reg 26 = .scalar p.2 := by
    simp [RegisterMap.gather, s3, Store.put, hS2_tmp 2, hy]
  obtain ⟨u4, regOwn', rs', workR, runR, hu4Heap, hDisReg'FrameR, hRegAt', hWorkR⟩ :=
    regRemove_runs (RegisterMap.gather (subReg S) s3) hS3Heap hDisRegFrameR hRegAt3 hmem hG3X hG3Y
  have step4 := RegisterMap.runs regRemove (subReg S) s3.reg runR
  rw [RegisterMap.store_gather] at step4
  let s4 : GMem S := RegisterMap.store (subReg S) s3.reg u4
  have hDisReg'R : anchor.Disjoint regOwn' := (disjoint_union_right_iff.mp hDisReg'FrameR).1.symm
  have hDisReg'Sec' : secOwn'.Disjoint regOwn' := (disjoint_union_right_iff.mp (disjoint_union_right_iff.mp hDisReg'FrameR).2).1.symm
  have hDisReg'F : regOwn'.Disjoint frame := (disjoint_union_right_iff.mp (disjoint_union_right_iff.mp hDisReg'FrameR).2).2
  let owned' : Rows 12 := anchor ∪ (secOwn' ∪ regOwn')
  have hDisOwn'F : owned'.Disjoint frame :=
    disjoint_union_left_iff.mpr ⟨hDisRF, disjoint_union_left_iff.mpr ⟨hDisSec'F, hDisReg'F⟩⟩
  have hS4Heap : s4.heap = owned' ∪ frame := by
    change u4.heap = _
    rw [hu4Heap, show frameR = anchor ∪ (secOwn' ∪ frame) from rfl,
      ← union_assoc_rows regOwn' anchor _, union_comm_disjoint hDisReg'R.symm,
      union_assoc_rows, ← union_assoc_rows regOwn' secOwn' _, union_comm_disjoint hDisReg'Sec'.symm,
      ← union_assoc_rows anchor (secOwn' ∪ regOwn') frame]
  -- Step 5: regSaveAndDecLive
  have hS4_st (j : Fin 8) : s4.reg (stReg S j) = s.reg (stReg S j) := by
    have h1 := RegisterMap.outside (subReg S) s3.reg u4.reg (fun a => subEmb_ne_st S _ a j)
    have h2 : s3.reg (stReg S j) = s2.reg (stReg S j) := by
      simp [s3, Store.put, (subEmb_ne_st S _ _ j).symm]
    exact h1.trans (h2.trans (hS2_st j))
  have hS4_sub (k : Fin 27) : s4.reg (subReg S k) = u4.reg k :=
    RegisterMap.inside (subReg S) s3.reg u4.reg k
  have hCardPos : 1 ≤ B.card := Finset.card_pos.mpr ⟨p, hmem⟩
  have hCardErase : (B.erase p).card = B.card - 1 := Finset.card_erase_of_mem hmem
  have hSubReal : ((B.card : ℝ) - 1) = ((B.erase p).card : ℝ) := by
    rw [hCardErase, Nat.cast_sub hCardPos, Nat.cast_one]
  let s5 : GMem S :=
    (((((((s4.put (rTTRoot S) (u4.reg 0)).put
      (rTTCount S) (u4.reg 16)).put
      (rTTPow S) (u4.reg 17)).put
      (rAllHead S) (u4.reg 23)).put
      (rLiveHead S) (u4.reg 24)).put
      (tAux S) (.scalar 1)).put
      (rLive S) (.scalar (B.erase p).card))
  have hStNe (i j : Fin 8) (h : i ≠ j) : stReg S i ≠ stReg S j := fun eq => h (stReg_inj S eq)
  have hLiveS4 : s4.reg (rLive S) = .scalar B.card := (hS4_st 1).trans hLive
  have ev5 : (regSaveAndDecLive S).exec s4 = some s5 := by
    simp [regSaveAndDecLive, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval,
      s5, Store.put, hS4_sub, hLiveS4, hStNe, subEmb_ne_st S, (tmpReg_ne_st S _ _).symm, hSubReal]
  have step5 := ((regSaveAndDecLive S).sound (pub S 0) ev5).1
  have whole := Routine.seq_runs (pub S 0) step1
    (Routine.seq_runs (pub S 0) step2
      (Routine.seq_runs (pub S 0) step3 (Routine.seq_runs (pub S 0) step4 step5)))
  have hFrameSCard : frameS.keys.card ≤ 1 + 3 * hist + frame.keys.card := by
    have h1 : frameS.keys.card ≤ anchor.keys.card + (act.regOwn ∪ frame).keys.card :=
      union_card_le anchor (act.regOwn ∪ frame)
    have h2 := union_card_le act.regOwn frame
    have ha : anchor.keys.card = 1 := by simp [anchor]
    have hr := act.hReg.cardBound; omega
  have hS0Size : s.size ≤ (S.spaceC + 3) * (1 + hist) + 1 + frame.keys.card := by
    have h1 : s.size ≤ owned.keys.card + frame.keys.card := by
      unfold Store.size; rw [hheap]; exact union_card_le ..
    have h2 := act.card_le; nlinarith
  have hS2Size : s2.size ≤ (S.spaceC + 3) * (1 + hist) + 1 + frame.keys.card := by
    have h1 : s2.size ≤ secOwn'.keys.card + frameS.keys.card := by
      change u2.heap.keys.card ≤ _; rw [hu2Heap]; exact union_card_le ..
    have h2 := S.live_space hAtSec'; rw [hHist', act.hHist] at h2
    nlinarith
  have hS4Size : s4.size ≤ (S.spaceC + 3) * (1 + hist) + 1 + frame.keys.card := by
    have := step4.output_size; change s4.size ≤ s2.size at this; omega
  have hRlk5 : s5.heap.lookup act.r = some act.rRow := by
    change s4.heap.lookup act.r = some act.rRow
    rw [hS4Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (by simp [anchor]))),
        Finmap.lookup_union_left (by simp [anchor]), Finmap.lookup_singleton_eq]
  have hAtSec5 : S.At s5.heap act.r act.a st' secOwn' :=
    S.at_congr hAtSec' ⟨act.rRow, hRlk5, act.hR1, act.hR2⟩ (fun _ _ => rfl)
      (fun oldA rd => ⟨oldA, rd, fun _ _ _ _ _ => rfl⟩)
  have hS5_st0 : s5.reg (rAnchor S) = .ptr act.r := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm, hS4_st 0, act.hReg0]
  have hS5_st1 : s5.reg (rLive S) = .scalar (B.erase p).card := by dsimp only [s5, Store.put]; simp
  have hS5_st2 : s5.reg (rHist S) = .scalar hist := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm, hS4_st 2, act.hReg2]
  have hS5_st3 : s5.reg (rTTRoot S) = u4.reg 0 := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm]
  have hS5_st4 : s5.reg (rTTCount S) = u4.reg 16 := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm]
  have hS5_st5 : s5.reg (rTTPow S) = u4.reg 17 := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm]
  have hS5_st6 : s5.reg (rLiveHead S) = u4.reg 24 := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm]
  have hS5_st7 : s5.reg (rAllHead S) = u4.reg 23 := by
    dsimp only [s5, Store.put]
    simp [hStNe, (tmpReg_ne_st S _ _).symm]
  refine ⟨s5, owned', S.credit st', _, whole.mono le_rfl ?_, hS4Heap, hDisOwn'F,
    ⟨⟨act.r, act.a, act.rRow, st', secOwn', regOwn', rs', rfl,
     disjoint_union_right_iff.mpr ⟨hDisSec'R, hDisReg'R⟩, hDisReg'Sec',
     act.hR1, act.hR2, hAtSec5, hPts'.trans (by rw [act.hPts]),
     hHist'.trans act.hHist, rfl,
     by simpa [hS5_st3, hS5_st4, hS5_st5, hS5_st6, hS5_st7] using hRegAt',
     hS5_st0, hS5_st2⟩⟩,
    hS5_st1, ?_⟩
  · have hP2 : S.spaceC * (1 + S.history act.st) + frameS.keys.card ≤
        (S.spaceC + 3) * (1 + hist) + 1 + frame.keys.card := by
      rw [act.hHist]; nlinarith
    change max s.size (max (S.spaceC * (1 + S.history act.st) + frameS.keys.card)
      (max s2.size (max s3.size s4.size))) ≤ _
    change s2.size ≤ _ at hS2Size
    have hS3eq : s3.size = s2.size := rfl
    omega
  · have hc1 : (insertPrepS S).cost = 6 := rfl
    have hc3 : (regLoadArgs S).cost = 14 := rfl
    have hc5 : (regSaveAndDecLive S).cost = 14 := rfl
    have hlog : logBudget hist ≤ logBudget (hist + 1) := Rebuild.logBudget_mono (Nat.le_succ _)
    have hpos : 1 ≤ logBudget (hist + 1) := Nat.le_add_right 1 _
    rw [act.hHist, act.hCr] at hWorkS
    have hS' : workS + S.credit st' ≤ secCr + 2 * S.rate * logBudget (hist + 1) := by
      have h1 := Nat.mul_le_mul_left S.rate hlog
      nlinarith only [hWorkS, h1]
    have hR' : workR ≤ (Catalog.TicketTree.factor + 80) * logBudget (hist + 1) :=
      hWorkR.trans (Nat.mul_le_mul_left _ hlog)
    change (insertPrepS S).cost + 1 + (workS + 1 + ((regLoadArgs S).cost + 1 +
      (workR + 1 + (regSaveAndDecLive S).cost))) + S.credit st' ≤ _
    unfold deleteOneC
    nlinarith only [hS', hR', hc1, hc3, hc5, hpos]

/-! #### Subroutine 4: `disposeOld` (shared by clear-to-empty and rebuild completion) -/

private def disposePrepClear (S : PhysSecondary hp X) : GScript S :=
  assign (.copy (tOldAnchor S) (subS S ⟨0, by have := S.hregs; omega⟩))

private def disposeReadHeader (S : PhysSecondary hp X) : GScript S :=
  .atom (.read (tOldAnchor S) 1 (tAux S))

private def disposePrepSweep (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.copy (tOldAll S) (subSw S 0)), .assignment (.clear (subSw S 3))]

private def disposeOld (S : PhysSecondary hp X) : GCode S :=
  .seq (pub S 0) ((disposePrepClear S).code (pub S 0))
    (.seq (pub S 0) (RegisterMap.program S.clear (subS S))
      (.seq (pub S 0) ((disposeReadHeader S).code (pub S 0))
        (.seq (pub S 0) (Barrier.freeReg (tAux S))
          (.seq (pub S 0) (Barrier.freeReg (tOldAnchor S))
            (.seq (pub S 0) ((disposePrepSweep S).code (pub S 0))
              (RegisterMap.program regSweep (subSw S)))))))

private theorem erase_singleton_union {F : ℕ} {a : ℕ} {h rest : Rows F}
    (dis : h.Disjoint rest) (hk : h.keys = {a}) :
    (h ∪ rest).erase a = rest := by
  apply Finmap.ext_lookup
  intro i
  by_cases eq : i = a
  · subst i
    have haH : a ∈ h := Finmap.mem_keys.mp (by rw [hk]; exact Finset.mem_singleton_self a)
    rw [Finmap.lookup_erase, Finmap.lookup_eq_none.mpr (fun hr => dis a haH hr)]
  · have hnaH : i ∉ h := fun hi => eq (Finset.mem_singleton.mp (hk ▸ Finmap.mem_keys.mpr hi))
    rw [Finmap.lookup_erase_ne eq, Finmap.lookup_union_right hnaH]

private theorem disposeOld_runs (S : PhysSecondary hp X) (s : GMem S)
    {B : Finset Point} {hist secCr : ℕ} {oldRegs : Fin 8 → Word} {oldOwn rest : Rows 12}
    (hheap : s.heap = oldOwn ∪ rest) (hdis : oldOwn.Disjoint rest)
    (act : ActiveState S s.heap B hist oldRegs oldOwn secCr)
    (hOldA : s.reg (tOldAnchor S) = oldRegs 0) (hOldAll : s.reg (tOldAll S) = oldRegs 7) :
    ∃ t work,
      (disposeOld S).Runs s t work s.size ∧
      t.heap = rest ∧
      (∀ i : Fin 8, t.reg (stReg S i) = s.reg (stReg S i)) ∧
      (∀ i : Fin 9, t.reg (pub S i) = s.reg (pub S i)) ∧
      work ≤ S.clearC * (1 + S.spaceC * (1 + hist)) + 12 * hist + 25 := by
  let anchor := singleRow act.r act.rRow
  have hDisRS : anchor.Disjoint act.secOwn := (disjoint_union_right_iff.mp act.hDisR).1
  have hDisRR : anchor.Disjoint act.regOwn := (disjoint_union_right_iff.mp act.hDisR).2
  have hDisRRest : anchor.Disjoint rest := (disjoint_union_left_iff.mp (act.hOwn ▸ hdis)).1
  have hDisSRest : act.secOwn.Disjoint rest := (disjoint_union_left_iff.mp (disjoint_union_left_iff.mp (act.hOwn ▸ hdis)).2).1
  have hDisRegRest : act.regOwn.Disjoint rest := (disjoint_union_left_iff.mp (disjoint_union_left_iff.mp (act.hOwn ▸ hdis)).2).2
  -- Step 1: copy tOldAnchor → subS 0
  let s1 : GMem S := s.put (subS S ⟨0, by have := S.hregs; omega⟩) (.ptr act.r)
  have ev1 : (disposePrepClear S).exec s = some s1 := by
    simp [disposePrepClear, assign, Script.exec, Atom.exec, Assignment.eval, s1, Store.put,
      hOldA, act.hReg0]
  have step1 := ((disposePrepClear S).sound (pub S 0) ev1).1
  -- Step 2: S.clear
  let frameC : Rows 12 := anchor ∪ (act.regOwn ∪ rest)
  have hDisSecFC : act.secOwn.Disjoint frameC :=
    disjoint_union_right_iff.mpr ⟨hDisRS.symm, disjoint_union_right_iff.mpr ⟨act.hDisSR, hDisSRest⟩⟩
  have hS1Heap : s1.heap = act.secOwn ∪ frameC :=
    calc s1.heap = oldOwn ∪ rest := hheap
      _ = (anchor ∪ (act.secOwn ∪ act.regOwn)) ∪ rest := congrArg (· ∪ rest) act.hOwn
      _ = act.secOwn ∪ frameC := by
        rw [union_assoc_rows, union_assoc_rows, ← union_assoc_rows anchor act.secOwn _,
          union_comm_disjoint hDisRS, union_assoc_rows]
  obtain ⟨u2, secEmpty, workC, runC, hu2Heap, hDisSecE, hAtEmpty, _, hWorkC⟩ :=
    S.clear_runs (RegisterMap.gather (subS S) s1) act.secOwn frameC act.r act.a act.st
      hS1Heap hDisSecFC act.hSec (by simp [RegisterMap.gather, s1, Store.put])
  have step2 := RegisterMap.runs S.clear (subS S) s1.reg runC
  rw [RegisterMap.store_gather] at step2
  let s2 : GMem S := RegisterMap.store (subS S) s1.reg u2
  have hS2_st (j : Fin 8) : s2.reg (stReg S j) = s.reg (stReg S j) :=
    (RegisterMap.outside (subS S) s1.reg u2.reg (fun a => subEmb_ne_st S _ a j)).trans
      (Function.update_of_ne (subEmb_ne_st S _ _ j).symm ..)
  have hS2_pub (j : Fin 9) : s2.reg (pub S j) = s.reg (pub S j) :=
    (RegisterMap.outside (subS S) s1.reg u2.reg (fun a => subEmb_ne_pub S _ a j)).trans
      (Function.update_of_ne (subEmb_ne_pub S _ _ j).symm ..)
  have hS2_tmp (j : Fin 8) : s2.reg (tmpReg S j) = s.reg (tmpReg S j) :=
    (RegisterMap.outside (subS S) s1.reg u2.reg (fun a => subEmb_ne_tmp S _ a j)).trans
      (Function.update_of_ne (subEmb_ne_tmp S _ _ j).symm ..)
  -- Step 3: read a := tOldAnchor[1] → tAux
  have hRlk2 : s2.heap.lookup act.r = some act.rRow := by
    change u2.heap.lookup act.r = some act.rRow
    have hDisER : anchor.Disjoint secEmpty := (disjoint_union_right_iff.mp hDisSecE).1.symm
    have hNotSE : act.r ∉ secEmpty := fun h => hDisER act.r (by simp [anchor]) h
    rw [hu2Heap, Finmap.lookup_union_right hNotSE, Finmap.lookup_union_left (by simp [anchor]),
        Finmap.lookup_singleton_eq]
  let s3 : GMem S := s2.put (tAux S) (.ptr act.a)
  have ev3 : (disposeReadHeader S).exec s2 = some s3 := by
    simp [disposeReadHeader, Script.exec, Atom.exec, hS2_tmp 3, hOldA, act.hReg0, hRlk2, act.hR1, s3, Store.put]
  have step3 := ((disposeReadHeader S).sound (pub S 0) ev3).1
  -- Step 4: freeReg tAux (erases `a`, which is ALL of `secEmpty`!)
  have hSecEKeys : secEmpty.keys = {act.a} := S.empty_keys hAtEmpty
  have haLive3 : act.a ∈ s3.heap := by
    change act.a ∈ u2.heap
    rw [hu2Heap]; exact Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (by rw [hSecEKeys]; exact Finset.mem_singleton_self _)))
  let s4 : GMem S := ⟨s3.reg, s3.heap.erase act.a⟩
  have step4 := Barrier.freeReg_runs s3 (tAux S) (by simp [s3, Store.put]) haLive3
  have hS4Heap : s4.heap = frameC := by
    change u2.heap.erase act.a = frameC
    rw [hu2Heap]
    exact erase_singleton_union hDisSecE hSecEKeys
  -- Step 5: freeReg tOldAnchor (erases `r`, which is ALL of `anchor`!)
  have hrLive4 : act.r ∈ s4.heap := by
    rw [hS4Heap]; exact Finmap.mem_union.mpr (.inl (by simp [anchor]))
  have hS4OldA : s4.reg (tOldAnchor S) = .ptr act.r := by
    change Function.update s2.reg (tAux S) (.ptr act.a) (tOldAnchor S) = .ptr act.r
    rw [Function.update_of_ne (fun eq => by have := tmpReg_inj S eq; contradiction), hS2_tmp 3, hOldA, act.hReg0]
  let s5 : GMem S := ⟨s4.reg, s4.heap.erase act.r⟩
  have step5 := Barrier.freeReg_runs s4 (tOldAnchor S) hS4OldA hrLive4
  have hS5Heap : s5.heap = act.regOwn ∪ rest := by
    change s4.heap.erase act.r = _
    rw [hS4Heap]
    exact erase_singleton_union (disjoint_union_right_iff.mpr ⟨hDisRR, hDisRRest⟩) (by simp [anchor])
  -- Step 6: prepSweep + regSweep
  have hS5OldAll : s5.reg (tOldAll S) = oldRegs 7 := by
    change Function.update s2.reg (tAux S) (.ptr act.a) (tOldAll S) = oldRegs 7
    rw [Function.update_of_ne (fun eq => by have := tmpReg_inj S eq; contradiction), hS2_tmp 4, hOldAll]
  let s6 : GMem S := (s5.put (subSw S 0) (oldRegs 7)).put (subSw S 3) .nil
  have ev6 : (disposePrepSweep S).exec s5 = some s6 := by
    simp [disposePrepSweep, ops, Script.exec, Atom.exec, Assignment.eval, s6, Store.put, hS5OldAll]
  have step6 := ((disposePrepSweep S).sound (pub S 0) ev6).1
  have hG6_0 : (RegisterMap.gather (subSw S) s6).reg 0 = oldRegs 7 := by
    simp [RegisterMap.gather, s6, Store.put, (subSw S).injective.ne (by decide : (0 : Fin 4) ≠ 3)]
  have hG6_3 : (RegisterMap.gather (subSw S) s6).reg 3 = .nil := by
    simp [RegisterMap.gather, s6, Store.put]
  obtain ⟨u7, run7, hu7Heap⟩ :=
    regSweep_runs (RegisterMap.gather (subSw S) s6) hS5Heap hDisRegRest (hG6_0.symm ▸ act.hReg.pool) hG6_3
  have step7 := RegisterMap.runs regSweep (subSw S) s6.reg run7
  rw [RegisterMap.store_gather] at step7
  let s7 : GMem S := RegisterMap.store (subSw S) s6.reg u7
  have whole := Routine.seq_runs (pub S 0) step1
    (Routine.seq_runs (pub S 0) step2
      (Routine.seq_runs (pub S 0) step3
        (Routine.seq_runs (pub S 0) step4
          (Routine.seq_runs (pub S 0) step5 (Routine.seq_runs (pub S 0) step6 step7)))))
  have hS2Sz : s2.size ≤ s.size := step2.output_size
  have hS4Sz : s4.size ≤ s.size := step4.output_size.trans hS2Sz
  have hS5Sz : s5.size ≤ s.size := step5.output_size.trans hS4Sz
  have hS7_st (j : Fin 8) : s7.reg (stReg S j) = s.reg (stReg S j) := by
    have h1 := RegisterMap.outside (subSw S) s6.reg u7.reg (fun a => subEmb_ne_st S _ a j)
    have h2 : s6.reg (stReg S j) = s5.reg (stReg S j) := by
      simp [s6, Store.put, (subEmb_ne_st S _ _ j).symm]
    have h3 : s5.reg (stReg S j) = s2.reg (stReg S j) :=
      Function.update_of_ne (tmpReg_ne_st S 0 j).symm ..
    exact h1.trans (h2.trans (h3.trans (hS2_st j)))
  have hS7_pub (j : Fin 9) : s7.reg (pub S j) = s.reg (pub S j) := by
    have h1 := RegisterMap.outside (subSw S) s6.reg u7.reg (fun a => subEmb_ne_pub S _ a j)
    have h2 : s6.reg (pub S j) = s5.reg (pub S j) := by
      simp [s6, Store.put, (subEmb_ne_pub S _ _ j).symm]
    have h3 : s5.reg (pub S j) = s2.reg (pub S j) :=
      Function.update_of_ne (tmpReg_ne_pub S 0 j).symm ..
    exact h1.trans (h2.trans (h3.trans (hS2_pub j)))
  refine ⟨s7, _, whole.mono le_rfl ?_, hu7Heap, hS7_st, hS7_pub, ?_⟩
  · change max s.size (max s1.size (max s2.size (max s3.size (max s4.size (max s5.size s6.size))))) ≤ s.size
    have : s1.size = s.size := rfl
    have : s3.size = s2.size := rfl
    have : s6.size = s5.size := rfl
    omega
  · have hc1 : (disposePrepClear S).cost = 1 := rfl
    have hc3 : (disposeReadHeader S).cost = 1 := rfl
    have hc6 : (disposePrepSweep S).cost = 4 := rfl
    have hSecCard := S.live_space act.hSec; rw [act.hHist] at hSecCard
    have hRegCard := act.hReg.cardBound
    have hC1 := hWorkC.trans (Nat.mul_le_mul_left S.clearC (Nat.add_le_add_left hSecCard 1))
    change (disposePrepClear S).cost + 1 + (workC + 1 + ((disposeReadHeader S).cost + 1 +
      (1 + 1 + (1 + 1 + ((disposePrepSweep S).cost + 1 + (4 * act.regOwn.keys.card + 1)))))) ≤ _
    omega

/-! #### Subroutine 5: `rebuildLoop` -/

private def rebuildStepRead (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.constant 1 (tAux S)),
       .assignment (.arithmetic .sub (tRem S) (tAux S) (tRem S)),
       .read (tCur S) 0 (tX S),
       .read (tCur S) 1 (tY S),
       .read (tCur S) 2 (tCur S)]

private def rebuildBody (S : PhysSecondary hp X) : GCode S :=
  .seq (pub S 0) ((rebuildStepRead S).code (pub S 0)) (insertOne S)

private def rebuildLoop (S : PhysSecondary hp X) : GCode S :=
  .repeatWhile (.less (tZero S) (tRem S)) (pub S 0) (rebuildBody S)

private theorem rebuildLoop_runs (S : PhysSecondary hp X) (ps : List Point) (m : ℕ)
    (s : GMem S) {B_acc : Finset Point} {secCr : ℕ} {newOwn rest : Rows 12}
    (hheap : s.heap = newOwn ∪ rest) (hdis : newOwn.Disjoint rest)
    (act : ActiveState S s.heap B_acc B_acc.card (stVals S s) newOwn secCr)
    (hEnt : Entries12 rest (s.reg (tCur S)) ps)
    (hRem : s.reg (tRem S) = .scalar ps.length)
    (hZero : s.reg (tZero S) = .scalar 0)
    (hFresh : ∀ q ∈ ps, q ∉ B_acc) (hNd : ps.Nodup) (hSum : B_acc.card + ps.length = m) :
    ∃ t finalOwn secCr' work,
      (rebuildLoop S).Runs s t work ((S.spaceC + 3) * (1 + m + 1) + 4 + rest.keys.card) ∧
      t.heap = finalOwn ∪ rest ∧ finalOwn.Disjoint rest ∧
      Nonempty (ActiveState S t.heap (B_acc ∪ ps.toFinset) m (stVals S t) finalOwn secCr') ∧
      t.reg (rLive S) = s.reg (rLive S) ∧
      t.reg (tOldAnchor S) = s.reg (tOldAnchor S) ∧
      t.reg (tOldAll S) = s.reg (tOldAll S) ∧
      (∀ i : Fin 9, t.reg (pub S i) = s.reg (pub S i)) ∧
      work + secCr' ≤ secCr + ps.length * (insertOneC S * logBudget m + 20) + 1 := by
  induction ps generalizing s B_acc secCr newOwn with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at hSum hRem
    subst m
    have hDone : (Comparison.less (tZero S) (tRem S)).target s = some false := by
      simp [Comparison.target, hZero, hRem]
    have hSz : s.size ≤ (S.spaceC + 3) * (1 + B_acc.card + 1) + 4 + rest.keys.card := by
      have h1 : s.size ≤ newOwn.keys.card + rest.keys.card := by
        unfold Store.size; rw [hheap]; exact union_card_le ..
      have h2 := act.card_le; nlinarith
    refine ⟨s, newOwn, secCr, 1, (Routine.while_done hDone).mono le_rfl hSz, hheap, hdis,
      ⟨by simpa using act⟩, rfl, rfl, rfl, fun _ => rfl, by omega⟩
  | cons q qs ih =>
    obtain ⟨ci, crow, hCurPtr, hCrowLk, hQx, hQy, hEntRest⟩ := hEnt
    have hCond : (Comparison.less (tZero S) (tRem S)).target s = some true := by
      simp only [Comparison.target, hZero, hRem]
      exact congrArg some (decide_eq_true (by exact_mod_cast Nat.succ_pos qs.length))
    have hCrowS : s.heap.lookup ci = some crow := by
      rw [hheap, Finmap.lookup_union_right (fun hm => hdis ci hm (Finmap.mem_of_lookup_eq_some hCrowLk)), hCrowLk]
    let s1 : GMem S :=
      (((((s.put (tAux S) (.scalar 1)).put (tRem S) (.scalar qs.length)).put
        (tX S) (.scalar q.1)).put (tY S) (.scalar q.2)).put (tCur S) (crow 2))
    have hTmpNe (i j : Fin 8) (h : i ≠ j) : tmpReg S i ≠ tmpReg S j := fun eq => h (tmpReg_inj S eq)
    have evRead : (rebuildStepRead S).exec s = some s1 := by
      simp [rebuildStepRead, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval,
        s1, Store.put, hRem, hCurPtr, hCrowS, hQx, hQy, hTmpNe]
    have stepRead := ((rebuildStepRead S).sound (pub S 0) evRead).1
    have hS1_st (i : Fin 8) : s1.reg (stReg S i) = s.reg (stReg S i) := by
      simp [s1, Store.put, (tmpReg_ne_st S _ i).symm]
    have hAct1 : ActiveState S s1.heap B_acc B_acc.card (stVals S s1) newOwn secCr := by
      have hst : stVals S s1 = stVals S s := funext hS1_st
      rw [hst]; exact act
    have hqFresh : q ∉ B_acc := hFresh q List.mem_cons_self
    have hS1X : s1.reg (tX S) = .scalar q.1 := by simp [s1, Store.put, hTmpNe]
    have hS1Y : s1.reg (tY S) = .scalar q.2 := by simp [s1, Store.put, hTmpNe]
    obtain ⟨s2, newOwn', secCr1, work1, stepIns, hS2Heap, hDis2, ⟨act2⟩, _, hS2Live, hS2Tmp, hS2Pub, hPaid1⟩ :=
      insertOne_runs S s1 hheap hdis hAct1 hqFresh hS1X hS1Y
    have stepBody := Routine.seq_runs (pub S 0) stepRead stepIns
    have hCardIns : (Insert.insert q B_acc).card = B_acc.card + 1 := Finset.card_insert_of_notMem hqFresh
    have hAct2' : ActiveState S s2.heap (Insert.insert q B_acc) (Insert.insert q B_acc).card
        (stVals S s2) newOwn' secCr1 := hCardIns.symm ▸ act2
    have hS2Cur : s2.reg (tCur S) = crow 2 := (hS2Tmp 5 (by decide)).trans (by simp [s1, Store.put])
    have hS2Rem : s2.reg (tRem S) = .scalar qs.length :=
      (hS2Tmp 6 (by decide)).trans (by simp [s1, Store.put, hTmpNe])
    have hS2Zero : s2.reg (tZero S) = .scalar 0 :=
      (hS2Tmp 7 (by decide)).trans (by simp [s1, Store.put, hTmpNe, hZero])
    have hFreshQs : ∀ x ∈ qs, x ∉ Insert.insert q B_acc := by
      intro x hx
      rw [Finset.mem_insert, not_or]
      exact ⟨fun eq => (List.nodup_cons.mp hNd).1 (eq ▸ hx), hFresh x (List.mem_cons_of_mem _ hx)⟩
    have hSum' : (Insert.insert q B_acc).card + qs.length = m := by
      rw [hCardIns]; simp only [List.length_cons] at hSum; omega
    obtain ⟨t, finalOwn, secCr', workRest, stepRest, hTHeap, hDisT, ⟨actT⟩, hTLive, hTOldA, hTOldAll, hTPub, hPaidRest⟩ :=
      ih s2 hS2Heap hDis2 hAct2' (hS2Cur.symm ▸ hEntRest) hS2Rem hS2Zero hFreshQs (List.nodup_cons.mp hNd).2 hSum'
    have whole := Routine.while_step hCond stepBody stepRest
    have hMerge : Insert.insert q B_acc ∪ qs.toFinset = B_acc ∪ (q :: qs).toFinset := by
      ext x; simp [Finset.mem_insert, Finset.mem_union]
    rw [hMerge] at actT
    have hLogLe : logBudget (B_acc.card + 1) ≤ logBudget m :=
      Rebuild.logBudget_mono (by simp only [List.length_cons] at hSum; omega)
    have hS0Sz : s.size ≤ (S.spaceC + 3) * (1 + m + 1) + 4 + rest.keys.card := by
      have h1 : s.size ≤ newOwn.keys.card + rest.keys.card := by
        unfold Store.size; rw [hheap]; exact union_card_le ..
      have h2 := act.card_le; simp only [List.length_cons] at hSum; nlinarith
    have hBodyPk : (S.spaceC + 3) * (1 + B_acc.card + 1) + 4 + rest.keys.card ≤
        (S.spaceC + 3) * (1 + m + 1) + 4 + rest.keys.card := by
      simp only [List.length_cons] at hSum; nlinarith
    have hS2Sz : s2.size ≤ (S.spaceC + 3) * (1 + m + 1) + 4 + rest.keys.card :=
      stepIns.output_size.trans hBodyPk
    have hS1_oldA : s1.reg (tOldAnchor S) = s.reg (tOldAnchor S) := by
      simp [s1, Store.put, hTmpNe]
    have hS1_oldAll : s1.reg (tOldAll S) = s.reg (tOldAll S) := by
      simp [s1, Store.put, hTmpNe]
    have hS1_pub (i : Fin 9) : s1.reg (pub S i) = s.reg (pub S i) := by
      simp [s1, Store.put, (tmpReg_ne_pub S _ i).symm]
    have hS1_live : s1.reg (rLive S) = s.reg (rLive S) := hS1_st 1
    refine ⟨t, finalOwn, secCr', _, whole.mono le_rfl ?_, hTHeap, hDisT, ⟨actT⟩,
      hTLive.trans (hS2Live.trans hS1_live),
      hTOldA.trans ((hS2Tmp 3 (by decide)).trans hS1_oldA),
      hTOldAll.trans ((hS2Tmp 4 (by decide)).trans hS1_oldAll),
      fun i => (hTPub i).trans ((hS2Pub i).trans (hS1_pub i)), ?_⟩
    · omega
    · have hcR : (rebuildStepRead S).cost = 10 := rfl
      have hMul := Nat.mul_le_mul_left (insertOneC S) hLogLe
      simp only [List.length_cons, Nat.succ_mul]
      change (rebuildStepRead S).cost + 1 + work1 + 2 + workRest + secCr' ≤ _
      omega

/-! #### Part 4: Full `SingleChart.Program`, `SingleChart.Spec`, and `realizes_of_secondary` -/

private def editInsertPrep (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.copy (pub S 1) (tX S)),
       .assignment (.copy (pub S 2) (tY S)),
       .assignment (.clear (tAux S))]

private def editInsertInitBranch (S : PhysSecondary hp X) : GCode S :=
  .branch (.equal (rAnchor S) (tAux S))
    (.seq (pub S 0) (initFresh S) ((assign (.constant 0 (rLive S))).code (pub S 0)))
    (.skip _ _)

private def editInsertIncLive (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.constant 1 (tAux S)),
       .assignment (.arithmetic .add (rLive S) (tAux S) (rLive S))]

private def editInsert (S : PhysSecondary hp X) : GCode S :=
  .seq (pub S 0) ((editInsertPrep S).code (pub S 0))
    (.seq (pub S 0) (editInsertInitBranch S)
      (.seq (pub S 0) (insertOne S) ((editInsertIncLive S).code (pub S 0))))

private def clearAllSt (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.clear (stReg S 0)), .assignment (.clear (stReg S 1)),
       .assignment (.clear (stReg S 2)), .assignment (.clear (stReg S 3)),
       .assignment (.clear (stReg S 4)), .assignment (.clear (stReg S 5)),
       .assignment (.clear (stReg S 6)), .assignment (.clear (stReg S 7))]

private def saveOldForClear (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.copy (rAnchor S) (tOldAnchor S)),
       .assignment (.copy (rAllHead S) (tOldAll S))]

private def clearToEmpty (S : PhysSecondary hp X) : GCode S :=
  .seq (pub S 0) ((saveOldForClear S).code (pub S 0))
    (.seq (pub S 0) (disposeOld S) ((clearAllSt S).code (pub S 0)))

private def saveOldForRebuild (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.copy (rAnchor S) (tOldAnchor S)),
       .assignment (.copy (rAllHead S) (tOldAll S)),
       .assignment (.copy (rLiveHead S) (tCur S)),
       .assignment (.copy (rLive S) (tRem S))]

private def rebuildToFresh (S : PhysSecondary hp X) : GCode S :=
  .seq (pub S 0) ((saveOldForRebuild S).code (pub S 0))
    (.seq (pub S 0) (initFresh S)
      (.seq (pub S 0) (rebuildLoop S) (disposeOld S)))

private def resetOrClear (S : PhysSecondary hp X) : GCode S :=
  .seq (pub S 0) ((assign (.constant 0 (tZero S))).code (pub S 0))
    (.branch (.equal (rLive S) (tZero S)) (clearToEmpty S) (rebuildToFresh S))

private def editDeletePrep (S : PhysSecondary hp X) : GScript S :=
  ops [.assignment (.copy (pub S 1) (tX S)), .assignment (.copy (pub S 2) (tY S))]

private def editDelete (S : PhysSecondary hp X) : GCode S :=
  .seq (pub S 0) ((editDeletePrep S).code (pub S 0))
    (.seq (pub S 0) (deleteOne S)
      (.seq (pub S 0) ((assign (.arithmetic .add (rLive S) (rLive S) (tAux S))).code (pub S 0))
        (.branch (.less (rHist S) (tAux S)) (.skip _ _) (resetOrClear S))))

private def queryPrep {d : ℕ} (S : PhysSecondary hp X) (emb : Fin ((3 + d) + 1) ↪ Fin (9 + privK S)) : GScript S :=
  ops [.read (rAnchor S) 1 (emb (Fin.castAdd 1 (smallPort d 0))),
       .assignment (.copy (pub S 1) (emb (Fin.castAdd 1 (smallPort d 1)))),
       .assignment (.copy (pub S 2) (emb (Fin.castAdd 1 (smallPort d 2))))]

private def queryCopyOut {d : ℕ} (S : PhysSecondary hp X) (emb : Fin ((3 + d) + 1) ↪ Fin (9 + privK S)) : GScript S :=
  ops [.assignment (.copy (emb (Fin.castAdd 1 (smallPort d 0))) (pub S 0)),
       .assignment (.copy (emb (Fin.castAdd 1 (smallPort d 1))) (pub S 1)),
       .assignment (.copy (emb (Fin.castAdd 1 (smallPort d 2))) (pub S 2))]

private def queryWrap {d : ℕ} (S : PhysSecondary hp X)
    (emb : Fin ((3 + d) + 1) ↪ Fin (9 + privK S)) (Q : Routine ((3 + d) + 1) 12) : GCode S :=
  .seq (pub S 0) ((assign (.clear (tAux S))).code (pub S 0))
    (.branch (.equal (rAnchor S) (tAux S))
      ((assign (.clear (pub S 0))).code (pub S 0))
      (.seq (pub S 0) ((queryPrep S emb).code (pub S 0))
        (.seq (pub S 0) (RegisterMap.program Q emb) ((queryCopyOut S emb).code (pub S 0)))))

private def globalProgram (S : PhysSecondary hp X) : SingleChart.Program (privK S) 12 where
  edit er := if er then editDelete S else editInsert S
  vertical := queryWrap S (subQV S) (Barrier.widenQuery 8 (derefIndex X).vertical)
  contact := queryWrap S (subQC S) (Barrier.widenQuery 8 (derefIndex X).contact)

private def gSavings (S : PhysSecondary hp X) : ℕ :=
  insertOneC S + 2 * S.clearC * S.spaceC + 50

private def gAllowance (S : PhysSecondary hp X) : ℕ :=
  S.rate + 4 * S.clearC * (1 + S.spaceC) + 250

private def gRate (S : PhysSecondary hp X) : ℕ :=
  5 * (S.spaceC + 3) + 2 * (insertOneC S + deleteOneC S + gSavings S) + gAllowance S +
    (X.price + 2) * (2 * hp.factor + 4) + ChartIndex.widthCost X.kv + ChartIndex.widthCost X.kc + 80

/-- Persistent invariant for `globalProgram S` at uniform field width `F = 12`. -/
private def GlobalInv (S : PhysSecondary hp X) : Rep (privK S) 12 := fun B cr m =>
  if B = ∅ then
    m.heap = ∅ ∧ cr = 0 ∧ ∀ i : Fin 8, m.reg (stPriv S i) = .nil
  else
    ∃ (e : Rebuild.Epoch) (secCr : ℕ),
      e.live = B.card ∧
      m.reg (stPriv S 1) = .scalar e.live ∧
      cr = secCr + gSavings S * e.potential ∧
      Nonempty (ActiveState S m.heap B e.history (fun i => m.reg (stPriv S i)) m.heap secCr)

private theorem stVals_eq_extra (S : PhysSecondary hp X) (s : GMem S) :
    stVals S s = fun i => s.extra (stPriv S i) := rfl

private theorem kept_project8_union {owned frame : Rows 12} :
    Kept (Barrier.projectN 8 owned) (Barrier.projectN 8 (owned ∪ frame)) := by
  intro i row rd
  rw [Barrier.projectN_lookup] at rd
  obtain ⟨r12, rd12, eq⟩ := Option.map_eq_some_iff.mp rd
  rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd12), rd12]
  exact congrArg some eq

private theorem empty_boundAnswer (q : Point) : IntervalTree.BoundAnswer ∅ q none := by
  refine ⟨?_, fun _ h => by cases h⟩
  simp [IntervalTree.value, Parametric.rightBound]

private theorem queryWrap_runs {d : ℕ} (S : PhysSecondary hp X)
    (hm : (3 + d) + 1 ≤ workW S) (P : Routine (3 + d) 4)
    (s : GMem S) {cr : ℕ} {Bset : Finset Point} {owned frame : Rows 12}
    (hheap : s.heap = owned ∪ frame) (_hdis : owned.Disjoint frame)
    (hInv : GlobalInv S Bset cr ⟨s.extra, owned⟩)
    (p : Point) (arg : Argument s p) (time space : ℕ) (answer : Option Point → Prop)
    (hEmpty : Bset = ∅ → answer none)
    (hCall : ∀ (e : Rebuild.Epoch) (secCr : ℕ), e.live = Bset.card →
      ∀ (act : ActiveState S owned Bset e.history (stVals S s) owned secCr)
      (aRow : Fin 12 → Word),
      act.secOwn.lookup act.a = some aRow →
      ∀ z : Store (3 + d) 4, Kept (Barrier.projectN 8 act.secOwn) z.heap →
        z.reg (smallPort d 0) = aRow 0 →
        z.reg (smallPort d 1) = .scalar p.1 → z.reg (smallPort d 2) = .scalar p.2 →
        ∃ t ans, P.Runs z t time (z.size + space) ∧ t.heap = z.heap ∧ SmallReply t ans ∧ answer ans) :
    ∃ t ans work,
      (queryWrap S (subEmb S hm) (Barrier.widenQuery 8 (derefCode P))).Runs s t work (s.size + (space + 1)) ∧
      t.heap = s.heap ∧ stVals S t = stVals S s ∧ PointReply t ans ∧ answer ans ∧
      work ≤ time + ChartIndex.widthCost d + 20 := by
  let emb := subEmb S hm
  let s1 : GMem S := s.put (tAux S) .nil
  have ev1 : (assign (.clear (tAux S)) : GScript S).exec s = some s1 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, s1, Store.put]
  have step1 := ((assign (.clear (tAux S)) : GScript S).sound (pub S 0) ev1).1
  have hS1_st (i : Fin 8) : s1.reg (stReg S i) = s.reg (stReg S i) :=
    Function.update_of_ne (tmpReg_ne_st S 0 i).symm ..
  have hS1_pub (i : Fin 9) : s1.reg (pub S i) = s.reg (pub S i) :=
    Function.update_of_ne (tmpReg_ne_pub S 0 i).symm ..
  by_cases hB : Bset = ∅
  · subst hB
    simp only [GlobalInv, ite_true] at hInv
    obtain ⟨_, _, hNilSt⟩ := hInv
    have hAnchNil : s1.reg (rAnchor S) = .nil := (hS1_st 0).trans (hNilSt 0)
    have hAuxNil : s1.reg (tAux S) = .nil := by simp [s1, Store.put]
    have hCond : (Comparison.equal (rAnchor S) (tAux S)).target s1 = some true := by
      simp [Comparison.target, hAnchNil, hAuxNil]
    let s2 : GMem S := s1.put (pub S 0) .nil
    have ev2 : (assign (.clear (pub S 0)) : GScript S).exec s1 = some s2 := by
      simp [assign, Script.exec, Atom.exec, Assignment.eval, s2, Store.put]
    have step2 := ((assign (.clear (pub S 0)) : GScript S).sound (pub S 0) ev2).1
    have br := Routine.branch_runs (Q := .seq (pub S 0) ((queryPrep S emb).code (pub S 0))
      (.seq (pub S 0) (RegisterMap.program (Barrier.widenQuery 8 (derefCode P)) emb)
        ((queryCopyOut S emb).code (pub S 0)))) hCond step2
    have whole := Routine.seq_runs (pub S 0) step1 br
    refine ⟨s2, none, _, whole.mono le_rfl (by simp [s1, Store.size, Store.put]),
      rfl, funext (fun i => (Function.update_of_ne (stReg_ne_pub S i 0) ..).trans (hS1_st i)),
      by simp [PointReply, s2, Store.put, pub], hEmpty rfl, by simp [assign, Script.cost]⟩
  · simp only [GlobalInv, ite_false, hB] at hInv
    obtain ⟨e, secCr, hLiveE, _, _, ⟨act⟩⟩ := hInv
    have hAnchPtr : s1.reg (rAnchor S) = .ptr act.r := (hS1_st 0).trans act.hReg0
    have hAuxNil : s1.reg (tAux S) = .nil := by simp [s1, Store.put]
    have hCond : (Comparison.equal (rAnchor S) (tAux S)).target s1 = some false := by
      simp [Comparison.target, hAnchPtr, hAuxNil]
    have hRlk : s1.heap.lookup act.r = some act.rRow := by
      change s.heap.lookup act.r = some act.rRow
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some act.r_lookup), act.r_lookup]
    let e0 := emb (Fin.castAdd 1 (smallPort d 0))
    let e1 := emb (Fin.castAdd 1 (smallPort d 1))
    let e2 := emb (Fin.castAdd 1 (smallPort d 2))
    have hNe01 : e0 ≠ e1 := emb.injective.ne (by intro h; have := congrArg Fin.val h; simp [smallPort] at this)
    have hNe02 : e0 ≠ e2 := emb.injective.ne (by intro h; have := congrArg Fin.val h; simp [smallPort] at this)
    have hNe12 : e1 ≠ e2 := emb.injective.ne (by intro h; have := congrArg Fin.val h; simp [smallPort] at this)
    have hS1P1 : s1.reg (pub S 1) = .scalar p.1 := (hS1_pub 1).trans arg.1
    have hS1P2 : s1.reg (pub S 2) = .scalar p.2 := (hS1_pub 2).trans arg.2
    let s2 : GMem S := ((s1.put e0 (.ptr act.a)).put e1 (.scalar p.1)).put e2 (.scalar p.2)
    have evPrep : (queryPrep S emb).exec s1 = some s2 := by
      simp [queryPrep, ops, Script.exec, Atom.exec, Assignment.eval, s2, Store.put,
        hAnchPtr, hRlk, act.hR1, hS1P1, hS1P2, e0, e1, e2, emb, (subEmb_ne_pub S hm _ _).symm]
    have stepPrep := ((queryPrep S emb).sound (pub S 0) evPrep).1
    obtain ⟨aRow, rdA, _, _, _, _, hClosed⟩ := S.header_safe act.hSec
    have hKeptSec : Kept (Barrier.projectN 8 act.secOwn) (Barrier.projectN 8 s2.heap) := by
      change Kept (Barrier.projectN 8 act.secOwn) (Barrier.projectN 8 s.heap)
      intro i r4 rd4
      rw [Barrier.projectN_lookup] at rd4
      obtain ⟨r12, rd12, eq⟩ := Option.map_eq_some_iff.mp rd4
      have hDisRS : (singleRow act.r act.rRow).Disjoint act.secOwn := (disjoint_union_right_iff.mp act.hDisR).1
      have hiSec : i ∈ act.secOwn := Finmap.mem_of_lookup_eq_some rd12
      have hNotR : i ∉ singleRow act.r act.rRow := fun hr => hDisRS i hr hiSec
      have hiOwn : i ∈ owned := by rw [act.hOwn]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hiSec)))
      have hLkS : s.heap.lookup i = some r12 := by
        rw [hheap, Finmap.lookup_union_left hiOwn, act.hOwn, Finmap.lookup_union_right hNotR,
            Finmap.lookup_union_left hiSec, rd12]
      rw [Barrier.projectN_lookup, hLkS]; exact congrArg some eq
    have rdA4 : (Barrier.projectN 8 act.secOwn).lookup act.a = some (Barrier.projectRow 8 aRow) := by
      rw [Barrier.projectN_lookup, rdA]; rfl
    have hG2_0 : (RegisterMap.gather emb s2).reg (Fin.castAdd 1 (smallPort d 0)) = .ptr act.a := by
      simp [RegisterMap.gather, s2, Store.put, e0, e1, e2, hNe01, hNe02]
    have hG2_1 : (RegisterMap.gather emb s2).reg (Fin.castAdd 1 (smallPort d 1)) = .scalar p.1 := by
      simp [RegisterMap.gather, s2, Store.put, e1, e2, hNe12]
    have hG2_2 : (RegisterMap.gather emb s2).reg (Fin.castAdd 1 (smallPort d 2)) = .scalar p.2 := by
      simp [RegisterMap.gather, s2, Store.put, e2]
    obtain ⟨u3, ans, runQ, hu3Heap, hRep3, hAns⟩ :=
      widenDerefQuery_runs 8 P (RegisterMap.gather emb s2) hG2_0 rdA4 hClosed hKeptSec p hG2_1 hG2_2
        time space answer (hCall e secCr hLiveE act aRow rdA)
    have stepQ := RegisterMap.runs (Barrier.widenQuery 8 (derefCode P)) emb s2.reg runQ
    rw [RegisterMap.store_gather] at stepQ
    let s3 : GMem S := RegisterMap.store emb s2.reg u3
    have hS3_e (i : Fin 3) : s3.reg (emb (Fin.castAdd 1 (smallPort d i))) =
        (Store.base (K := 1) u3).reg (smallPort d i) :=
      RegisterMap.inside emb s2.reg u3.reg (Fin.castAdd 1 (smallPort d i))
    have hS3_st (i : Fin 8) : s3.reg (stReg S i) = s.reg (stReg S i) := by
      have h1 := RegisterMap.outside emb s2.reg u3.reg (fun a => subEmb_ne_st S hm a i)
      have h2 : s2.reg (stReg S i) = s1.reg (stReg S i) := by
        simp [s2, Store.put, e0, e1, e2, emb, (subEmb_ne_st S hm _ i).symm]
      exact h1.trans (h2.trans (hS1_st i))
    let s4 : GMem S :=
      ((s3.put (pub S 0) (s3.reg e0)).put (pub S 1) (s3.reg e1)).put (pub S 2) (s3.reg e2)
    have evOut : (queryCopyOut S emb).exec s3 = some s4 := by
      simp [queryCopyOut, ops, Script.exec, Atom.exec, Assignment.eval, s4, Store.put,
        e0, e1, e2, emb, subEmb_ne_pub S hm]
    have stepOut := ((queryCopyOut S emb).sound (pub S 0) evOut).1
    have seqArm := Routine.seq_runs (pub S 0) stepPrep (Routine.seq_runs (pub S 0) stepQ stepOut)
    have br := Routine.branch_runs (P := (assign (.clear (pub S 0)) : GScript S).code (pub S 0)) hCond seqArm
    have whole := Routine.seq_runs (pub S 0) step1 br
    have hReply : PointReply s4 ans := by
      have hp0 : s4.reg (port 0) = (Store.base (K := 1) u3).reg (smallPort d 0) := by
        change s4.reg (pub S 0) = _
        have n01 : pub S 0 ≠ pub S 1 := by intro h; have := congrArg Fin.val h; simp [pub, port] at this
        have n02 : pub S 0 ≠ pub S 2 := by intro h; have := congrArg Fin.val h; simp [pub, port] at this
        simp [s4, Store.put, n01, n02, e0, hS3_e 0]
      have hp1 : s4.reg (port 1) = (Store.base (K := 1) u3).reg (smallPort d 1) := by
        change s4.reg (pub S 1) = _
        have n12 : pub S 1 ≠ pub S 2 := by intro h; have := congrArg Fin.val h; simp [pub, port] at this
        simp [s4, Store.put, n12, e1, hS3_e 1]
      have hp2 : s4.reg (port 2) = (Store.base (K := 1) u3).reg (smallPort d 2) := by
        change s4.reg (pub S 2) = _
        simp [s4, Store.put, e2, hS3_e 2]
      cases ans with
      | none => exact hp0.trans hRep3
      | some q => exact ⟨hp0.trans hRep3.1, hp1.trans hRep3.2.1, hp2.trans hRep3.2.2⟩
    have hS4_st : stVals S s4 = stVals S s := funext fun i => by
      simp [stVals, s4, Store.put, stReg_ne_pub S i, hS3_st i]
    have hcP : (queryPrep S emb).cost = 6 := rfl
    have hcO : (queryCopyOut S emb).cost = 6 := rfl
    have hS3Sz : s3.size = s.size := by change u3.heap.keys.card = s.heap.keys.card; rw [hu3Heap]; rfl
    have hS2Sz : (RegisterMap.gather emb s2).size = s.size := rfl
    refine ⟨s4, ans, _, whole.mono le_rfl ?_, hu3Heap, hS4_st, hReply, hAns, ?_⟩
    · change max s.size (max s1.size (max s1.size (max ((RegisterMap.gather emb s2).size + (space + 1)) s3.size))) ≤ _
      have : s1.size = s.size := rfl
      omega
    · change 1 + 1 + ((queryPrep S emb).cost + 1 + (time + ChartIndex.widthCost d + 2 + 1 + (queryCopyOut S emb).cost) + 1) ≤ _
      omega

private theorem spec_insert (S : PhysSecondary hp X) {B : Finset Point} {cr : ℕ}
    {s : GMem S} {owned frame : Rows 12} {p : Point}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hInv : GlobalInv S B cr ⟨s.extra, owned⟩) (hFresh : p ∉ B) (hInp : Argument s p) :
    ∃ t owned' credit work ans,
      (editInsert S).Runs s t work (gRate S * (1 + B.card) + frame.keys.card) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      GlobalInv S (Insert.insert p B) credit ⟨t.extra, owned'⟩ ∧
      SingleChart.Request.result B cr credit t ans (.edit false p) ∧
      work + credit ≤ cr + gRate S * logBudget B.card := by
  have hRateSpace : 5 * (S.spaceC + 3) + 80 ≤ gRate S := by unfold gRate; omega
  have hExtraInv : GlobalInv S B cr ⟨s.extra, owned⟩ := hInv
  have hP1 : s.reg (pub S 1) = .scalar p.1 := hInp.1
  have hP2 : s.reg (pub S 2) = .scalar p.2 := hInp.2
  let s1 : GMem S := ((s.put (tX S) (.scalar p.1)).put (tY S) (.scalar p.2)).put (tAux S) .nil
  have hTmpNe (i j : Fin 8) (h : i ≠ j) : tmpReg S i ≠ tmpReg S j := fun eq => h (tmpReg_inj S eq)
  have ev1 : (editInsertPrep S).exec s = some s1 := by
    simp [editInsertPrep, ops, Script.exec, Atom.exec, Assignment.eval, s1, Store.put,
      hP1, hP2, (tmpReg_ne_pub S _ _).symm]
  have step1 := ((editInsertPrep S).sound (pub S 0) ev1).1
  have hS1_st (i : Fin 8) : s1.reg (stReg S i) = s.reg (stReg S i) := by
    simp [s1, Store.put, (tmpReg_ne_st S _ i).symm]
  have hS1X : s1.reg (tX S) = .scalar p.1 := by simp [s1, Store.put, hTmpNe]
  have hS1Y : s1.reg (tY S) = .scalar p.2 := by simp [s1, Store.put, hTmpNe]
  have hS1Aux : s1.reg (tAux S) = .nil := by simp [s1, Store.put]
  have hReady : ∃ (s2 : GMem S) (e : Rebuild.Epoch) (owned2 : Rows 12) (secCr2 workInit : ℕ),
      (editInsertInitBranch S).Runs s1 s2 workInit (S.spaceC + 1 + s.size) ∧
      s2.heap = owned2 ∪ frame ∧ owned2.Disjoint frame ∧
      e.live = B.card ∧
      s2.reg (rLive S) = .scalar e.live ∧
      cr = secCr2 + gSavings S * e.potential ∧
      Nonempty (ActiveState S s2.heap B e.history (stVals S s2) owned2 secCr2) ∧
      s2.reg (tX S) = .scalar p.1 ∧ s2.reg (tY S) = .scalar p.2 ∧
      workInit ≤ S.rate + 25 := by
    by_cases hB : B = ∅
    · subst hB
      simp only [GlobalInv, ite_true] at hInv
      obtain ⟨hOwnE, hCrE, hNilSt⟩ := hInv
      have hAnchNil : s1.reg (rAnchor S) = .nil := (hS1_st 0).trans (hNilSt 0)
      have hCond : (Comparison.equal (rAnchor S) (tAux S)).target s1 = some true := by
        simp [Comparison.target, hAnchNil, hS1Aux]
      have hS1HeapF : s1.heap = frame := by change s.heap = frame; rw [hheap, hOwnE]; simp
      obtain ⟨s2a, newOwn, workI, runI, hS2aHeap, hDisNew, ⟨actI⟩, _, hS2aTmp, _, hWorkI⟩ :=
        initFresh_runs S s1 hS1HeapF
      let s2 : GMem S := s2a.put (rLive S) (.scalar 0)
      have evZero : (assign (.constant 0 (rLive S)) : GScript S).exec s2a = some s2 := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, s2, Store.put]
      have stepZero := ((assign (.constant 0 (rLive S)) : GScript S).sound (pub S 0) evZero).1
      have br := Routine.branch_runs (Q := .skip _ _) hCond (Routine.seq_runs (pub S 0) runI stepZero)
      let e0 : Rebuild.Epoch := ⟨0, 0, le_rfl, le_rfl⟩
      have hAct2 : ActiveState S s2.heap ∅ 0 (stVals S s2) newOwn 0 := by
        have hSt : ∀ i : Fin 8, i ≠ 1 → s2.reg (stReg S i) = s2a.reg (stReg S i) := fun i hi =>
          Function.update_of_ne (fun eq => hi (stReg_inj S eq)) ..
        exact ⟨actI.r, actI.a, actI.rRow, actI.st, actI.secOwn, actI.regOwn, actI.rs,
          actI.hOwn, actI.hDisR, actI.hDisSR, actI.hR1, actI.hR2, actI.hSec, actI.hPts,
          actI.hHist, actI.hCr,
          by simpa [hSt 3 (by decide), hSt 4 (by decide), hSt 5 (by decide),
               hSt 6 (by decide), hSt 7 (by decide)] using actI.hReg,
          (hSt 0 (by decide)).trans actI.hReg0, (hSt 2 (by decide)).trans actI.hReg2⟩
      have hSzF : frame.keys.card = s.size := by simp [Store.size, hheap, hOwnE]
      have hS2aSz : s2a.size ≤ S.spaceC + 1 + s.size := by
        have := runI.output_size; omega
      refine ⟨s2, e0, newOwn, 0, _, br.mono le_rfl ?_, hS2aHeap, hDisNew, rfl,
        by simp [s2, Store.put, e0], by simp [hCrE, e0, Rebuild.Epoch.potential],
        ⟨hAct2⟩, (Function.update_of_ne (tmpReg_ne_st S 1 1) ..).trans ((hS2aTmp 1).trans hS1X),
        (Function.update_of_ne (tmpReg_ne_st S 2 1) ..).trans ((hS2aTmp 2).trans hS1Y),
        by simp [assign, Script.cost]; omega⟩
      have : s1.size = s.size := rfl; omega
    · simp only [GlobalInv, ite_false, hB] at hInv
      obtain ⟨e, secCr, hLive, hReg1, hCrEq, ⟨act⟩⟩ := hInv
      have hAnchPtr : s1.reg (rAnchor S) = .ptr act.r := (hS1_st 0).trans act.hReg0
      have hCond : (Comparison.equal (rAnchor S) (tAux S)).target s1 = some false := by
        simp [Comparison.target, hAnchPtr, hS1Aux]
      have br := Routine.branch_runs
        (P := .seq (pub S 0) (initFresh S) ((assign (.constant 0 (rLive S))).code (pub S 0)))
        hCond (Routine.skip_runs s1)
      have hAct1 : ActiveState S s1.heap B e.history (stVals S s1) owned secCr := by
        have hst : stVals S s1 = stVals S s := funext hS1_st
        rw [hst]; exact hheap ▸ act.of_union
      refine ⟨s1, e, owned, secCr, 1, br.mono le_rfl (by have : s1.size = s.size := rfl; omega),
        hheap, hdis, hLive, (hS1_st 1).trans hReg1, hCrEq, ⟨hAct1⟩, hS1X, hS1Y, by omega⟩
  obtain ⟨s2, e, owned2, secCr2, workInit, stepInit, hS2Heap, hDis2, hLiveE, hS2Live, hCrEq,
      ⟨act2⟩, hS2X, hS2Y, hWorkInit⟩ := hReady
  obtain ⟨s3, owned3, secCr3, workIns, stepIns, hS3Heap, hDis3, ⟨act3⟩, _, hS3Live, _, _, hPaidIns⟩ :=
    insertOne_runs S s2 hS2Heap hDis2 act2 hFresh hS2X hS2Y
  let s4 : GMem S := (s3.put (tAux S) (.scalar 1)).put (rLive S) (.scalar ((e.live + 1 : ℕ) : ℝ))
  have evInc : (editInsertIncLive S).exec s3 = some s4 := by
    simp [editInsertIncLive, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval,
      s4, Store.put, hS3Live, hS2Live, (tmpReg_ne_st S 0 1).symm, Nat.cast_add, Nat.cast_one]
  have stepInc := ((editInsertIncLive S).sound (pub S 0) evInc).1
  have whole := Routine.seq_runs (pub S 0) step1
    (Routine.seq_runs (pub S 0) stepInit (Routine.seq_runs (pub S 0) stepIns stepInc))
  have hCardIns : (Insert.insert p B).card = e.live + 1 := by
    rw [Finset.card_insert_of_notMem hFresh, hLiveE]
  have hS4St (i : Fin 8) (hi : i ≠ 1) : s4.reg (stReg S i) = s3.reg (stReg S i) := by
    dsimp only [s4, Store.put]
    rw [Function.update_of_ne (fun eq => hi (stReg_inj S eq)),
        Function.update_of_ne (tmpReg_ne_st S 0 i).symm]
  have hAct4 : ActiveState S owned3 (Insert.insert p B) e.insert.history (stVals S s4) owned3 secCr3 := by
    have act3' := act3.to_owned
    exact ⟨act3'.r, act3'.a, act3'.rRow, act3'.st, act3'.secOwn, act3'.regOwn, act3'.rs,
      act3'.hOwn, act3'.hDisR, act3'.hDisSR, act3'.hR1, act3'.hR2, act3'.hSec, act3'.hPts,
      act3'.hHist, act3'.hCr,
      by simpa [Rebuild.Epoch.insert, hS4St 3 (by decide), hS4St 4 (by decide), hS4St 5 (by decide),
           hS4St 6 (by decide), hS4St 7 (by decide)] using act3'.hReg,
      (hS4St 0 (by decide)).trans act3'.hReg0, (hS4St 2 (by decide)).trans act3'.hReg2⟩
  have hInv4 : GlobalInv S (Insert.insert p B) (secCr3 + gSavings S * e.insert.potential) ⟨s4.extra, owned3⟩ := by
    have hne : Insert.insert p B ≠ ∅ := Finset.insert_ne_empty p B
    simp only [GlobalInv, ite_false, hne]
    exact ⟨e.insert, secCr3, hCardIns.symm, by change s4.reg (rLive S) = _; simp [s4, Store.put, Rebuild.Epoch.insert],
      rfl, ⟨hAct4⟩⟩
  have hDens := e.density
  have hLogH : logBudget (e.history + 1) ≤ 2 * logBudget e.live := by
    have h1 := Rebuild.logBudget_twice (n := e.live) (m := e.history + 1) (by omega)
    have h2 : 1 ≤ logBudget e.live := Nat.le_add_right 1 _
    omega
  have hPot := Nat.mul_le_mul_left (gSavings S) (Rebuild.insert_credit e)
  have hPosL : 1 ≤ logBudget e.live := Nat.le_add_right 1 _
  have hGM := Nat.mul_le_mul_right (1 + B.card) hRateSpace
  have hPeak1 : S.spaceC + 1 + s.size ≤ gRate S * (1 + B.card) + frame.keys.card := by
    have h1 : s.size ≤ owned.keys.card + frame.keys.card := by
      unfold Store.size; rw [hheap]; exact union_card_le ..
    have hOwnLe : owned.keys.card ≤ (2 * S.spaceC + 7) * (1 + B.card) := by
      by_cases hB : B = ∅
      · subst hB; simp only [GlobalInv, ite_true] at hExtraInv; simp [hExtraInv.1]
      · simp only [GlobalInv, ite_false, hB] at hExtraInv
        obtain ⟨e', _, hL', _, _, ⟨act'⟩⟩ := hExtraInv
        have hc := act'.card_le; have hd := e'.density; rw [hL'] at hd; nlinarith
    nlinarith
  have hPeak2 : (S.spaceC + 3) * (1 + e.history + 1) + 4 + frame.keys.card ≤
      gRate S * (1 + B.card) + frame.keys.card := by
    rw [← hLiveE] at hGM ⊢; nlinarith
  have hS3Sz : s3.size ≤ gRate S * (1 + B.card) + frame.keys.card :=
    stepIns.output_size.trans hPeak2
  refine ⟨s4, owned3, secCr3 + gSavings S * e.insert.potential, _, none,
    whole.mono le_rfl ?_, hS3Heap, hDis3, hInv4, trivial, ?_⟩
  · omega
  · have hc1 : (editInsertPrep S).cost = 6 := rfl
    have hc4 : (editInsertIncLive S).cost = 4 := rfl
    change (editInsertPrep S).cost + 1 + (workInit + 1 + (workIns + 1 + (editInsertIncLive S).cost)) +
      (secCr3 + gSavings S * e.insert.potential) ≤ cr + gRate S * logBudget B.card
    rw [hCrEq, ← hLiveE]
    have hMulI := Nat.mul_le_mul_left (insertOneC S) hLogH
    have hMulS := Nat.mul_le_mul_left (gSavings S) (show logBudget e.live + 1 ≤ 2 * logBudget e.live by omega)
    have hMulA := Nat.mul_le_mul_left (gAllowance S) hPosL
    have hGR : 2 * insertOneC S + 2 * gSavings S + gAllowance S + 40 ≤ gRate S := by unfold gRate; omega
    have hGRL := Nat.mul_le_mul_right (logBudget e.live) hGR
    unfold gAllowance at *
    nlinarith only [hWorkInit, hPaidIns, hPot, hMulI, hMulS, hMulA, hGRL, hc1, hc4, hPosL]

private theorem spec_delete_rebuild (S : PhysSecondary hp X) {B : Finset Point} {p : Point}
    {e : Rebuild.Epoch} {secCr2 : ℕ} {s2 s4 : GMem S} {owned2 frame : Rows 12}
    (hS2Heap : s2.heap = owned2 ∪ frame) (hDis2 : owned2.Disjoint frame)
    (act2 : ActiveState S s2.heap (B.erase p) e.history (stVals S s2) owned2 secCr2)
    (hLiveE : e.live = B.card) (hMem : p ∈ B) (hDue : e.rebuildDue)
    (hS4HeapEq : s4.heap = s2.heap)
    (hS4_st : ∀ i : Fin 8, s4.reg (stReg S i) = s2.reg (stReg S i))
    (hS4Live : s4.reg (rLive S) = .scalar (B.erase p).card)
    (hS4Zero : s4.reg (tZero S) = .scalar 0)
    (hmPos : 0 < (B.erase p).card) :
    ∃ s8 newOwnF secCrF workReb,
      (rebuildToFresh S).Runs s4 s8 workReb (gRate S * (1 + B.card) + frame.keys.card) ∧
      s8.heap = newOwnF ∪ frame ∧ newOwnF.Disjoint frame ∧
      GlobalInv S (B.erase p) (secCrF + gSavings S * e.delete.potential) ⟨s8.extra, newOwnF⟩ ∧
      workReb + secCrF ≤ gAllowance S + gSavings S * e.rebuildCost := by
  let m := (B.erase p).card
  have hRateSpace : 5 * (S.spaceC + 3) + 80 ≤ gRate S := by unfold gRate; omega
  have hGM := Nat.mul_le_mul_right (1 + B.card) hRateSpace
  have hDens := e.density
  have hmEq : m = e.live - 1 := (Finset.card_erase_of_mem hMem).trans (congrArg (· - 1) hLiveE.symm)
  have hEraseNe : B.erase p ≠ ∅ := Finset.card_pos.mp hmPos |>.ne_empty
  have hTmpNe (i j : Fin 8) (h : i ≠ j) : tmpReg S i ≠ tmpReg S j := fun eq => h (tmpReg_inj S eq)
  let s5 : GMem S :=
    (((s4.put (tOldAnchor S) (s4.reg (rAnchor S))).put (tOldAll S) (s4.reg (rAllHead S))).put
      (tCur S) (s4.reg (rLiveHead S))).put (tRem S) (s4.reg (rLive S))
  have ev5 : (saveOldForRebuild S).exec s4 = some s5 := by
    simp [saveOldForRebuild, ops, Script.exec, Atom.exec, Assignment.eval, s5, Store.put,
      (tmpReg_ne_st S _ _).symm]
  have step5 := ((saveOldForRebuild S).sound (pub S 0) ev5).1
  have hS5OldA : s5.reg (tOldAnchor S) = stVals S s2 0 := by
    simp [s5, Store.put, hTmpNe, hS4_st 0]
  have hS5OldAll : s5.reg (tOldAll S) = stVals S s2 7 := by
    simp [s5, Store.put, hTmpNe, hS4_st 7]
  have hS5Cur : s5.reg (tCur S) = stVals S s2 6 := by
    simp [s5, Store.put, hTmpNe, hS4_st 6]
  have hS5Rem : s5.reg (tRem S) = .scalar m := by
    simp [s5, Store.put, hS4Live, m]
  have hS5Zero : s5.reg (tZero S) = .scalar 0 := by
    simp [s5, Store.put, hTmpNe, hS4Zero]
  have hS5Live : s5.reg (rLive S) = .scalar m := by
    simp [s5, Store.put, (tmpReg_ne_st S _ _).symm, hS4Live, m]
  have hS5HeapEq : s5.heap = s2.heap := hS4HeapEq
  obtain ⟨s6, newOwn0, workInit, stepInit, hS6Heap, hDisNew0, ⟨act6⟩, hS6Live, hS6Tmp, _, hWorkInit⟩ :=
    initFresh_runs S s5 (frame := s5.heap) rfl
  obtain ⟨ps, hEntReg, hPsNd, hPsPts⟩ := act2.hReg.entries12
  have hPsLen : ps.length = m := by
    change ps.length = (B.erase p).card
    rw [← hPsPts, List.toFinset_card_of_nodup hPsNd]
  have hEntRest : Entries12 s5.heap (s6.reg (tCur S)) ps := by
    rw [hS6Tmp 5, hS5Cur]
    refine hEntReg.mono fun i row rd => ?_
    rw [hS5HeapEq]
    have hDisR : (singleRow act2.r act2.rRow).Disjoint act2.regOwn :=
      (disjoint_union_right_iff.mp act2.hDisR).2
    have hiReg : i ∈ act2.regOwn := Finmap.mem_of_lookup_eq_some rd
    have hiOwn2 : i ∈ owned2 := by
      rw [act2.hOwn]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hiReg)))
    rw [hS2Heap, Finmap.lookup_union_left hiOwn2, act2.hOwn,
      Finmap.lookup_union_right (fun h => hDisR i h hiReg),
      Finmap.lookup_union_right (fun h => act2.hDisSR i h hiReg), rd]
  obtain ⟨s7, newOwnF, secCrF, workLoop, stepLoop, hS7Heap, hDisNewF, ⟨act7⟩,
      hS7Live, hS7OldA, hS7OldAll, _, hPaidLoop⟩ :=
    rebuildLoop_runs S ps m s6 hS6Heap hDisNew0 act6 hEntRest
      ((hS6Tmp 6).trans (hPsLen.symm ▸ hS5Rem)) ((hS6Tmp 7).trans hS5Zero)
      (fun _ _ => Finset.notMem_empty _) hPsNd (by simp [hPsLen])
  rw [Finset.empty_union, hPsPts] at act7
  have hDisOwn2New : owned2.Disjoint newOwnF := by
    intro i h1 h2
    exact hDisNewF i h2 (by rw [hS5HeapEq, hS2Heap]; exact Finmap.mem_union.mpr (.inl h1))
  have hDisNewFrame : newOwnF.Disjoint frame := by
    intro i h1 h2
    exact hDisNewF i h1 (by rw [hS5HeapEq, hS2Heap]; exact Finmap.mem_union.mpr (.inr h2))
  have hS7HeapDisp : s7.heap = owned2 ∪ (newOwnF ∪ frame) := by
    rw [hS7Heap, hS5HeapEq, hS2Heap,
      ← union_assoc_rows newOwnF owned2 frame, union_comm_disjoint hDisOwn2New.symm,
      union_assoc_rows]
  have hDisOldRest : owned2.Disjoint (newOwnF ∪ frame) :=
    disjoint_union_right_iff.mpr ⟨hDisOwn2New, hDis2⟩
  have hAct2Refr : ActiveState S s7.heap (B.erase p) e.history (stVals S s2) owned2 secCr2 :=
    hS7HeapDisp ▸ act2.of_union
  obtain ⟨s8, workDisp, stepDisp, hS8Heap, hS8St, _, hWorkDisp⟩ :=
    disposeOld_runs S s7 hS7HeapDisp hDisOldRest hAct2Refr
      (hS7OldA.trans ((hS6Tmp 3).trans hS5OldA))
      (hS7OldAll.trans ((hS6Tmp 4).trans hS5OldAll))
  have stepReb := Routine.seq_runs (pub S 0) step5
    (Routine.seq_runs (pub S 0) stepInit (Routine.seq_runs (pub S 0) stepLoop stepDisp))
  have hDelEp : e.delete = ⟨m, m, le_rfl, by omega⟩ := by
    simp only [Rebuild.Epoch.delete, dite_eq_left hDue, hmEq]
  have hAct8 : ActiveState S newOwnF (B.erase p) e.delete.history (stVals S s8) newOwnF secCrF := by
    have hst : stVals S s8 = stVals S s7 := funext hS8St
    rw [hst, hDelEp]; exact act7.to_owned
  have hInv8 : GlobalInv S (B.erase p) (secCrF + gSavings S * e.delete.potential) ⟨s8.extra, newOwnF⟩ := by
    simp only [GlobalInv, ite_false, hEraseNe]
    exact ⟨e.delete, secCrF, by rw [hDelEp],
      by change s8.reg (rLive S) = _; rw [hS8St 1, hS7Live, hS6Live, hS5Live, hDelEp],
      rfl, ⟨hAct8⟩⟩
  have hS5Card : s5.heap.keys.card ≤ (S.spaceC + 3) * (1 + e.history) + 1 + frame.keys.card := by
    rw [hS5HeapEq, hS2Heap]
    have h1 := union_card_le owned2 frame
    have h2 := act2.card_le
    nlinarith
  have hPkLoop : (S.spaceC + 3) * (1 + m + 1) + 4 + s5.heap.keys.card ≤
      gRate S * (1 + B.card) + frame.keys.card := by
    have h1 : m ≤ B.card := Finset.card_erase_le
    rw [← hLiveE] at h1 hGM ⊢
    nlinarith
  have hInitLeLoop : S.spaceC + 1 ≤ (S.spaceC + 3) * (1 + m + 1) + 4 := by nlinarith
  have hS6Sz : s6.size ≤ gRate S * (1 + B.card) + frame.keys.card :=
    stepInit.output_size.trans (by omega)
  have hS7Sz : s7.size ≤ gRate S * (1 + B.card) + frame.keys.card :=
    stepLoop.output_size.trans hPkLoop
  refine ⟨s8, newOwnF, secCrF, _, stepReb.mono le_rfl ?_, hS8Heap, hDisNewFrame, hInv8, ?_⟩
  · have hS4Sz : s4.size = s5.heap.keys.card := by unfold Store.size; rw [hS5HeapEq, hS4HeapEq]
    omega
  · have hc5 : (saveOldForRebuild S).cost = 8 := rfl
    have hHistM : e.history ≤ 2 * m + 2 := by omega
    have hMLog : m ≤ m * logBudget m := Nat.le_mul_of_pos_right _ (Nat.le_add_right 1 _)
    have hRebCost : e.rebuildCost = m * logBudget m := by
      simp only [Rebuild.Epoch.rebuildCost, ite_eq_left hDue, hmEq]
    have hDispSplit : workDisp ≤ 4 * S.clearC * (1 + S.spaceC) + 60 +
        (2 * S.clearC * S.spaceC + 24) * (m * logBudget m) := by
      have h1 : 1 + S.spaceC * (1 + e.history) ≤ 4 * (1 + S.spaceC) + 2 * S.spaceC * m := by nlinarith
      have h2 := Nat.mul_le_mul_left S.clearC h1
      have h3 : 2 * S.clearC * S.spaceC * m ≤ 2 * S.clearC * S.spaceC * (m * logBudget m) :=
        Nat.mul_le_mul_left _ hMLog
      have h4 : 24 * m ≤ 24 * (m * logBudget m) := Nat.mul_le_mul_left 24 hMLog
      nlinarith only [hWorkDisp, h2, h3, h4, hHistM]
    have hLoopSplit : workLoop + secCrF ≤ (insertOneC S + 20) * (m * logBudget m) + 1 := by
      rw [hPsLen] at hPaidLoop
      have h1 : m * 20 ≤ 20 * (m * logBudget m) := by
        have := Nat.mul_le_mul_left 20 hMLog; omega
      nlinarith only [hPaidLoop, h1]
    rw [hRebCost]
    change (saveOldForRebuild S).cost + 1 + (workInit + 1 + (workLoop + 1 + workDisp)) + secCrF ≤ _
    unfold gAllowance gSavings
    nlinarith only [hWorkInit, hDispSplit, hLoopSplit, hc5]

private theorem spec_delete_clear (S : PhysSecondary hp X) {B : Finset Point} {p : Point}
    {e : Rebuild.Epoch} {secCr2 : ℕ} {s2 s4 : GMem S} {owned2 frame : Rows 12}
    (hS2Heap : s2.heap = owned2 ∪ frame) (hDis2 : owned2.Disjoint frame)
    (act2 : ActiveState S s2.heap (B.erase p) e.history (stVals S s2) owned2 secCr2)
    (hLiveE : e.live = B.card) (hMem : p ∈ B) (hm0 : (B.erase p).card = 0)
    (hS4HeapEq : s4.heap = s2.heap)
    (hS4_st : ∀ i : Fin 8, s4.reg (stReg S i) = s2.reg (stReg S i)) :
    ∃ s7 workClr,
      (clearToEmpty S).Runs s4 s7 workClr s2.size ∧
      s7.heap = ∅ ∪ frame ∧
      GlobalInv S (B.erase p) 0 ⟨s7.extra, ∅⟩ ∧
      workClr ≤ 4 * S.clearC * (1 + S.spaceC) + 75 := by
  have hEraseEmpty : B.erase p = ∅ := Finset.card_eq_zero.mp hm0
  have hDens := e.density
  have hmEq : (B.erase p).card = e.live - 1 := (Finset.card_erase_of_mem hMem).trans (congrArg (· - 1) hLiveE.symm)
  have hHistSmall : e.history ≤ 2 := by omega
  have hTmpNe (i j : Fin 8) (h : i ≠ j) : tmpReg S i ≠ tmpReg S j := fun eq => h (tmpReg_inj S eq)
  let s5 : GMem S := (s4.put (tOldAnchor S) (s4.reg (rAnchor S))).put (tOldAll S) (s4.reg (rAllHead S))
  have ev5 : (saveOldForClear S).exec s4 = some s5 := by
    simp [saveOldForClear, ops, Script.exec, Atom.exec, Assignment.eval, s5, Store.put,
      (tmpReg_ne_st S _ _).symm]
  have step5 := ((saveOldForClear S).sound (pub S 0) ev5).1
  have hS5OldA : s5.reg (tOldAnchor S) = stVals S s2 0 := by
    simp [s5, Store.put, hTmpNe, hS4_st 0]
  have hS5OldAll : s5.reg (tOldAll S) = stVals S s2 7 := by
    simp [s5, Store.put, hS4_st 7]
  have hS5Heap : s5.heap = owned2 ∪ frame := by change s4.heap = _; rw [hS4HeapEq, hS2Heap]
  have hAct5 : ActiveState S s5.heap (B.erase p) e.history (stVals S s2) owned2 secCr2 := by
    have hEq : s5.heap = s2.heap := hS4HeapEq
    exact hEq ▸ act2
  obtain ⟨s6, workDisp, stepDisp, hS6Heap, _, _, hWorkDisp⟩ :=
    disposeOld_runs S s5 hS5Heap hDis2 hAct5 hS5OldA hS5OldAll
  let s7 : GMem S :=
    ((((((((s6.put (stReg S 0) .nil).put (stReg S 1) .nil).put (stReg S 2) .nil).put
      (stReg S 3) .nil).put (stReg S 4) .nil).put (stReg S 5) .nil).put
      (stReg S 6) .nil).put (stReg S 7) .nil)
  have ev7 : (clearAllSt S).exec s6 = some s7 := by
    simp [clearAllSt, ops, Script.exec, Atom.exec, Assignment.eval, s7, Store.put]
  have step7 := ((clearAllSt S).sound (pub S 0) ev7).1
  have stepClear := Routine.seq_runs (pub S 0) step5 (Routine.seq_runs (pub S 0) stepDisp step7)
  have hNil7 : ∀ i : Fin 8, s7.extra (stPriv S i) = .nil := fun i => by
    change s7.reg (stReg S i) = .nil
    have hStNe (a b : Fin 8) (h : a ≠ b) : stReg S a ≠ stReg S b := fun eq => h (stReg_inj S eq)
    fin_cases i <;> simp [s7, Store.put, hStNe]
  have hInv7 : GlobalInv S (B.erase p) 0 ⟨s7.extra, ∅⟩ := by
    rw [hEraseEmpty]; simp [GlobalInv, hNil7]
  have hS4Sz : s4.size = s2.size := by unfold Store.size; rw [hS4HeapEq]
  have hS5Sz : s5.size = s2.size := hS4Sz
  have hS6Sz : s6.size ≤ s2.size := hS5Sz ▸ stepDisp.output_size
  have hS7Heap : s7.heap = ∅ ∪ frame := by change s6.heap = _; simpa using hS6Heap
  refine ⟨s7, _, stepClear.mono le_rfl (by omega), hS7Heap, hInv7, ?_⟩
  have hc5 : (saveOldForClear S).cost = 4 := rfl
  have hc7 : (clearAllSt S).cost = 16 := rfl
  have h1 : 1 + S.spaceC * (1 + e.history) ≤ 4 * (1 + S.spaceC) := by nlinarith
  have h2 := Nat.mul_le_mul_left S.clearC h1
  change (saveOldForClear S).cost + 1 + (workDisp + 1 + (clearAllSt S).cost) ≤ _
  nlinarith

private theorem spec_delete (S : PhysSecondary hp X) {B : Finset Point} {cr : ℕ}
    {s : GMem S} {owned frame : Rows 12} {p : Point}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hInv : GlobalInv S B cr ⟨s.extra, owned⟩) (hMem : p ∈ B) (hInp : Argument s p) :
    ∃ t owned' credit work ans,
      (editDelete S).Runs s t work (gRate S * (1 + B.card) + frame.keys.card) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      GlobalInv S (B.erase p) credit ⟨t.extra, owned'⟩ ∧
      SingleChart.Request.result B cr credit t ans (.edit true p) ∧
      work + credit ≤ cr + gRate S * logBudget B.card := by
  have hRateSpace : 5 * (S.spaceC + 3) + 80 ≤ gRate S := by unfold gRate; omega
  have hBne : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨p, hMem⟩
  simp only [GlobalInv, ite_false, hBne] at hInv
  obtain ⟨e, secCr, hLiveE, hReg1, hCrEq, ⟨act0⟩⟩ := hInv
  have hPosE : 0 < e.live := hLiveE ▸ Finset.card_pos.mpr ⟨p, hMem⟩
  have hP1 : s.reg (pub S 1) = .scalar p.1 := hInp.1
  have hP2 : s.reg (pub S 2) = .scalar p.2 := hInp.2
  let s1 : GMem S := (s.put (tX S) (.scalar p.1)).put (tY S) (.scalar p.2)
  have hTmpNe (i j : Fin 8) (h : i ≠ j) : tmpReg S i ≠ tmpReg S j := fun eq => h (tmpReg_inj S eq)
  have ev1 : (editDeletePrep S).exec s = some s1 := by
    simp [editDeletePrep, ops, Script.exec, Atom.exec, Assignment.eval, s1, Store.put,
      hP1, hP2, (tmpReg_ne_pub S _ _).symm]
  have step1 := ((editDeletePrep S).sound (pub S 0) ev1).1
  have hS1_st (i : Fin 8) : s1.reg (stReg S i) = s.reg (stReg S i) := by
    simp [s1, Store.put, (tmpReg_ne_st S _ i).symm]
  have hAct1 : ActiveState S s1.heap B e.history (stVals S s1) owned secCr := by
    have hst : stVals S s1 = stVals S s := funext hS1_st
    rw [hst]; exact hheap ▸ act0.of_union
  have hS1Live : s1.reg (rLive S) = .scalar B.card := (hS1_st 1).trans (hLiveE ▸ hReg1)
  have hS1X : s1.reg (tX S) = .scalar p.1 := by simp [s1, Store.put, hTmpNe]
  have hS1Y : s1.reg (tY S) = .scalar p.2 := by simp [s1, Store.put]
  obtain ⟨s2, owned2, secCr2, workDel, stepDel, hS2Heap, hDis2, ⟨act2⟩, hS2Live, hPaidDel⟩ :=
    deleteOne_runs S s1 hheap hdis hAct1 hS1Live hMem hS1X hS1Y
  let m := (B.erase p).card
  have hmEq : m = e.live - 1 := (Finset.card_erase_of_mem hMem).trans (congrArg (· - 1) hLiveE.symm)
  let s3 : GMem S := s2.put (tAux S) (.scalar ((2 * m : ℕ) : ℝ))
  have ev3 : (assign (.arithmetic .add (rLive S) (rLive S) (tAux S)) : GScript S).exec s2 = some s3 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval,
      s3, Store.put, hS2Live, m, two_mul]
  have step3 := ((assign (.arithmetic .add (rLive S) (rLive S) (tAux S)) : GScript S).sound (pub S 0) ev3).1
  have hS3_st (i : Fin 8) : s3.reg (stReg S i) = s2.reg (stReg S i) :=
    Function.update_of_ne (tmpReg_ne_st S 0 i).symm ..
  have hS3Hist : s3.reg (rHist S) = .scalar e.history := (hS3_st 2).trans act2.hReg2
  have hS3Aux : s3.reg (tAux S) = .scalar ((2 * m : ℕ) : ℝ) := by simp [s3, Store.put]
  have hTest3 : (Comparison.less (rHist S) (tAux S)).target s3 = some (decide (e.history < 2 * m)) := by
    simp only [Comparison.target, hS3Hist, hS3Aux, Nat.cast_lt]; rfl
  have hDens := e.density
  have hGM := Nat.mul_le_mul_right (1 + B.card) hRateSpace
  have hPeakDel : (S.spaceC + 3) * (1 + e.history) + 1 + frame.keys.card ≤
      gRate S * (1 + B.card) + frame.keys.card := by
    rw [← hLiveE] at hGM ⊢; nlinarith
  have hS2Sz : s2.size ≤ (S.spaceC + 3) * (1 + e.history) + 1 + frame.keys.card := stepDel.output_size
  have hS0Sz : s.size ≤ (S.spaceC + 3) * (1 + e.history) + 1 + frame.keys.card := by
    have h1 : s.size ≤ owned.keys.card + frame.keys.card := by
      unfold Store.size; rw [hheap]; exact union_card_le ..
    have h2 := act0.card_le; nlinarith
  have hLogH : logBudget (e.history + 1) ≤ 2 * logBudget e.live := by
    have h1 := Rebuild.logBudget_twice (n := e.live) (m := e.history + 1) (by omega)
    have h2 : 1 ≤ logBudget e.live := Nat.le_add_right 1 _
    omega
  have hPosL : 1 ≤ logBudget e.live := Nat.le_add_right 1 _
  have hc1 : (editDeletePrep S).cost = 4 := rfl
  by_cases hDue : e.rebuildDue
  · have hLow : 2 * m ≤ e.history := by rw [hmEq]; exact hDue
    have hNo : (Comparison.less (rHist S) (tAux S)).target s3 = some false := by
      simpa only [decide_eq_false (not_lt.mpr hLow)] using hTest3
    let s4 : GMem S := s3.put (tZero S) (.scalar 0)
    have ev4 : (assign (.constant 0 (tZero S)) : GScript S).exec s3 = some s4 := by
      simp [assign, Script.exec, Atom.exec, Assignment.eval, s4, Store.put]
    have step4 := ((assign (.constant 0 (tZero S)) : GScript S).sound (pub S 0) ev4).1
    have hS4_st (i : Fin 8) : s4.reg (stReg S i) = s2.reg (stReg S i) :=
      (Function.update_of_ne (tmpReg_ne_st S 7 i).symm ..).trans (hS3_st i)
    have hS4Live : s4.reg (rLive S) = .scalar m := (hS4_st 1).trans hS2Live
    have hS4Zero : s4.reg (tZero S) = .scalar 0 := by simp [s4, Store.put]
    by_cases hm0 : m = 0
    · have hEq0 : (Comparison.equal (rLive S) (tZero S)).target s4 = some true := by
        simp [Comparison.target, hS4Live, hm0, hS4Zero]
      obtain ⟨s7, workClr, stepClear, hS7Heap, hInv7, hClrPaid⟩ :=
        spec_delete_clear S (s4 := s4) hS2Heap hDis2 act2 hLiveE hMem hm0 rfl hS4_st
      have stepRC := Routine.seq_runs (pub S 0) step4 (Routine.branch_runs (Q := rebuildToFresh S) hEq0 stepClear)
      have whole := Routine.seq_runs (pub S 0) step1
        (Routine.seq_runs (pub S 0) stepDel
          (Routine.seq_runs (pub S 0) step3 (Routine.branch_runs (P := .skip _ _) hNo stepRC)))
      refine ⟨s7, ∅, 0, _, none, whole.mono le_rfl ?_, hS7Heap, Finmap.disjoint_empty _, hInv7, trivial, ?_⟩
      · have : s3.size = s2.size := rfl
        have : s4.size = s2.size := rfl
        omega
      · have hDelLe := Nat.mul_le_mul_left (deleteOneC S) hLogH
        have hAllLe := Nat.mul_le_mul_left (gAllowance S) hPosL
        have hGR : 2 * deleteOneC S + gAllowance S + 80 ≤ gRate S := by unfold gRate; omega
        have hGRL := Nat.mul_le_mul_right (logBudget e.live) hGR
        change (editDeletePrep S).cost + 1 + (workDel + 1 + (1 + 1 + (1 + 1 + (workClr + 1) + 1))) + 0 ≤ _
        rw [hCrEq, ← hLiveE]
        unfold gAllowance at *
        nlinarith only [hPaidDel, hClrPaid, hDelLe, hAllLe, hGRL, hc1, hPosL]
    · have hmPos : 0 < m := Nat.pos_of_ne_zero hm0
      have hNe0 : (Comparison.equal (rLive S) (tZero S)).target s4 = some false := by
        simp [Comparison.target, hS4Live, hm0, hS4Zero]
      obtain ⟨s8, newOwnF, secCrF, workReb, stepReb, hS8Heap, hDisNewFrame, hInv8, hRebPaid⟩ :=
        spec_delete_rebuild S (s4 := s4) hS2Heap hDis2 act2 hLiveE hMem hDue rfl hS4_st hS4Live hS4Zero hmPos
      have stepRC := Routine.seq_runs (pub S 0) step4 (Routine.branch_runs (P := clearToEmpty S) hNe0 stepReb)
      have whole := Routine.seq_runs (pub S 0) step1
        (Routine.seq_runs (pub S 0) stepDel
          (Routine.seq_runs (pub S 0) step3 (Routine.branch_runs (P := .skip _ _) hNo stepRC)))
      refine ⟨s8, newOwnF, secCrF + gSavings S * e.delete.potential, _, none,
        whole.mono le_rfl ?_, hS8Heap, hDisNewFrame, hInv8, trivial, ?_⟩
      · have : s3.size = s2.size := rfl
        have : s4.size = s2.size := rfl
        omega
      · have hPot := Nat.mul_le_mul_left (gSavings S) (Rebuild.delete_credit e hPosE)
        have hDelLe := Nat.mul_le_mul_left (deleteOneC S) hLogH
        have hAllLe := Nat.mul_le_mul_left (gAllowance S) hPosL
        have hSavLe := Nat.mul_le_mul_left (gSavings S) hPosL
        have hGR : 2 * deleteOneC S + gAllowance S + gSavings S + 40 ≤ gRate S := by unfold gRate; omega
        have hGRL := Nat.mul_le_mul_right (logBudget e.live) hGR
        change (editDeletePrep S).cost + 1 + (workDel + 1 + (1 + 1 + (1 + 1 + (workReb + 1) + 1))) +
          (secCrF + gSavings S * e.delete.potential) ≤ cr + gRate S * logBudget B.card
        rw [hCrEq, ← hLiveE]
        nlinarith only [hPaidDel, hPot, hRebPaid, hDelLe, hAllLe, hSavLe, hGRL, hc1, hPosL]
  · have hHigh : e.history < 2 * m := by
      rw [hmEq]; exact lt_of_not_ge hDue
    have hmPos : 0 < m := by omega
    have hEraseNe : B.erase p ≠ ∅ := Finset.card_pos.mp hmPos |>.ne_empty
    have hYes : (Comparison.less (rHist S) (tAux S)).target s3 = some true := by
      simpa only [decide_eq_true hHigh] using hTest3
    have whole := Routine.seq_runs (pub S 0) step1
      (Routine.seq_runs (pub S 0) stepDel
        (Routine.seq_runs (pub S 0) step3
          (Routine.branch_runs (Q := resetOrClear S) hYes (Routine.skip_runs s3))))
    have hDelEp : e.delete = ⟨e.history, m, by have := e.subset; omega, by omega⟩ := by
      simp only [Rebuild.Epoch.delete, dite_eq_right hDue, hmEq]
    have hAct3 : ActiveState S owned2 (B.erase p) e.delete.history (stVals S s3) owned2 secCr2 := by
      have hst : stVals S s3 = stVals S s2 := funext hS3_st
      rw [hst, hDelEp]; exact act2.to_owned
    have hInv3 : GlobalInv S (B.erase p) (secCr2 + gSavings S * e.delete.potential) ⟨s3.extra, owned2⟩ := by
      simp only [GlobalInv, ite_false, hEraseNe]
      exact ⟨e.delete, secCr2, by rw [hDelEp],
        by change s3.reg (rLive S) = _; rw [hS3_st 1, hS2Live, hDelEp], rfl, ⟨hAct3⟩⟩
    have hPot := Nat.mul_le_mul_left (gSavings S) (Rebuild.delete_credit e hPosE)
    have hDelLe := Nat.mul_le_mul_left (deleteOneC S) hLogH
    refine ⟨s3, owned2, secCr2 + gSavings S * e.delete.potential, _, none,
      whole.mono le_rfl ?_, hS2Heap, hDis2, hInv3, trivial, ?_⟩
    · have : s3.size = s2.size := rfl
      omega
    · have hGR : 2 * deleteOneC S + gSavings S + 40 ≤ gRate S := by unfold gRate; omega
      have hGRL := Nat.mul_le_mul_right (logBudget e.live) hGR
      change (editDeletePrep S).cost + 1 + (workDel + 1 + (1 + 1 + (0 + 1))) +
        (secCr2 + gSavings S * e.delete.potential) ≤ cr + gRate S * logBudget B.card
      rw [hCrEq, ← hLiveE]
      nlinarith only [hPaidDel, hPot, hDelLe, hGRL, hc1, hPosL]

private theorem spec_vertical (S : PhysSecondary hp X) {B : Finset Point} {cr : ℕ}
    {s : GMem S} {owned frame : Rows 12} {slope : ℝ}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hInv : GlobalInv S B cr ⟨s.extra, owned⟩) (hInp : SlopeArg s slope) :
    ∃ t owned' credit work ans,
      (globalProgram S).vertical.Runs s t work (gRate S * (1 + B.card) + frame.keys.card) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      GlobalInv S B credit ⟨t.extra, owned'⟩ ∧
      SingleChart.Request.result B cr credit t ans (.vertical slope) ∧
      work + credit ≤ cr + gRate S * logBudget B.card := by
  have hExtraInv : GlobalInv S B cr ⟨s.extra, owned⟩ := hInv
  obtain ⟨num, den, coords, pos, rfl⟩ := hInp
  let q : Ratio := ⟨num, den, pos⟩
  let nHist := 2 * B.card
  obtain ⟨t, ans, work, runQ, htHeap, hStEq, hReply, hAns, hWorkQ⟩ :=
    queryWrap_runs S (le_trans (le_max_left ..) (le_max_right ..)) X.vertical s hheap hdis hInv
      (num, den) coords (X.price * logBudget nHist) (X.price * logBudget nHist)
      (IntervalTree.DirectionalAnswer B q.value)
      (fun hB => by subst hB; rfl)
      (fun e secCr hLiveE act aRow rdA z hKept hz0 hz1 hz2 => by
        obtain ⟨_, _, _, aRow', rdA', _, hXAt⟩ := S.header_mem act.hSec
        cases Option.some.inj (rdA.symm.trans rdA')
        have hRep := S.abstract_rep act.hSec
        rw [act.hPts] at hRep hXAt
        rw [act.hHist] at hRep
        have hXAtZ : X.At z.heap (z.reg (smallPort X.kv 0)) (S.model act.st) B := by
          rw [hz0]; exact X.mono hXAt hKept
        obtain ⟨u, ans, runV, huHeap, hRepU, hDir⟩ := X.vertical_runs z q hRep hXAtZ hz1 hz2
        have hLogLe : logBudget e.history ≤ logBudget nHist :=
          Rebuild.logBudget_mono (by have := e.density; omega)
        have hM := Nat.mul_le_mul_left X.price hLogLe
        exact ⟨u, ans, runV.mono hM (Nat.add_le_add_left hM _), huHeap, hRepU, hDir⟩)
  have hInvT : GlobalInv S B cr ⟨t.extra, owned⟩ := by
    have hEq : ∀ i : Fin 8, t.extra (stPriv S i) = s.extra (stPriv S i) := fun i => congrFun hStEq i
    by_cases hB : B = ∅
    · subst hB; simp only [GlobalInv, ite_true] at hExtraInv ⊢
      exact ⟨hExtraInv.1, hExtraInv.2.1, fun i => (hEq i).trans (hExtraInv.2.2 i)⟩
    · simp only [GlobalInv, ite_false, hB] at hExtraInv ⊢
      obtain ⟨e, secCr, hL, hR1, hCr, ⟨act⟩⟩ := hExtraInv
      exact ⟨e, secCr, hL, (hEq 1).trans hR1, hCr, ⟨by simpa [hEq] using act⟩⟩
  have hLogN : logBudget nHist ≤ 2 * logBudget B.card := by
    have h1 := Rebuild.logBudget_twice (n := B.card) (m := nHist) (by omega)
    have h2 : 1 ≤ logBudget B.card := Nat.le_add_right 1 _
    omega
  have hLin : logBudget B.card ≤ 1 + B.card :=
    Nat.add_le_add_left (Nat.clog_le_of_le_pow Nat.lt_two_pow_self) _
  have hPos : 1 ≤ logBudget B.card := Nat.le_add_right 1 _
  have hOwnLe : owned.keys.card ≤ (2 * S.spaceC + 7) * (1 + B.card) := by
    by_cases hB : B = ∅
    · subst hB; simp only [GlobalInv, ite_true] at hExtraInv; simp [hExtraInv.1]
    · simp only [GlobalInv, ite_false, hB] at hExtraInv
      obtain ⟨e', _, hL', _, _, ⟨act'⟩⟩ := hExtraInv
      have hc := act'.card_le; have hd := e'.density; rw [hL'] at hd; nlinarith
  have hS0Sz : s.size ≤ owned.keys.card + frame.keys.card := by
    unfold Store.size; rw [hheap]; exact union_card_le ..
  have hP1 := Nat.mul_le_mul_left X.price hLogN
  have hP2 : X.price * logBudget nHist ≤ X.price * (2 * (1 + B.card)) :=
    Nat.mul_le_mul_left X.price (by omega)
  have hW := Nat.mul_le_mul_left (ChartIndex.widthCost X.kv) hPos
  have hXProd : 2 * X.price ≤ (X.price + 2) * (2 * hp.factor + 4) := by nlinarith only []
  have hGS : (2 * S.spaceC + 7) + 2 * X.price + 1 ≤ gRate S := by unfold gRate; omega
  have hGSM := Nat.mul_le_mul_right (1 + B.card) hGS
  have hGT : 2 * X.price + ChartIndex.widthCost X.kv + 20 ≤ gRate S := by unfold gRate; omega
  have hGTM := Nat.mul_le_mul_right (logBudget B.card) hGT
  refine ⟨t, owned, cr, work, ans, runQ.mono le_rfl (by nlinarith only [hS0Sz, hOwnLe, hP2, hGSM]),
    htHeap.trans hheap, hdis, hInvT, ⟨rfl, hReply, hAns⟩, by nlinarith only [hWorkQ, hP1, hW, hPos, hGTM]⟩

private theorem spec_contact (S : PhysSecondary hp X) {B : Finset Point} {cr : ℕ}
    {s : GMem S} {owned frame : Rows 12} {q : Point}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hInv : GlobalInv S B cr ⟨s.extra, owned⟩) (hInp : Argument s q) :
    ∃ t owned' credit work ans,
      (globalProgram S).contact.Runs s t work (gRate S * (1 + B.card) + frame.keys.card) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      GlobalInv S B credit ⟨t.extra, owned'⟩ ∧
      SingleChart.Request.result B cr credit t ans (.contact q) ∧
      work + credit ≤ cr + gRate S * logBudget B.card := by
  have hRateSpace : 5 * (S.spaceC + 3) + 80 ≤ gRate S := by unfold gRate; omega
  have hExtraInv : GlobalInv S B cr ⟨s.extra, owned⟩ := hInv
  let nHist := 2 * B.card
  obtain ⟨t, ans, work, runQ, htHeap, hStEq, hReply, hAns, hWorkQ⟩ :=
    queryWrap_runs S (le_trans (le_max_right ..) (le_max_right ..)) X.contact s hheap hdis hInv
      q hInp (X.price * (hp.factor * logBudget nHist + 1)) 0
      (fun b => (Envelope.activity B q).Nonempty → IntervalTree.BoundAnswer B q b)
      (fun hB _ => hB ▸ empty_boundAnswer q)
      (fun e secCr hLiveE act aRow rdA z hKept hz0 hz1 hz2 => by
        obtain ⟨_, _, _, aRow', rdA', _, hXAt⟩ := S.header_mem act.hSec
        cases Option.some.inj (rdA.symm.trans rdA')
        have hRep := S.abstract_rep act.hSec
        rw [act.hPts] at hRep hXAt
        rw [act.hHist] at hRep
        have hXAtZ : X.At z.heap (z.reg (smallPort X.kc 0)) (S.model act.st) B := by
          rw [hz0]; exact X.mono hXAt hKept
        obtain ⟨u, runC, huHeap, hRepU⟩ := X.contact_runs z q hRep hXAtZ hz1 hz2
        have hCok := hp.contact_ok hRep q
        have hLogLe : logBudget e.history ≤ logBudget nHist :=
          Rebuild.logBudget_mono (by have := e.density; omega)
        have hT : X.price * ((hp.contact (S.model act.st) q).time + 1) ≤
            X.price * (hp.factor * logBudget nHist + 1) :=
          Nat.mul_le_mul_left X.price (Nat.add_le_add_right
            (hCok.2.trans (Nat.mul_le_mul_left hp.factor hLogLe)) 1)
        exact ⟨u, (hp.contact (S.model act.st) q).ret, runC.mono hT (Nat.le_add_right ..),
          huHeap, hRepU, hCok.1⟩)
  have hInvT : GlobalInv S B cr ⟨t.extra, owned⟩ := by
    have hEq : ∀ i : Fin 8, t.extra (stPriv S i) = s.extra (stPriv S i) := fun i => congrFun hStEq i
    by_cases hB : B = ∅
    · subst hB; simp only [GlobalInv, ite_true] at hExtraInv ⊢
      exact ⟨hExtraInv.1, hExtraInv.2.1, fun i => (hEq i).trans (hExtraInv.2.2 i)⟩
    · simp only [GlobalInv, ite_false, hB] at hExtraInv ⊢
      obtain ⟨e, secCr, hL, hR1, hCr, ⟨act⟩⟩ := hExtraInv
      exact ⟨e, secCr, hL, (hEq 1).trans hR1, hCr, ⟨by simpa [hEq] using act⟩⟩
  have hLogN : logBudget nHist ≤ 2 * logBudget B.card := by
    have h1 := Rebuild.logBudget_twice (n := B.card) (m := nHist) (by omega)
    have h2 : 1 ≤ logBudget B.card := Nat.le_add_right 1 _
    omega
  have hPos : 1 ≤ logBudget B.card := Nat.le_add_right 1 _
  have hOwnLe : owned.keys.card ≤ (2 * S.spaceC + 7) * (1 + B.card) := by
    by_cases hB : B = ∅
    · subst hB; simp only [GlobalInv, ite_true] at hExtraInv; simp [hExtraInv.1]
    · simp only [GlobalInv, ite_false, hB] at hExtraInv
      obtain ⟨e', _, hL', _, _, ⟨act'⟩⟩ := hExtraInv
      have hc := act'.card_le; have hd := e'.density; rw [hL'] at hd; nlinarith
  have hS0Sz : s.size ≤ owned.keys.card + frame.keys.card := by
    unfold Store.size; rw [hheap]; exact union_card_le ..
  have hPF := Nat.mul_le_mul_left X.price (Nat.add_le_add_right (Nat.mul_le_mul_left hp.factor hLogN) 1)
  have hW := Nat.mul_le_mul_left (ChartIndex.widthCost X.kc) hPos
  have hGM := Nat.mul_le_mul_right (1 + B.card) hRateSpace
  have hXProd : X.price * (2 * hp.factor + 1) ≤ (X.price + 2) * (2 * hp.factor + 4) := by nlinarith only []
  have hGT : X.price * (2 * hp.factor + 1) + ChartIndex.widthCost X.kc + 20 ≤ gRate S := by
    unfold gRate; omega
  have hGTM := Nat.mul_le_mul_right (logBudget B.card) hGT
  refine ⟨t, owned, cr, work, ans, runQ.mono le_rfl (by nlinarith only [hS0Sz, hOwnLe, hGM]),
    htHeap.trans hheap, hdis, hInvT, ⟨rfl, hReply, hAns⟩, by nlinarith only [hWorkQ, hPF, hW, hPos, hGTM]⟩

private theorem spec_of_secondary (S : PhysSecondary hp X) :
    SingleChart.Spec (globalProgram S) (GlobalInv S) (gRate S) := by
  have hRateSpace : 5 * (S.spaceC + 3) + 80 ≤ gRate S := by unfold gRate; omega
  constructor
  · refine ⟨0, ?_⟩
    simp [GlobalInv]
  · intro B cr m hInv
    by_cases hB : B = ∅
    · subst hB; simp only [GlobalInv, ite_true] at hInv
      simp [Store.size, hInv.1]
    · simp only [GlobalInv, ite_false, hB] at hInv
      obtain ⟨e, secCr, hLive, _, _, ⟨act⟩⟩ := hInv
      have hc := act.card_le
      have hd := e.density
      rw [hLive] at hd
      have hM := Nat.mul_le_mul_right (1 + B.card) hRateSpace
      change m.heap.keys.card ≤ _
      nlinarith
  · intro req B cr s owned frame hheap hdis hInv hLeg hInp
    cases req with
    | edit er p =>
      cases er with
      | false => exact spec_insert S hheap hdis hInv hLeg hInp
      | true => exact spec_delete S hheap hdis hInv hLeg hInp
    | vertical slope => exact spec_vertical S hheap hdis hInv hInp
    | contact q => exact spec_contact S hheap hdis hInv hInp

/-- Main outer global-rebuilding theorem: any physical secondary heap `PhysSecondary hp X`
with `O(log n)` amortized deletion budget yields a full dynamic convex hull program
with logarithmic amortized update/query time and linear live & peak space. -/
theorem realizes_of_secondary {V : Type} {hp : Parametric.Heap V logBudget}
    {X : ChartIndex.Index hp} (dir : Primal.Stores.Directional hp)
    (S : PhysSecondary hp X) : HullProgram.ExistsWithBounds := by
  have _ := @dir
  exact SingleChart.realizes (spec_of_secondary S)

end GlobalBuild

end DCH.Unified.Outer
