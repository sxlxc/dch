module

public import DCH.Unified.PhysMerger
public import DCH.Unified.Merger.PerturbCmp
public import DCH.Merger.TieDelivery
import Mathlib.Tactic

/-! A ten-field symbolic bridge-maintenance kernel.  The geometric decision
is compiled from tagged predicates; temporary scratch storage is reclaimed
with the machine's `.release` instruction.  Report stitching consumes the
already collected, tag-filtered packet between its saved public neighbors. -/

@[expose] public section
noncomputable section

open DCH.PointerMachine DCH.Perturb.Fixed DCH.Unified.Merger.PerturbCmp
open DCH.Merger DCH.Perturb
open DCH.Merger.Tie
open scoped Classical

namespace DCH.Unified.Merger.SymbolicBridge

abbrev TaggedPoint := PerturbCmp.TaggedPoint
abbrev Tag := PerturbCmp.Tag
abbrev Params := PerturbCmp.Params

/-! ### Symbolic report selection -/

/-- Boundary sentinels are retained by the comparison pool but never emitted
as finite report entries. -/
def reportable (p : TaggedPoint) : Bool := p.tag.isFinite

def visibleReportSym (xs : List TaggedPoint) : List TaggedPoint :=
  xs.filter reportable

@[simp] theorem mem_visibleReportSym {xs : List TaggedPoint} {p : TaggedPoint} :
    p ∈ visibleReportSym xs ↔ p ∈ xs ∧ (p.tag.isFinite = true) := by
  simp [visibleReportSym, reportable]

theorem boundary_not_visibleReportSym (xs : List TaggedPoint) (p : TaggedPoint)
    (b : DCH.Merger.Tie.Boundary) (tag : p.tag = .boundary b) :
    p ∉ visibleReportSym xs := by
  intro h
  have hp := (mem_visibleReportSym.mp h).2
  simp [tag, Tag.isFinite] at hp

theorem visibleReportSym_sublist (xs : List TaggedPoint) :
    List.Sublist (visibleReportSym xs) xs := List.filter_sublist

theorem visibleReportSym_all_finite (xs : List TaggedPoint) :
    ∀ p ∈ visibleReportSym xs, p.tag.isFinite = true := by
  intro p hp
  exact (mem_visibleReportSym.mp hp).2

/-- A physically published report packet paired with its symbolic tags. Fields
0, 1, and 3 retain the `ReportPacket10` caller-base, next, and locator roles. -/
def TaggedReportPacket10 (d : DCH.JoinDelete.Physical.Directory)
    (h : HeapFrame.Rows 10) (loc : LocatorTable) (w : Word)
    (xs : List TaggedPoint) (addrs : List ℕ) : Prop :=
  ReportPacket10 d h loc w (xs.map TaggedPoint.pt) addrs ∧
    ∀ p ∈ xs, p.tag.isFinite = true

theorem visibleReportSym_packet {d : DCH.JoinDelete.Physical.Directory}
    {h : HeapFrame.Rows 10} {loc : LocatorTable} {w : Word}
    {xs : List TaggedPoint} {addrs : List ℕ}
    (packet : ReportPacket10 d h loc w
      ((visibleReportSym xs).map TaggedPoint.pt) addrs) :
    TaggedReportPacket10 d h loc w (visibleReportSym xs) addrs :=
  ⟨packet, visibleReportSym_all_finite xs⟩

/-! ### Finite tagged predicate move -/

abbrev SearchRegs := PerturbCmp.predRegs PerturbCmp.polyOrient
abbrev SearchArgs := Fin 3 → TaggedPoint

/-- A scratch row is allocated and then physically released.  This helper is
used after each public decision/splice, so its temporary row cannot escape. -/
def scratchRound {R : ℕ} (r : Fin R) : Routine R 10 :=
  .seq r (Barrier.allocReg r) (Barrier.freeReg r)

theorem scratchRound_runs {R : ℕ} (r : Fin R) (s : Store R 10) :
    ∃ t, (scratchRound r).Runs s t 3 (s.size + 1) ∧
      t.heap = s.heap ∧
      ∀ j, j ≠ r → t.reg j = s.reg j := by
  let g := s.heap.keys.sup Nat.succ
  let mid : Store R 10 := ⟨Function.update s.reg r (.ptr g),
    s.heap.insert g (fun _ => .nil)⟩
  have alloc := Barrier.allocReg_runs s r
  have ptr : mid.reg r = .ptr g := by simp [mid, Function.update_self]
  have live : g ∈ mid.heap := by
    change g ∈ s.heap.insert g (fun _ => Word.nil)
    exact Finmap.mem_keys.mpr (Finmap.mem_insert.mpr (Or.inl rfl))
  have free := Barrier.freeReg_runs mid r ptr live
  have run := Routine.seq_runs r alloc free
  have fresh : g ∉ s.heap.keys := by
    intro h
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) h)
  have heapBack : (s.heap.insert g (fun _ => Word.nil)).erase g = s.heap := by
    have freshLookup : s.heap.lookup g = none :=
      Finmap.lookup_eq_none.mpr (by simpa [Finmap.mem_keys] using fresh)
    apply Finmap.ext_lookup
    intro i
    by_cases h : i = g
    · subst i
      simp [Finmap.lookup_erase, freshLookup]
    · rw [Finmap.lookup_erase_ne h, Finmap.lookup_insert_of_ne _ h]
  refine ⟨⟨mid.reg, mid.heap.erase g⟩, ?_, ?_, ?_⟩
  · have midSize : mid.size = s.size + 1 := by
      change (s.heap.insert g (fun _ => Word.nil)).keys.card = s.size + 1
      have keys : (s.heap.insert g (fun _ => Word.nil)).keys = insert g s.heap.keys := by
        ext a
        simp [Finmap.mem_keys, Finmap.mem_insert]
      rw [keys, Finset.card_insert_of_notMem fresh]
      rfl
    have run' := run.mono le_rfl (by rw [midSize])
    simpa [scratchRound, mid, g, heapBack, Store.size, midSize] using run'
  · exact heapBack
  · intro j hj
    change mid.reg j = s.reg j
    exact Function.update_of_ne hj ..

/-- A caller-owned temporary bypass, queue, or retired row is reclaimed by a
single hardware `.release` at field width ten. -/
def releaseRowSym {R : ℕ} (r : Fin R) : Routine R 10 := Barrier.freeReg r

abbrev releaseBypassSym {R : ℕ} (r : Fin R) : Routine R 10 := releaseRowSym r
abbrev releaseQueueSym {R : ℕ} (r : Fin R) : Routine R 10 := releaseRowSym r
abbrev releaseRetiredSym {R : ℕ} (r : Fin R) : Routine R 10 := releaseRowSym r

theorem releaseRowSym_runs {R : ℕ} (r : Fin R) (s : Store R 10) {a : ℕ}
    (ptr : s.reg r = .ptr a) (live : a ∈ s.heap.keys) :
    (releaseRowSym r).Runs s ⟨s.reg, s.heap.erase a⟩ 1 s.size :=
  Barrier.freeReg_runs s r ptr (Finmap.mem_keys.mpr live)

/-- The row ownership closure used by the ten-field routines: an owned row may
point within the live owned heap or to an explicitly listed public base. -/
def closed_ptrs10 (external : Finset ℕ) (owned : HeapFrame.Rows 10) : Prop :=
  ∀ i row, owned.lookup i = some row →
    ∀ f : Fin 10, ∀ a, row f = .ptr a → a ∈ owned.keys ∨ a ∈ external

/-- A released temporary row is safe for the owned-heap closure when no
surviving row points to it. -/
def noIncoming10 (owned : HeapFrame.Rows 10) (a : ℕ) : Prop :=
  ∀ i row, i ≠ a → owned.lookup i = some row →
    ∀ f : Fin 10, row f ≠ .ptr a

theorem releaseRowSym_closed_ptrs {R : ℕ} (r : Fin R) (s : Store R 10)
    {a : ℕ} (ptr : s.reg r = .ptr a) (live : a ∈ s.heap.keys)
    (closed : closed_ptrs10 external s.heap) (noIncoming : noIncoming10 s.heap a) :
    ∃ t, (releaseRowSym r).Runs s t 1 s.size ∧
      t.heap = s.heap.erase a ∧ closed_ptrs10 external t.heap := by
  let t : Store R 10 := ⟨s.reg, s.heap.erase a⟩
  have run := releaseRowSym_runs r s ptr (Finmap.mem_keys.mpr live)
  have output : t.heap = s.heap.erase a := rfl
  have closure : closed_ptrs10 external t.heap := by
    intro i row rd f b hptr
    have iNe : i ≠ a :=
      (Finmap.mem_erase.mp (Finmap.mem_of_lookup_eq_some rd)).1
    have rdOld : s.heap.lookup i = some row := by
      rw [Finmap.lookup_erase_ne iNe] at rd
      exact rd
    have hclosed := closed i row rdOld f b hptr
    rcases hclosed with hb | hb
    · by_cases eq : b = a
      · subst b
        exact False.elim ((noIncoming i row iNe rdOld f) hptr)
      · exact Or.inl (Finmap.mem_keys.mpr (Finmap.mem_erase.mpr ⟨eq, hb⟩))
    · exact Or.inr hb
  exact ⟨t, run, output, closure⟩

/-- One symbolic tangent-search move: execute the tagged orientation test and
reclaim its scratch row before returning the predicate result. The caller's
three tagged operands are loaded in the slots prescribed by `ArgsLoaded`. -/
def findBridgeSym : Routine SearchRegs 10 :=
  .seq PerturbCmp.tmpReg PerturbCmp.orientRoutine
    (scratchRound PerturbCmp.tmpReg)

theorem findBridgeSym_runs (args : SearchArgs) (s : Store SearchRegs 10)
    (loaded : PerturbCmp.ArgsLoaded (by
      change 3 * 3 + 1 ≤ (3 * 3 + 2) + Perturb.Fixed.file (PerturbCmp.predTape PerturbCmp.polyOrient)
      omega) args s) :
    ∃ t, findBridgeSym.Runs s t (PerturbCmp.predClock PerturbCmp.polyOrient + 4)
        (s.size + 1) ∧
      t.heap = s.heap ∧
      t.reg PerturbCmp.outReg =
        .scalar (Perturb.Sparse.Physical.encode
          (PerturbCmp.decidePred PerturbCmp.polyOrient args)) := by
  obtain ⟨u, predRun, sameHeap, _, result⟩ :=
    PerturbCmp.predRoutine_runs PerturbCmp.polyOrient args s loaded
  obtain ⟨t, scratchRun, heapBack, kept⟩ :=
    scratchRound_runs PerturbCmp.tmpReg u
  have usize : u.size = s.size := congrArg (fun h : HeapFrame.Rows 10 => h.keys.card) sameHeap
  have run := Routine.seq_runs PerturbCmp.tmpReg predRun scratchRun
  have outNe : PerturbCmp.outReg (P := PerturbCmp.polyOrient) ≠
      PerturbCmp.tmpReg (P := PerturbCmp.polyOrient) := by
    intro h
    have hv := congrArg Fin.val h
    simp [PerturbCmp.outReg, PerturbCmp.tmpReg] at hv
  refine ⟨t, ?_, heapBack.trans sameHeap, ?_⟩
  · have run' : findBridgeSym.Runs s t
        (PerturbCmp.predClock PerturbCmp.polyOrient + 4) (s.size + 1) := by
      simpa [findBridgeSym, Nat.add_assoc] using
        run.mono (k' := PerturbCmp.predClock PerturbCmp.polyOrient + 4)
          (p' := s.size + 1) (by omega) (by rw [usize]; omega)
    simpa [findBridgeSym, Nat.add_assoc] using run'
  · rw [kept _ outNe]
    exact result

theorem findBridgeSym_preserves_heap_invariant (args : SearchArgs)
    (s : Store SearchRegs 10)
    (loaded : PerturbCmp.ArgsLoaded (by
      change 3 * 3 + 1 ≤ (3 * 3 + 2) + Perturb.Fixed.file (PerturbCmp.predTape PerturbCmp.polyOrient)
      omega) args s)
    (P : HeapFrame.Rows 10 → Prop) (inv : P s.heap) :
    ∃ t, findBridgeSym.Runs s t
        (PerturbCmp.predClock PerturbCmp.polyOrient + 4) (s.size + 1) ∧
      t.heap = s.heap ∧ P t.heap := by
  obtain ⟨t, run, heap, _⟩ := findBridgeSym_runs args s loaded
  exact ⟨t, run, heap, heap ▸ inv⟩

/-- For any finite active pool, the symbolic orientation test agrees eventually
with the ordinary orientation of the tagged evaluations. -/
theorem orient_eventually {U : Finset Point} (a b c : TaggedPoint)
    (ha : a ∈ PerturbCmp.activePool U) (hb : b ∈ PerturbCmp.activePool U)
    (hc : c ∈ PerturbCmp.activePool U) :
    ∀ᶠ t in PerturbCmp.levels,
      DCH.Perturb.HasSign (PerturbCmp.decidePred PerturbCmp.polyOrient ![a, b, c])
        (PerturbCmp.orientReal (a.eval t) (b.eval t) (c.eval t)) := by
  filter_upwards [PerturbCmp.suite_agrees U] with t h
  exact h.2.2.2.1 a ha b hb c hc

/-- The concrete predicate result from `findBridgeSym` is the symbolic result
used by `orient_eventually`; in particular, no scalar-order test is needed in
this move kernel. -/
theorem findBridgeSym_eventually (U : Finset Point) (args : SearchArgs)
    (members : ∀ i, args i ∈ PerturbCmp.activePool U) :
    ∀ᶠ t in PerturbCmp.levels,
      DCH.Perturb.HasSign (PerturbCmp.decidePred PerturbCmp.polyOrient args)
        (PerturbCmp.orientReal ((args ⟨0, by decide⟩).eval t)
          ((args ⟨1, by decide⟩).eval t) ((args ⟨2, by decide⟩).eval t)) := by
  have h := orient_eventually (U := U) (args ⟨0, by decide⟩)
    (args ⟨1, by decide⟩) (args ⟨2, by decide⟩)
    (members ⟨0, by decide⟩) (members ⟨1, by decide⟩) (members ⟨2, by decide⟩)
  have argsEq : ![args ⟨0, by decide⟩, args ⟨1, by decide⟩,
      args ⟨2, by decide⟩] = args := by
    funext i
    fin_cases i <;> rfl
  rw [← argsEq]
  exact h

/-! ### Ten-field visible-chain report splice -/

abbrev ReportScript := DCH.Merger.Physical.BridgeCode.Script 6 10

/-- Registers `0,1,2,3` contain the saved left neighbor, report head,
report tail, and saved right neighbor. Register `4` contains `.nil`.
The report packet has already had sentinel tags filtered by
`visibleReportSym`; this routine links that packet into the public chain.
Field 4 carries the backward link, leaving report fields 0 and 3 untouched. -/
def reportStitchCode : ReportScript :=
  .branch (.equal 1 4)
    (.seq (.atom (.write 0 1 3)) (.atom (.write 3 4 0)))
    (.seq (.atom (.write 0 1 1))
      (.seq (.atom (.write 1 4 0))
        (.seq (.atom (.write 2 1 3)) (.atom (.write 3 4 2)))))

/-- Physical report splice followed by a real allocate/release scratch cycle.
The routine uses ten-field rows, preserves the report locator field, and
returns the scratch row to the allocator. -/
def collectReportSym : Routine 6 10 :=
  .seq 5 (reportStitchCode.code 5) (scratchRound 5)

theorem collectReportSym_runs {s u : Store 6 10}
    (exec : reportStitchCode.exec s = some u) :
    ∃ t, collectReportSym.Runs s t (reportStitchCode.cost + 4) (s.size + 1) ∧
      t.heap = u.heap ∧
      ∀ r : Fin 5, t.reg (Fin.castAdd 1 r) = u.reg (Fin.castAdd 1 r) := by
  obtain ⟨stitchRun, stitchSize⟩ := reportStitchCode.sound 5 exec
  obtain ⟨t, cleanRun, heapBack, kept⟩ := scratchRound_runs 5 u
  have run := Routine.seq_runs 5 stitchRun cleanRun
  have five_ne (r : Fin 5) : Fin.castAdd 1 r ≠ (5 : Fin 6) := by
    intro h
    have hv : r.val = 5 := by simpa using congrArg Fin.val h
    have hr := r.isLt
    omega
  refine ⟨t, ?_, heapBack, ?_⟩
  · simpa [collectReportSym, Nat.add_assoc, stitchSize] using
      run.mono le_rfl (by simp [stitchSize])
  · intro r
    exact kept (Fin.castAdd 1 r) (five_ne r)

/-- Report stitching preserves any heap invariant expressed solely in terms of
the rows and keys, because its final hardware release restores the exact heap
produced by the four link writes. -/
theorem collectReportSym_preserves_heap_invariant {s u : Store 6 10}
    (exec : reportStitchCode.exec s = some u) (P : HeapFrame.Rows 10 → Prop)
    (inv : P u.heap) :
    ∃ t, collectReportSym.Runs s t (reportStitchCode.cost + 4) (s.size + 1) ∧ P t.heap := by
  obtain ⟨t, run, heap, _⟩ := collectReportSym_runs exec
  exact ⟨t, run, heap ▸ inv⟩

/-! ### Two-stage online tie delivery -/

/-- The shared-coordinate-safe tie wrapper. `Coding.delivery` inserts the
temporary promotion and retirement stages around any legal replacement, then
returns either the surviving pivot or the exact visible report. The statement
uses no distinct-coordinate or non-collinearity premise. -/
theorem tieReduceSym {R : Finset Point} {I : Inputs} {H : Finset Point}
    {d : Bool} {p : Point} {L : List Point} (C : DCH.Merger.Tie.Coding R)
    (flags : DCH.Merger.Tie.Flags I H) (valid : I.Legal) (sub : I.points ⊆ R)
    (guard : DCH.Merger.Tie.Guarded I) (legal : DCH.Merger.LegalReplace I d p L)
    (next : (I.replace d p L).points ⊆ R)
    (other : DCH.Merger.Tie.Guarded (I.replace d p L)) (gone : p ∉ L) :
    (C.paint (DCH.Merger.Tie.prepare I H d p) I).report
        (C.paint (DCH.Merger.Tie.retire (DCH.Merger.Tie.prepare I H d p) d p)
          (I.replace d p L)) =
      if p ∈ (I.replace d p L).points then
        [C.top (I.replace d p L)
          (DCH.Merger.Tie.retire (DCH.Merger.Tie.prepare I H d p) d p) p]
      else (I.report (I.replace d p L)).map
        (C.top (I.replace d p L)
          (DCH.Merger.Tie.retire (DCH.Merger.Tie.prepare I H d p) d p)) :=
  C.delivery flags valid sub guard legal next other gone

theorem tieReduceSym_length {R : Finset Point} {I : Inputs} {H : Finset Point}
    {d : Bool} {p : Point} {L : List Point} (C : DCH.Merger.Tie.Coding R)
    (flags : DCH.Merger.Tie.Flags I H) (valid : I.Legal) (sub : I.points ⊆ R)
    (guard : DCH.Merger.Tie.Guarded I) (legal : DCH.Merger.LegalReplace I d p L)
    (next : (I.replace d p L).points ⊆ R)
    (other : DCH.Merger.Tie.Guarded (I.replace d p L)) (gone : p ∉ L) :
    ((C.paint (DCH.Merger.Tie.prepare I H d p) I).report
        (C.paint (DCH.Merger.Tie.retire (DCH.Merger.Tie.prepare I H d p) d p)
          (I.replace d p L))).length ≤
      1 + (I.report (I.replace d p L)).length :=
  C.delivered_length flags valid sub guard legal next other gone

end DCH.Unified.Merger.SymbolicBridge

end
end
