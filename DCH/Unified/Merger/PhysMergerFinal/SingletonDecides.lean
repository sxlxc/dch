module
public import DCH.Unified.Merger.PhysMergerFinal.CrossingIncident
public import DCH.Unified.Merger.PhysMergerFinal.Probe
import Mathlib.Tactic

/-! A deletion with no replacement vertices loses every equality on an
old incident edge. The physical classifier returns the inversion bit for
such a crossing on the singleton queue. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Historical Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open FindCrossing (Incident)
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b : Bool}
  {p : Point} {h f : Heap} {s out : Memory} {t : CursorMem} {z : SiteData} {value : Word}

theorem Work.nil_of_incident (w : Work r I J K G u b false p [] h f s out)
    (edit : PerturbedEdit I K b p [] J G false)
    (mem : z ∈ stream false w.hist) (incident : Incident z w.a.pivot.cache)
    (kind : z.lo.kind = .equality) (bit : w.Decides z false value) : value = .nil := by
  obtain ⟨τ,⟨⟨e,ok,⟨upd⟩⟩,test⟩,lost⟩ := (bit.and (w.lost_iff_incident edit)).exists
  cases e with
  | selected => exact (Kind.noConfusion (kind.symm.trans ok.1))
  | equality e =>
    have gone := (lost z mem e ok).mpr incident
    have current := upd.point
    have inversion := (test _ ok).2 upd
    cases eq : upd.current with
    | fixed y =>
      rw [eq] at current
      change y.point = e.point at current
      have reach := endpoint_mem y
      rw [discretize_exact] at reach
      exact (gone (current ▸ (mem_clippedRegion.mp reach).1)).elim
    | inverted =>
      rw [eq] at inversion
      by_contra ne
      rw [ite_eq_right ne] at inversion
      contradiction

theorem Work.singleton_nil
    (w : Work r (single p) ⟨[],[]⟩ ∅ ∅ u true false p [] h f s out)
    (mem : z ∈ stream false w.hist) (incident : Incident z w.a.pivot.cache)
    (kind : z.lo.kind = .equality) (bit : w.Decides z false value) : value = .nil :=
  w.nil_of_incident (single_delete p) mem incident kind bit

def probeIncident (b : Bool) : Machine :=
  .seq (port 27) (seekIncident b) (Probe.classify false)

/-- The search and classification use one bank and the live queue. The
selected header need not be the first row or the first stationary equality. -/
theorem Enclosed.probeIncident_runs {w : Work r I J K G u b false p [] h f s out}
    (a : Enclosed w t) (edit : PerturbedEdit I K b p [] J G false)
    (hit : ∃ z ∈ stream false w.hist, z.lo.kind = .equality ∧ Incident z w.a.pivot.cache) :
    ∃ y z, (probeIncident b).Runs (crossingBank w t) y (649+Probe.rate) (crossingBank w t).size ∧
      y.heap = (copied t w.a.pivot).heap ∧ z ∈ stream false w.hist ∧
      z.lo.kind = .equality ∧ Incident z w.a.pivot.cache ∧
      w.Decides z false (bankRegs y 14) ∧ bankRegs y 14 = .nil := by
  obtain ⟨v,z,walk,hp,mem,kind,incident,ptr,key,copy,tree,keep⟩ := a.seekIncident_runs hit
  obtain ⟨_,_,lo,hi,nil⟩ := w.crossing_args t
  have args : ProbeArgs w t z v :=
    ⟨hp,ptr,key,copy,(keep 12 (by decide)).trans lo,(keep 13 (by decide)).trans hi,
      (keep 15 (by decide)).trans nil,tree⟩
  obtain ⟨y,go,same,bit⟩ := a.classify_runs mem false args
  rw [List.length_nil,Nat.add_zero,Nat.mul_one] at go
  have run := (Routine.seq_runs (port 27) walk go).mono le_rfl (max_le le_rfl walk.output_size)
  exact ⟨y,z,run,same.trans hp,mem,kind,incident,bit,w.nil_of_incident edit mem incident kind bit⟩

theorem Enclosed.singleton_decides
    {w : Work r (single p) ⟨[],[]⟩ ∅ ∅ u true false p [] h f s out} (a : Enclosed w t) :
    ∃ y z, (probeIncident true).Runs (crossingBank w t) y (649+Probe.rate) (crossingBank w t).size ∧
      y.heap = (copied t w.a.pivot).heap ∧ z ∈ stream false w.hist ∧
      z.lo.kind = .equality ∧ Incident z w.a.pivot.cache ∧
      w.Decides z false (bankRegs y 14) ∧ bankRegs y 14 = .nil :=
  a.probeIncident_runs (single_delete p) w.singleton_incident

end DCH.Unified.Merger.PhysMergerFinal.Start
