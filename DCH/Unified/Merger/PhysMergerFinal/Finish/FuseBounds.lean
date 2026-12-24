module
public import DCH.Unified.Merger.PhysMergerFinal.Border.ProtectedEnds
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000
variable {S T : Finset Point} {H R : Finset Shortcut}
  {ss us : List SiteData} {τ : Params} {m : MarkerGap S T H} {z : Point}

theorem marker_span (pair : History.Pair τ S T H R ss us) (hit : z ∈ pair.archive.markerSet) :
    pair.i.l.1 < z.1 ∧ z.1 < pair.j.r.1 := by
  have pos : z.1 ∈ Set.Icc pair.e.point.1 pair.f.point.1 :=
    pair.archive.schedule.bounded z hit
  rw [←pair.strip.lo,←pair.strip.hi] at pos
  exact ⟨pair.i.column.1.trans_le pos.1,pos.2.trans_lt pair.j.column.2⟩

theorem gap_span (pair : History.Pair τ S T H R ss us) (hit : m ∈ pair.archive.markerGaps) :
    ∃ a ∈ T, ∃ b ∈ T, a.1 < m.lo.1 ∧ m.hi.1 < b.1 := by
  have exits := pair.archive.schedule.ends _ hit
  exact ⟨pair.i.l,upperVertices_subset _ pair.i.edge.1,
    pair.j.r,upperVertices_subset _ pair.j.edge.2.1,(marker_span pair exits.1).1,
    (marker_span pair exits.2).2⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
