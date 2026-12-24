module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationSpace
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationRetained
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ContextGeometry
import Mathlib.Tactic

/-! Geometric archive size including physical ownership records in either storage order. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical

open DisjointCoreCreate.Archive
open Overlay Seeding
set_option maxHeartbeats 600000

namespace ArchiveBound

open DisjointCoreCreate
variable {x : Data} {I J : Inputs} {K : Finset Point} {t : Params} {root : ℕ} {h : Heap}

/-- The tilings are presented in geometric order. -/
theorem slots_eq {ss ts : List SiteData} (perm : ss.Perm ts) :
    DisjointCore.slots ss = DisjointCore.slots ts := by
  unfold DisjointCore.slots
  rw [perm.length_eq,(perm.map (fun s => s.inner.length)).sum_eq]

theorem capacity (graph : Graph x root h) (pad : TieBookWrapper.Padded I J)
    (owners : ∀ s ∈ x.both, ∀ o ∈ s.owner, DisjointCoreCreate.Bridge.OwnerAt x s o)
    (len : (ownerPairs x).length = (mixed x.hull).length)
    (aligned : ∀ b, (x.lane b).map (Loc.eval t) = J.side b)
    (active : ∀ d, CutFacts x J t d) (rows : Tilings x J t)
    (perm : ∀ b, (History.plain x b).Perm (Archive.ordinary (x.archive b)))
    (nest : ∃ a b, Rim.Nested J.left.toFinset J.right.toFinset a b) :
    DisjointCore.slots x.both ≤ 256*volume I := by
  obtain ⟨a,b,nest⟩ := nest
  have left : DisjointCore.slots (History.plain x false) ≤ J.left.length + 6*(J.left.length+J.right.length) :=
    ArchiveBound.ordinary_size (rows false) pad.legal pad.general pad.apart
      (fun k mk => ((active true).active k mk).2) (fun _ => nest.common)
  have gp : GeneralPosition (J.right.toFinset ∪ J.left.toFinset : Finset Point) := by
    rw [Finset.union_comm];exact pad.general
  have right : DisjointCore.slots (History.plain x true) ≤ J.right.length + 6*(J.right.length+J.left.length) :=
    ArchiveBound.ordinary_size (rows true) ⟨pad.legal.2,pad.legal.1⟩ gp pad.apart.symm
      (fun k mk => ((active false).active k mk).2) (fun _ hi lo => (nest.common lo hi).symm)
  have hull : x.hull.length ≤ x.all.length := by
    have le := graph.simple.length_le_of_subset (List.map_subset Loc.addr graph.hull)
    rwa [List.length_map,List.length_map] at le
  have shape : x.all.length = J.left.length + J.right.length := by
    rw [Data.all,List.length_append,←List.length_map (f:=Loc.eval t) (as:=x.lane false),
      ←List.length_map (f:=Loc.eval t) (as:=x.lane true),aligned,aligned]
    rfl
  have add : DisjointCore.slots (Archive.ordinary x.both) =
      DisjointCore.slots (Archive.ordinary (x.archive false)) + DisjointCore.slots (Archive.ordinary (x.archive true)) := by
    simp [DisjointCore.slots,Archive.ordinary,Data.both];omega
  rw [ownerPairs,List.length_map] at len
  rw [accounting x.both (fun s m o n => (owners s m o n).empty),add,len,
    ←slots_eq (perm false),←slots_eq (perm true)]
  have := mixed_length x.hull
  have l : J.left.length = I.left.length+4 := pad.left
  have r : J.right.length = I.right.length+4 := pad.right
  unfold volume
  omega

end ArchiveBound
end DCH.Unified.Merger.PhysMergerFinal.Finish
