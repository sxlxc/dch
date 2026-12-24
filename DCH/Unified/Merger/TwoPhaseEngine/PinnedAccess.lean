module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedBracket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}


open Fusion CertRefine SymbolicApply
namespace Second.Pinned

variable {S T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable T}
    {x : Data} {side : Bool} {base : Heap} {j : BandJob} {block : HeldSegment S H tab}

/-- Inputs for a single reversed band in the overlaid layout. Both
directed cursor paths and the backwards candidate collection are derived
from the lane fields, even when the exterior has live cuts. -/
theorem Ready.of_lanes
    (roof : PinnedLane.RoofEdges base x side τ S j.lo j.hi)
    (back : ∀ v ∈ x.lane side, Wing.Backlink base v)
    (source : PinnedLane x base (!side))
    (nodes : Nodes x base (!side))
    (chain : ChainAt (x.lane (!side)) τ T)
    (left : j.lo.matches τ false (.equality block.a))
    (right : j.hi.matches τ true (.equality block.b))
    (lo : j.lo.vertex ∈ x.lane (!side)) (hi : j.hi.vertex ∈ x.lane (!side))
    (lr : base.lookup j.lo.addr = some (boundRow j.lo))
    (rr : base.lookup j.hi.addr = some (boundRow j.hi))
    (order : ∀ vs : List Loc, vs.Sublist (x.lane (!side)) →
      vs.map (Loc.eval τ) = closedPart (UpperChain T) block.a.point.1 block.b.point.1 →
      (Candidate.keys vs).Pairwise (· < ·)) :
    Ready j base x side τ block := by
  have width : block.a.point.1 ≤ block.b.point.1 := block.cells.order
  obtain ⟨_,vs,lk,path,pts,sub⟩ := source.equality_interval (e:=block.a) (f:=block.b)
    chain left.2.1 right.2.1 lo hi width
  exact ⟨nodes,left,right,lo,hi,lr,rr,
    fun a m => ⟨(roof.left a m).1,back _ (roof.left a m).2⟩,
    fun a m => ⟨(roof.right a m).1,back _ (roof.right a m).2⟩,
    ⟨fun _ m => (roof.left _ m).2,fun _ m => (roof.right _ m).2⟩,
    roof.paths left right width,_,vs,lk,path,pts,sub,order vs sub pts⟩

end Second.Pinned

theorem Stage2Input.backlinks (e : Stage2Input τ scan) (d : Bool) {base : Heap}
    (inc : Seed.Contains e.frame base) (v : Loc) (m : v ∈ scan.data.lane d) :
    Wing.Backlink base v := by
  obtain ⟨⟨_,rd,p⟩,_⟩ := (e.lanes d).2.2 _ m
  exact ⟨_,inc _ _ rd,p⟩


end DCH.Unified.Merger.TwoPhaseEngine
