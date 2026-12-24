module
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedEquality
public import DCH.Unified.Merger.TwoPhaseEngine.PinnedJobs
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
  {scan : ReachableScan D r I J K G u b flip p xs f s}


open Direct Fusion
namespace PinnedLane

theorem between {x : Data} {f : Heap} {b : Bool} {τ : Params} {S : Finset Point}
    {u v : Loc} (live : PinnedLane x f b) (chain : ChainAt (x.lane b) τ S)
    (lo : u ∈ x.lane b) (hi : v ∈ x.lane b) (lt : (u.eval τ).1 < (v.eval τ).1) :
    ∃ mid pre post, x.lane b = pre ++ u :: (mid ++ v :: post) ∧
      Cursors f (.ptr u.addr) (.ptr v.addr)
        (samplesAt x f b true (mid ++ [v])) (samplesAt x f b false (u::mid)) := by
  obtain ⟨pre,rest,eq⟩ := List.append_of_mem lo
  have ord := upperChain_increasing S
  rw [← chain.order,List.pairwise_map,eq,List.pairwise_append] at ord
  rw [eq,List.mem_append,List.mem_cons] at hi
  have after : v ∈ rest := by
    rcases hi with m|rfl|m
    · exact (lt.asymm (ord.2.2 _ m _ List.mem_cons_self)).elim
    · exact (lt_irrefl _ lt).elim
    exact m
  obtain ⟨mid,post,rfl⟩ := List.append_of_mem after
  exact ⟨_,_,_,eq,live.cursors eq⟩


variable {x : Data} {f g : Heap} {side : Bool} {τ : Params} {S T : Finset Point}
    {D : Finset Shortcut} {tab : CandidateTable T} {block : HeldSegment S D tab}
    {j : BandJob} {lo hi : BoundRec}

/-- The supporting lines on a reverse descriptor belong to the forward lane. -/
structure RoofEdges (f : Heap) (x : Data) (side : Bool) (τ : Params) (S : Finset Point)
    (lo hi : BoundRec) : Prop where
  live : PinnedLane x f side
  chain : ChainAt (x.lane side) τ S
  left : ∀ a ∈ lo.line, f.lookup a.addr = some (lineRow a) ∧ a.a ∈ x.lane side
  right : ∀ b ∈ hi.line, f.lookup b.addr = some (lineRow b) ∧ b.b ∈ x.lane side


theorem RoofEdges.paths (edges : RoofEdges f x side τ S j.lo j.hi)
    (l : j.lo.matches τ false (.equality block.a)) (r : j.hi.matches τ true (.equality block.b))
    (width : block.a.point.1 ≤ block.b.point.1) : BracketPaths f j.lo j.hi := by
  obtain ⟨_,_,a,la,adj,meet⟩ := l
  obtain ⟨_,_,b,lb,adj',meet'⟩ := r
  have le := (DCH.Merger.Exterior.segment_column adj.2.2.1.le meet).1
  have span := le.trans (width.trans (DCH.Merger.Exterior.segment_column adj'.2.2.1.le meet').2)
  have ma := (edges.left _ la).2
  have mb := (edges.right _ lb).2
  change j.lo.line = some a at la
  change j.hi.line = some b at lb
  rw [BracketPaths,bracketL,bracketR,la,lb]
  rcases span.eq_or_lt with eq|lt
  · have ord := upperChain_increasing S
    rw [← edges.chain.order,List.pairwise_map] at ord
    have same : a.a = b.b := by
      obtain ⟨pre,rest,h⟩ := List.append_of_mem ma
      rw [h,List.pairwise_append] at ord
      rw [h,List.mem_append,List.mem_cons] at mb
      rcases mb with m|m|m
      · exact ((ord.2.2 _ m _ List.mem_cons_self).ne eq.symm).elim
      · exact m.symm
      exact (((List.pairwise_cons.mp ord.2.1).1 _ m).ne eq).elim
    change ∃ xs ys, Direct.Cursors f (.ptr a.a.addr) (.ptr b.b.addr) xs ys
    rw [same]
    exact ⟨[],[],Direct.singleton ..⟩
  obtain ⟨_,_,_,_,paths⟩ := edges.live.between edges.chain ma mb lt
  exact ⟨_,_,paths⟩


end PinnedLane

end DCH.Unified.Merger.TwoPhaseEngine
