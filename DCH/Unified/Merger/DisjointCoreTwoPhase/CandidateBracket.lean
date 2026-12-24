module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.BandJob
public import DCH.Merger.ExteriorCuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap)
open PerturbCmp
open scoped Classical

namespace Direct

theorem Live.between {x : Data} {f : Heap} {b : Bool} {τ : Params} {S : Finset Point}
    {u v : Loc} (live : Live x f b) (chain : ChainAt (x.lane b) τ S)
    (lo : u ∈ x.lane b) (hi : v ∈ x.lane b) (lt : (u.eval τ).1 < (v.eval τ).1) :
    ∃ mid pre post, x.lane b = pre ++ u :: (mid ++ v :: post) ∧
      Cursors f (.ptr u.addr) (.ptr v.addr)
        (points x b true (mid ++ [v])) (points x b false (u::mid)) := by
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
  exact ⟨_,_,_,eq,cursors live eq⟩

end Direct

namespace Fusion
variable {x : Data} {f g : Heap} {side : Bool} {τ : Params} {S T : Finset Point}
    {D : Finset Shortcut} {tab : CandidateTable T} {block : HeldSegment S D tab}
    {j : BandJob} {lo hi : BoundRec}

/-- The supporting lines on a reverse descriptor belong to the forward lane. -/
structure FacingEdges (f : Heap) (x : Data) (side : Bool) (τ : Params) (S : Finset Point)
    (lo hi : BoundRec) : Prop where
  live : Direct.Live x f side
  chain : ChainAt (x.lane side) τ S
  left : ∀ a ∈ lo.line, f.lookup a.addr = some (lineRow a) ∧ a.a ∈ x.lane side
  right : ∀ b ∈ hi.line, f.lookup b.addr = some (lineRow b) ∧ b.b ∈ x.lane side

theorem FacingEdges.mono (a : FacingEdges f x side τ S lo hi) (sub : Seed.Contains f g) :
    FacingEdges g x side τ S lo hi :=
  ⟨a.live.mono sub,a.chain,fun l m => ⟨sub _ _ (a.left l m).1,(a.left l m).2⟩,
    fun r m => ⟨sub _ _ (a.right r m).1,(a.right r m).2⟩⟩

def BracketPaths (f : Heap) (lo hi : BoundRec) :=
  ∃ xs ys, Direct.Cursors f (bracketL lo) (bracketR hi) xs ys

theorem BracketPaths.mono (paths : BracketPaths f lo hi) (sub : Seed.Contains f g) :
    BracketPaths g lo hi := by
  obtain ⟨xs,ys,cur⟩ := paths
  exact ⟨xs,ys,cur.mono sub⟩

theorem FacingEdges.paths (edges : FacingEdges f x side τ S j.lo j.hi)
    (l : j.lo.matches τ false (.equality block.a)) (r : j.hi.matches τ true (.equality block.b))
    (width : block.a.point.1 ≤ block.b.point.1) : BracketPaths f j.lo j.hi := by
  obtain ⟨_,_,a,la,adj,meet⟩ := l
  obtain ⟨_,_,b,lb,adj',meet'⟩ := r
  have le := (Exterior.segment_column adj.2.2.1.le meet).1
  have span := le.trans (width.trans (Exterior.segment_column adj'.2.2.1.le meet').2)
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

end Fusion
end DCH.Unified.Merger.DisjointCoreTwoPhase
