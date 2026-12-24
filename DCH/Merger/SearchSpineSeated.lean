module

public import DCH.Merger.SearchSpineLead
public import DCH.Merger.SearchSpineCache
public import DCH.Merger.SearchSpineProbe
import Mathlib.Tactic

/-! A station index denotes a source pointer. At an equality the pointer comes from the stored left endpoint of the stationary edge. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ReversePatch
open Set Overlay Historical GuardIndex OracleArray TreeSplitter Reestablish Cslib.Algorithms.Lean
open scoped Classical

namespace Spine
variable {x y z : Slot} {xs ys zs as' bs cs : Tape} {a b c : Point} {n t : ℕ}

variable {S T V : Finset Point} {H K : Finset Shortcut}
  {tab : CandidateTable T} {table : CandidateTable S} {source : CandidateTable V}
  {p q r : SiteEnd T S K} {u w : SiteEnd S T H} {ss : Sites table u w}
  {rev : Opposite (K:=K) tab ss.bands}

open ReverseWing Links
open Physical.PaperReplace Physical.PaperReplace.EqualityIndex
variable {e : EdgeEquality S T H} {g : Store} {i j : SiteEnd S T H}
  {cache : Cache} {d : Bool} {pos : Point → ℕ} {seed : StationSeed}
  {frame : EndRow} {ref₀ : Ref}

/-- A change of names between two views of the same source cells. No
rank field is maintained and the traversal never computes a position. -/
def Ranks (S : Finset Point) (pos : Point → ℕ) :=
  ∀k (h : k<(UpperChain S).length),pos (UpperChain S)[k]=k

theorem ranks (S : Finset Point) : ∃pos,Ranks S pos := by
  have nd : (UpperChain S).Nodup := (upperChain_increasing S).imp fun h e => h.ne (congrArg Prod.fst e)
  exact ⟨(UpperChain S).idxOf,fun _ h => nd.idxOf_getElem _ h⟩

theorem Ranks.chosen {c : PointCertificate S T H} (rank : Ranks S pos)
    (valid : seed.Valid (.selected c)) :
    seed=⟨c.origin,pos c.origin,true⟩ := by
  obtain ⟨origin,vertex,h,at_⟩ := valid
  have eq := (congrArg pos at_).trans (rank _ h)
  change seed.origin=c.origin at origin
  rw [eq,←origin,←vertex]

theorem Ranks.crossing (rank : Ranks S pos) (edge : OnEdge S e.point frame)
    (valid : seed.Valid (.equality e)) :
    ∃l r,frame.pair=some (l,r) ∧ seed=⟨e.point,pos l,false⟩ := by
  obtain ⟨origin,vertex,h,hit⟩ := valid
  let f := edgeAt (UpperChain S) seed.index h
  have mem : f∈Overlay.edges (UpperChain S) := by
    rw [show f=_ from (edges_get _ _ h).symm]
    exact List.getElem_mem _
  have left : f.l∈upperVertices S := mem_upperChain.mp (List.getElem_mem _)
  have right : f.r∈upperVertices S := mem_upperChain.mp (List.getElem_mem _)
  have a : f.l.1<e.point.1 := hit.1.1.lt_of_ne (e.no_vertex left)
  have b : e.point.1<f.r.1 := hit.1.2.lt_of_ne (e.no_vertex right).symm
  obtain ⟨l,r,found,adj,span⟩ := edge
  have eq := event_edge_unique upperVertex_x_injective
    (SourceFace.adjacent mem (a.trans b)) adj .finite (x:=e.point.1) ⟨a,b⟩ span
  have id : pos l=seed.index := by rw [←(Prod.mk.inj eq).1];exact rank _ h
  change seed.origin=e.point at origin
  exact ⟨l,r,found,by rw [id,←origin,←vertex]⟩

end Spine
end DCH.Merger.ReversePatch
