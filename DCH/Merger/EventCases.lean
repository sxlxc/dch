module

public import DCH.Merger.EventSearch
import Mathlib.Tactic

/-! # Bridge searches for finite crossings, end rays and separated inputs -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set

/-- Geometric correctness of one directional search from the two
outer input neighbors, including the location of its terminal pair. -/
def FindsEvent (S : Finset Point) (a b : Point) (jumps : Bypasses) (s : ExecutedSearch) : Prop :=
  s.jumps = jumps ∧ Adjacent (upperVertices S) s.finish.1 s.finish.2 ∧
    ((s.A.node s.start.left.atIndex).point,(s.B.node s.start.right.atIndex).point) = (a,b) ∧
    (NoThreeCollinear S →
      ((s.A.node s.result.final.left.atIndex).point,(s.B.node s.result.final.right.atIndex).point) = s.finish)

private theorem from_edge {S T : Finset Point} {a b l r : Point}
    (av : a ∈ upperVertices S) (bv : b ∈ upperVertices T) (apart : a.1 < b.1)
    (edge : Adjacent (upperVertices (S ∪ T : Finset Point)) l r) (ls : l ∈ S) (rt : r ∈ T)
    (enclL : l.1 ≤ a.1) (enclR : b.1 ≤ r.1) (jumps : Bypasses) :
    ∃ s : ExecutedSearch, FindsEvent (S ∪ T) a b jumps s := by
  obtain ⟨s,table,finish,init,exactEdge⟩ := event_search av bv apart edge ls rt enclL enclR jumps
  exact ⟨s,table,finish ▸ edge,init,fun h => (exactEdge h).trans finish.symm⟩

theorem finite_event_search {S T : Finset Point} {a b c d e : Point}
    (ab : Adjacent (upperVertices S) a b) (cd : Adjacent (upperVertices T) c d)
    (xa : e.1 ∈ Ioo a.1 b.1) (xb : e.1 ∈ Ioo c.1 d.1)
    (ya : e.2 = edgeHeight a b e.1) (yb : e.2 = edgeHeight c d e.1)
    (order : edgeSlope a b < edgeSlope c d) (jumps : Bypasses) :
    ∃ s, FindsEvent (S ∪ T) a d jumps s := by
  obtain ⟨l,r,edge,ls,rt,la,dr,_⟩ := transverse_sources ab cd xa xb ya yb order
  exact from_edge ab.1 cd.2.1 (xa.1.trans xb.2) edge ls rt la dr jumps

theorem left_ray_event_search {S T : Finset Point} {a a' b : Point}
    (ab : Adjacent (upperVertices S) a a') (inside : b.1 ∈ Ioo a.1 a'.1)
    (bv : b ∈ upperVertices T) (first : ∀ p ∈ T, b.1 ≤ p.1) (above : b ∉ upperClosure S)
    (jumps : Bypasses) : ∃ s, FindsEvent (S ∪ T) a b jumps s := by
  obtain ⟨⟨l,r⟩,⟨edge,lb,br,ls,_,rt,_⟩,_⟩ := left_end_crossing_bridge
    (upperVertices_subset _ bv) first ⟨a,upperVertices_subset _ ab.1,inside.1⟩ above
  have lv := upperVertex_persists (upperClosure_mono
    (show (↑S : Set Point) ⊆ ↑(S ∪ T : Finset Point) from Finset.subset_union_left)) edge.1 ls
  exact from_edge ab.1 bv inside.1 edge ls rt
    (le_of_not_gt (fun alt => (lb.trans inside.2).not_ge (ab.2.2.2 l lv alt))) br jumps

theorem right_ray_event_search {S T : Finset Point} {a a' b : Point}
    (ab : Adjacent (upperVertices S) a a') (inside : b.1 ∈ Ioo a.1 a'.1)
    (bv : b ∈ upperVertices T) (last : ∀ p ∈ T, p.1 ≤ b.1) (above : b ∉ upperClosure S)
    (jumps : Bypasses) : ∃ s, FindsEvent (S ∪ T) b a' jumps s := by
  obtain ⟨⟨l,r⟩,⟨edge,lb,br,ltm,_,rs,_⟩,_⟩ := right_end_crossing_bridge
    (upperVertices_subset _ bv) last ⟨a',upperVertices_subset _ ab.2.1,inside.2⟩ above
  have rv := upperVertex_persists (upperClosure_mono
    (show (↑S : Set Point) ⊆ ↑(S ∪ T : Finset Point) from Finset.subset_union_left)) edge.2.1 rs
  have reversed : Adjacent (upperVertices (T ∪ S : Finset Point)) l r := by rwa [Finset.union_comm]
  simpa only [Finset.union_comm T S] using
    from_edge bv ab.2.1 inside.2 reversed ltm rs lb (ab.2.2.2 r rv (inside.1.trans br)) jumps

/-- The facing extremes of disjoint horizontal domains specify the
gap event. Its union edge is the unique edge across any separating column. -/
theorem gap_event_search {S T : Finset Point} {a b : Point}
    (av : a ∈ upperVertices S) (bv : b ∈ upperVertices T) (apart : a.1 < b.1)
    (last : ∀ p ∈ S, p.1 ≤ a.1) (first : ∀ p ∈ T, b.1 ≤ p.1)
    (jumps : Bypasses) : ∃ s, FindsEvent (S ∪ T) a b jumps s := by
  obtain ⟨z,az,zb⟩ := exists_between apart
  let U := S ∪ T
  have aU := subset_upperClosure U (Finset.mem_union_left T (upperVertices_subset _ av))
  have bU := subset_upperClosure U (Finset.mem_union_right S (upperVertices_subset _ bv))
  obtain ⟨l,hl,lx⟩ := (Overlay.closure_iff_roof.mp aU).1.1
  obtain ⟨r,hr,rx⟩ := (Overlay.closure_iff_roof.mp bU).1.2
  obtain ⟨⟨x,y⟩,⟨edge,span⟩,_⟩ := union_edge_at_column (U := U) true (x := z)
    ⟨l,mem_upperChain.mp hl,lx.trans_lt az⟩ ⟨r,mem_upperChain.mp hr,zb.le.trans rx⟩
  have xs : x ∈ S := (Finset.mem_union.mp (show x ∈ U from upperVertices_subset _ edge.1)).resolve_right
    (fun bad => span.1.not_ge (zb.le.trans (first x bad)))
  have yt : y ∈ T := (Finset.mem_union.mp (show y ∈ U from upperVertices_subset _ edge.2.1)).resolve_left
    (fun bad => az.not_ge (span.2.trans (last y bad)))
  exact from_edge av bv apart edge xs yt (last _ xs) (first _ yt) jumps

end DCH.Merger
