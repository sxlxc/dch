module

public import DCH.Merger.ContactOrder
public import DCH.Merger.ClippedSite
import Mathlib.Tactic

/-! Common input vertices retain their original coordinates on both
conservatively clipped roofs. The two generating edges of a contact
interval both have that vertex as an endpoint. This includes an interior
vertex of a sequence of coincident segments and singleton chains. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set
open scoped Classical

theorem endpoint_of_member_on {A : List Point} (sorted : A.Pairwise fun p q => p.1<q.1)
    {e : Edge} (edge : e∈edges A) {p : Point} (vertex : p∈A) (on : e.On p) :
    p=e.l ∨ p=e.r := by
  obtain ⟨_,deg|adj⟩ := edge_shape sorted edge
  · exact .inl (Edge.at_left on ((on.1.2.trans_eq (congrArg Prod.fst deg).symm).antisymm on.1.1))
  · rcases on.1.1.eq_or_lt with eq|lt
    · exact .inl (Edge.at_left on eq.symm)
    · have x : p.1=e.r.1 := on.1.2.antisymm (adj.2.2.2 p (List.mem_toFinset.mpr vertex) lt)
      have rhs := Edge.on_right (e:=e) (.inl adj.2.2.1)
      exact .inr (Prod.ext x (on.2.trans ((congrArg _ x).trans rhs.2.symm)))

theorem common_survives {A B : Finset Point} {H : Finset Shortcut}
    (cuts : ∀k∈H,k.Local (upperClosure B) (upperClosure A)) {p : Point}
    (a : p∈upperVertices A) (b : p∈upperClosure B) : p∈UpperChain (discretize A H) := by
  apply mem_upperChain.mpr
  change p∈(upperClosure (discretize A H)).extremePoints ℝ
  rw [discretize_exact]
  apply inter_extremePoints_subset_extremePoints_of_subset (show clippedRegion (upperClosure A) H⊆upperClosure A from fun _ h => h.1)
  refine ⟨mem_clippedRegion.mpr ⟨a.1,?_⟩,a⟩
  intro k hk
  by_contra! high
  rcases cuts k hk p b p a.1 rfl high.le with bad|bad
  · exact (high.asymm bad)
  · exact high.not_ge bad.1

theorem shared_contact_edges {A B : Finset Point} {H K : Finset Shortcut}
    (aCuts : ∀k∈H,k.Local (upperClosure B) (upperClosure A))
    (bCuts : ∀k∈K,k.Local (upperClosure A) (upperClosure B))
    {p : Point} (a : p∈upperVertices A) (b : p∈upperVertices B) :
    let left := UpperChain (discretize A H)
    let right := UpperChain (discretize B K)
    (∃ m∈meetings left right,m.c.On p) ∧
      ∀m∈meetings left right,m.c.On p → (p=m.a.l ∨ p=m.a.r) ∧ (p=m.b.l ∨ p=m.b.r) := by
  let left := UpperChain (discretize A H)
  let right := UpperChain (discretize B K)
  have am : p∈left := common_survives aCuts a b.1
  have bm : p∈right := common_survives bCuts b a.1
  have graph {Z : Finset Point} (at_ : p∈UpperChain Z) : Graph (edges (UpperChain Z)) p :=
    (graph_roof (upperChain_increasing Z) p).mpr ⟨⟨⟨p,at_,le_rfl⟩,p,at_,le_rfl⟩,RoofSite.vertex_height (mem_upperChain.mp at_)⟩
  refine ⟨(meetings_correct (upperChain_increasing _) (upperChain_increasing _) p).mpr ⟨graph am,graph bm⟩,?_⟩
  intro m hm hit
  obtain ⟨ea,eb,inter⟩ := record_info hm
  obtain ⟨la,rb⟩ := (intersect_spec m.a m.b p).mp ⟨_,inter,hit⟩
  exact ⟨endpoint_of_member_on (upperChain_increasing _) ea am la,endpoint_of_member_on (upperChain_increasing _) eb bm rb⟩

end DCH.Merger.Overlay
