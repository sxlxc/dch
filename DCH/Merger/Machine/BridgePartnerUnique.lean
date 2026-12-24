module

public import DCH.Merger.Machine.BridgePartnerCover
public import DCH.Merger.ProtectedSources

/-! A mixed edge can own only one transverse event. This conclusion
bounds the retained crossing records requiring a new search when a
public endpoint is removed. The two endpoint-ray tags are carried
independently. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay
open scoped Classical

theorem finite_left_approach {S T : Finset Point} {l r q : Point} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S)
    (gs : Graph (edges (UpperChain S)) q) (gt : Graph (edges (UpperChain T)) q) (span : q.1∈Ioo l.1 r.1)
    (x : ℝ) (before : x<q.1) : ∃ p∈upperClosure S,p∉upperClosure T ∧ x<p.1 ∧ p.1∈Icc l.1 r.1 := by
  obtain ⟨a,ma,onA⟩ := gs
  obtain ⟨b,mb,onB⟩ := gt
  have swap : GeneralPosition (T∪S : Finset Point) := by rwa [Finset.union_comm]
  have gA := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨a,ma,onA⟩)
  have gB := (upperHull_iff_graph_or_ray _).mpr (.inl ⟨b,mb,onB⟩)
  obtain ⟨ab,sa⟩ := proper_edge gp dis ma onA gB
  obtain ⟨cd,sb⟩ := proper_edge swap dis.symm mb onB gA
  have slopes := crossing_slopes gp dis ab cd onA.2 onB.2
  have order : edgeSlope a.l a.r < edgeSlope b.l b.r := by
    apply lt_of_not_ge
    intro rev
    obtain ⟨y,z,raw,inT,_,yl,rz,_,_⟩ := transverse_sources cd ab sb sa onB.2 onA.2 (lt_of_le_of_ne rev slopes.symm)
    rw [Finset.union_comm] at raw
    have eq := event_edge_unique upperVertex_x_injective edge raw .finite span ⟨yl.trans_lt sb.1,sa.2.trans_le rz⟩
    have same : l=y := congrArg Prod.fst eq
    exact Finset.disjoint_left.mp dis ls (same.symm ▸ inT)
  let low := max (max x l.1) (max a.l.1 b.l.1)
  have small : low<q.1 := max_lt (max_lt before span.1) (max_lt sa.1 sb.1)
  let y := (low+q.1)/2
  have ly : low<y := by dsimp [y];linarith
  have yq : y<q.1 := by dsimp [y];linarith
  have xa : y∈Icc a.l.1 a.r.1 := ⟨(le_max_left _ _).trans ((le_max_right ..).trans ly.le),(yq.trans sa.2).le⟩
  have xb : y∈Icc b.l.1 b.r.1 := ⟨(le_max_right _ _).trans ((le_max_right ..).trans ly.le),(yq.trans sb.2).le⟩
  let p : Point := (y,edgeHeight a.l a.r y)
  have above : edgeHeight b.l b.r y<edgeHeight a.l a.r y := by
    have hit := onA.2.symm.trans onB.2
    have pos := mul_pos (sub_pos.mpr order) (sub_pos.mpr yq)
    unfold edgeHeight at hit ⊢
    nlinarith only [hit,pos]
  exact ⟨p,(mem_upperClosure_over_edge ab xa).mpr le_rfl,
    fun inside => above.not_ge ((mem_upperClosure_over_edge cd xb).mp inside),
    (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt ly),
    (le_max_right _ _).trans ((le_max_left ..).trans ly.le),(yq.trans span.2).le⟩

theorem finite_partner_unique {S T : Finset Point} {l r p q : Point}
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T)
    (ps : Graph (edges (UpperChain S)) p) (pt : Graph (edges (UpperChain T)) p) (px : p.1∈Ioo l.1 r.1)
    (qs : Graph (edges (UpperChain S)) q) (qt : Graph (edges (UpperChain T)) q) (qx : q.1∈Ioo l.1 r.1) : p=q := by
  have atMost (a b : Point) (g₁ : Graph (edges (UpperChain S)) a) (g₂ : Graph (edges (UpperChain T)) a) (sa : a.1∈Ioo l.1 r.1)
      (h₁ : Graph (edges (UpperChain S)) b) (h₂ : Graph (edges (UpperChain T)) b) (sb : b.1∈Ioo l.1 r.1) : b.1≤a.1 := by
    apply le_of_not_gt
    intro lt
    obtain ⟨z,inside,out,az,span⟩ := finite_left_approach gp dis edge ls h₁ h₂ sb a.1 lt
    have polarity := outer_crossing_side (p:=z) edge ls rt sa ((upperHull_iff_graph_or_ray _).mpr (.inl g₁))
      ((upperHull_iff_graph_or_ray _).mpr (.inl g₂))
    exact az.not_ge (polarity.1 inside out span)
  have eq := (atMost q p qs qt qx ps pt px).antisymm (atMost p q ps pt px qs qt qx)
  have yp := ((graph_roof (upperChain_increasing S) p).mp ps).2
  have yq := ((graph_roof (upperChain_increasing S) q).mp qs).2
  exact Prod.ext eq (yp.trans ((congrArg (roof (UpperChain S)) eq).trans yq.symm))

end DCH.Merger.Physical.BridgeCode
