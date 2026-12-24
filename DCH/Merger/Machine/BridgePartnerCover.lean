module

public import DCH.Merger.Machine.BridgeChanged
public import DCH.Merger.EventAttribution

/-! The converse to tagged event attribution. Every mixed bridge has
an actual sweep record on its correctly oriented half-open span, or
the two facing source ends at a horizontal gap. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.BridgeCode
open Set Overlay
open scoped Classical

theorem tag_cover {S T : Finset Point} {l r : Point} (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (edge : Adjacent (upperVertices (S∪T : Finset Point)) l r) (ls : l∈S) (rt : r∈T) :
    (∃ z : Tagged,z.Genuine S T ∧ z.tag.InSpan l r z.point.1) ∨
    (∃ a b : Point,BridgeEvent S T l r a b ∧ (∀ p∈S,p.1≤a.1) ∧ (∀ p∈T,b.1≤p.1) ∧ a.1<b.1) := by
  have subS : upperClosure S⊆upperClosure (S∪T : Finset Point) := upperClosure_mono (show (S : Set Point)⊆ ↑(S∪T : Finset Point) from Finset.subset_union_left)
  have subT : upperClosure T⊆upperClosure (S∪T : Finset Point) := upperClosure_mono (show (T : Set Point)⊆ ↑(S∪T : Finset Point) from Finset.subset_union_right)
  have lv := upperVertex_persists subS edge.1 ls
  have rv := upperVertex_persists subT edge.2.1 rt
  have nS := List.ne_nil_of_mem (mem_upperChain.mpr lv)
  have nT := List.ne_nil_of_mem (mem_upperChain.mpr rv)
  let a := (UpperChain S).getLast nS
  let b := (UpperChain T).head nT
  have tail_ : endpoint (UpperChain S) false=some a := List.getLast?_eq_some_getLast nS
  have head_ : endpoint (UpperChain T) true=some b := List.head?_eq_some_head nT
  obtain ⟨av,above⟩ := (endpoint_spec ..).mp tail_
  obtain ⟨bv,below⟩ := (endpoint_spec ..).mp head_
  have unique {x y : Point} (sx : x∈S) (ty : y∈T) : x.1≠y.1 := fun eq => Finset.disjoint_left.mp dis sx
    (gp.columns (Finset.mem_union_left T sx) (Finset.mem_union_right S ty) eq ▸ ty)
  by_cases gap : a.1<b.1
  · exact .inr ⟨a,b,.gap av bv gap above below,above,below,gap⟩
  left
  let u := max l.1 b.1
  let v := min r.1 a.1
  let f := roof (UpperChain S)
  let g := roof (UpperChain T)
  have la : l.1≤a.1 := above l ls
  have br : b.1≤r.1 := below r rt
  have uv : u≤v := max_le (le_min edge.2.2.1.le la) (le_min br (le_of_not_gt gap))
  have spanS {x} (hx : x∈Icc u v) : Spans (UpperChain S) x :=
    ⟨⟨l,mem_upperChain.mpr lv,(le_max_left ..).trans hx.1⟩,a,mem_upperChain.mpr av,hx.2.trans (min_le_right ..)⟩
  have spanT {x} (hx : x∈Icc u v) : Spans (UpperChain T) x :=
    ⟨⟨b,mem_upperChain.mpr bv,(le_max_right ..).trans hx.1⟩,r,mem_upperChain.mpr rv,hx.2.trans (min_le_left ..)⟩
  by_cases early : f u<g u
  · have ux : u=b.1 ∧ l.1<b.1 := by
      by_contra! bad
      have eq : u=l.1 := max_eq_left (le_of_not_gt (fun lt => bad (max_eq_right lt.le) |>.not_gt lt))
      have mem : (l.1,g u)∈upperClosure T := eq ▸ closure_iff_roof.mpr ⟨spanT ⟨le_rfl,uv⟩,le_rfl⟩
      have hi := upperVertex_top edge.1 (subT mem)
      have value : f u=l.2 := eq ▸ (RoofSite.vertex_height lv).symm
      linarith
    have bt := upperVertices_subset _ bv
    have ba : b.1<a.1 := lt_of_le_of_ne (le_of_not_gt gap) (unique (upperVertices_subset _ av) bt).symm
    have at_ : SideAt (UpperChain S) (UpperChain T) true (b.1,f b.1) :=
      ⟨b,head_,⟨⟨l,mem_upperChain.mpr lv,ux.2⟩,a,mem_upperChain.mpr av,ba⟩,by
        change f b.1<b.2;rw [RoofSite.vertex_height bv];simpa [ux.1] using early,rfl⟩
    exact ⟨⟨_,.leftRay⟩,.inr ⟨true,rfl,.inl at_⟩,ux.2,br⟩
  by_cases late : g v<f v
  · have vx : v=a.1 ∧ a.1<r.1 := by
      by_contra! bad
      have eq : v=r.1 := min_eq_left (le_of_not_gt (fun lt => bad (min_eq_right lt.le) |>.not_gt lt))
      have mem : (r.1,f v)∈upperClosure S := eq ▸ closure_iff_roof.mpr ⟨spanS ⟨uv,le_rfl⟩,le_rfl⟩
      have hi := upperVertex_top edge.2.1 (subS mem)
      have value : g v=r.2 := eq ▸ (RoofSite.vertex_height rv).symm
      linarith
    have ba : b.1<a.1 := lt_of_le_of_ne (le_of_not_gt gap) (unique (upperVertices_subset _ av) (upperVertices_subset _ bv)).symm
    have at_ : SideAt (UpperChain T) (UpperChain S) false (a.1,g a.1) :=
      ⟨a,tail_,⟨⟨b,mem_upperChain.mpr bv,ba⟩,r,mem_upperChain.mpr rv,vx.2⟩,by
        change g a.1<a.2;rw [RoofSite.vertex_height av];simpa [vx.1] using late,rfl⟩
    exact ⟨⟨_,.rightRay⟩,.inr ⟨false,rfl,.inr at_⟩,la,vx.2⟩
  let diff := fun x => g x-f x
  have cs : Continuous diff := (roof_continuous (upperChain_increasing T)).sub (roof_continuous (upperChain_increasing S))
  obtain ⟨w,win,root⟩ := intermediate_value_Icc uv cs.continuousOn (show 0∈Icc (diff u) (diff v) from
    ⟨sub_nonpos.mpr (le_of_not_gt early),sub_nonneg.mpr (le_of_not_gt late)⟩)
  let point : Point := (w,f w)
  have eq : g w=f w := sub_eq_zero.mp root
  have gs : Graph (edges (UpperChain S)) point := (graph_roof (upperChain_increasing S) point).mpr ⟨spanS win,rfl⟩
  have gt : Graph (edges (UpperChain T)) point := (graph_roof (upperChain_increasing T) point).mpr ⟨spanT win,eq.symm⟩
  have xs : l.1≠w := by
    intro same
    have ys := RoofSite.vertex_height lv
    have isL : point=l := Prod.ext same.symm (by change f w=l.2;rw [←same];exact ys.symm)
    exact no_partner_boundary gp ls (Finset.disjoint_left.mp dis ls) (isL ▸ (upperHull_iff_graph_or_ray _).mpr (.inl gt))
  have xr : r.1≠w := by
    intro same
    have ys := RoofSite.vertex_height rv
    have isR : point=r := Prod.ext same.symm (by change f w=r.2;rw [←eq,←same];exact ys.symm)
    have flipped : GeneralPosition (T∪S : Finset Point) := by rwa [Finset.union_comm]
    exact no_partner_boundary flipped rt (Finset.disjoint_left.mp dis.symm rt) (isR ▸ (upperHull_iff_graph_or_ray _).mpr (.inl gs))
  exact ⟨⟨point,.finite⟩,.inl ⟨rfl,gs,gt⟩,lt_of_le_of_ne ((le_max_left ..).trans win.1) xs,
    lt_of_le_of_ne (win.2.trans (min_le_left ..)) xr.symm⟩

end DCH.Merger.Physical.BridgeCode
