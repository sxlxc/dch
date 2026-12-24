module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Rim
import Mathlib.Tactic

/-! Every stationary payload entry is real. An interior padding vertex
would be visible on the combined hull and simultaneously covered by the
opposite lane. The two extreme vertices lie outside the working window. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}


open Set

private theorem prior_covered {S V : Finset Point} {H : Finset Shortcut}
    {l r : SiteEnd S V H} (arc : ContactBand.Prior S V l.point.1 r.point.1)
    {p : Point} (visible : p ∈ upperVertices S) (inside : p.1 ∈ Icc l.point.1 r.point.1) :
    p ∈ upperClosure V := by
  have end_ (d : SiteEnd S V H) (e : p.1 = d.point.1) : p ∈ upperClosure V := by
    have top := Historical.endpoint_mem d
    rw [discretize_exact] at top
    have same : p = d.point := Prod.ext e (by
      rw [RoofSite.vertex_height visible,e,Historical.site_height])
    exact same.symm ▸ (mem_clippedRegion.mp top).1
  rcases inside.1.eq_or_lt with eq|lo
  · exact end_ l eq.symm
  rcases inside.2.eq_or_lt with eq|hi
  · exact end_ r eq
  have covered := arc p.1 ⟨lo,hi⟩
  rw [←RoofSite.vertex_height visible] at covered
  exact covered

theorem keys (w : Work root I J K G u b flip p xs h f s out) : Refresh.Keys w := by
  intro z mem
  apply w.real_keys mem
  intro v mv
  by_contra virtual
  obtain ⟨τ,⟨ctx,_,_,_,_,_,order,_⟩,padding⟩ := (w.ordered.and (visible_padding I K (!b))).exists
  obtain ⟨l,r,lo,_,hi,low,high,inner⟩ := order.stationary_band mem
  obtain ⟨c,d,left,right,prior⟩ := ContactBand.prior_site ctx.w.faces.part.live order.aligned mem
  erw [Cursor.same_column ctx.fr.oldGP ctx.fr.oldDis ctx.fr.oldGP ctx.fr.oldDis left low,
    Cursor.same_column ctx.fr.oldGP ctx.fr.oldDis ctx.fr.oldGP ctx.fr.oldDis right high] at prior
  let S := ((painted τ J G).side (!b)).toFinset
  let V := ((painted τ I K).side b).toFinset
  have chain : ChainAt (w.data.lane (!b)) τ S := ctx.chains _
  have cover := List.mem_map_of_mem (f:=Loc.eval τ) mv
  rw [inner,closedPart,List.mem_filter,decide_eq_true_eq] at cover
  have vertex : v.eval τ ∈ upperVertices S := mem_upperChain.mp cover.1
  have inside : v.eval τ ∈ upperClosure V := prior_covered (l:=l) (r:=r) prior vertex cover.2
  have span := (ctx.fr.domain _ ⟨lo.trans cover.2.1,cover.2.2.trans hi⟩).1
  have old : (w.x.lane (!b)).map (Loc.eval τ) = UpperChain S := by
    rw [←w.post.model.other]
    exact chain.order
  have lane : (source I K (!b)).map (TaggedPoint.eval τ) = UpperChain S := by
    rw [←(before w).logical.sources,List.map_map]
    exact old
  have original : v ∈ w.x.lane (!b) := by
    obtain ⟨_,batch⟩ := order.opened
    obtain ⟨_,site,_,_,_,_,ch,_⟩ := batch.source mem
    obtain ⟨item,m,rfl⟩ := List.mem_map.mp site
    obtain ⟨archive,_,_⟩ := ctx.toSlab.archive m
    obtain ⟨_,graph⟩ := (frontSource w.post).graph
    rw [ch.payload.1] at mv
    exact ((graph.resident (!b)).trees item archive).1.subset mv
  have top := padding v (by rw [←(before w).logical.sources];exact List.mem_map_of_mem original)
    virtual (by rw [lane];exact upperChain_increasing _) (by rw [lane];exact span)
  have sub : upperClosure V ⊆ upperClosure (painted τ I K).points := by
    apply upperClosure_mono
    intro q mq
    exact Tie.side_in (List.mem_toFinset.mp mq)
  have exposed : v.eval τ ∈ upperVertices (painted τ I K).points := mem_upperChain.mp top
  have other : v.eval τ ∈ upperVertices V :=
    ⟨inside,fun a ha b hb e => exposed.2 (sub ha) (sub hb) e⟩
  exact Finset.disjoint_left.mp ctx.fr.oldDis (upperVertices_subset _ vertex)
    (upperVertices_subset _ other)

end DCH.Unified.Merger.PhysMergerFinal.Finish
