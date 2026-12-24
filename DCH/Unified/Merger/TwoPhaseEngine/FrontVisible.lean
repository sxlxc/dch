module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactClipped
public import DCH.Unified.Merger.TwoPhaseEngine.FrontPaths
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Name)
open PerturbCmp Overlay Filter Set
open scoped Classical

namespace Contact
variable {S T : Finset Point} {H : Finset Shortcut} {lo hi : ℝ}

/-- The machine can name both original locators even when the piece
between the actual clipping points occupies only part of their edge. -/
structure CrossingData (x : Data) (sd : Bool) (τ : Params) (T : Finset Point)
    (H : Finset Shortcut) (point : Point) (loc : Point → Loc) : Prop where
  clear : ∀ k ∈ H, point.2 < k.height point.1
  piece : ∃ u v a b, Adjacent (upperVertices T) u v ∧ point.1 ∈ Ioo u.1 v.1 ∧
    point ∈ openSegment ℝ u v ∧ VisiblePiece T H u v point a b ∧
    DisjointCoreCreate.Bridge.Consecutive (x.lane sd) (loc u) (loc v) ∧
    (loc u).eval τ = u ∧ (loc v).eval τ = v

theorem AccessPath.crossing {x : Data} {sd : Bool} {τ : Params} {f : Heap} {loc : Point → Loc}
    (path : AccessPath x sd f τ T H loc) (lane : Refine.LaneAccess x sd f τ T)
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (model : RoofSite S T (discretize T H) H lo hi)
    (e : EdgeEquality S T H) (range : e.point.1 ∈ Icc lo hi)
    (clear : ∀ k ∈ H, e.point.2 < k.height e.point.1) :
    CrossingData x sd τ T H e.point loc := by
  have front := (front_unchanged cuts e.inner).mp e.facing
  have span := (discretize_innerSpan _).mp (model.outerSpan _ range)
  have m : e.point ∈ upperClosure T := (isClosed_upperClosure T).closure_eq ▸ front.1
  have top := (closure_iff_roof.mp m).2.antisymm
    (le_of_not_gt fun lt => front.2 (interior_iff_roof.mpr ⟨span,lt⟩))
  have miss (v : Point) (mv : v ∈ upperVertices T) : e.point ≠ v := by
    intro eq
    have p : e.point ∈ T := eq.symm ▸ upperVertices_subset _ mv
    exact no_partner_boundary (S:=T) (T:=S) (by rw [Finset.union_comm];exact gp) p
      (Finset.disjoint_left.mp dis.symm p) e.front
  obtain ⟨⟨l,ml,ll⟩,r,mr,rr⟩ := span
  obtain ⟨u,v,edge,_,_,low,high⟩ := exists_adjacent_transition
    (mem_upperChain.mp ml) (mem_upperChain.mp mr) (ll.trans rr)
    (fun z => z.1 ≤ e.point.1) (fun z => e.point.1 < z.1) ll.le rr.not_ge
    (fun _ _ _ => le_or_gt _ _)
  have left := lt_of_le_of_ne low fun eq => miss _ edge.1
    (Prod.ext eq.symm (by rw [top,RoofSite.vertex_height edge.1,eq]))
  have hit := mem_openSegment_of_edgeHeight left high (top.trans (edge_roof edge ⟨low,high.le⟩))
  have off : e.point ∉ ClippedChain T H :=
    fun h => miss _ (extreme_of_strict_cuts (convex_upperClosure T) h clear) rfl
  obtain ⟨a,b,piece⟩ := clipped_edge off model range edge (openSegment_subset_segment ℝ _ _ hit)
  refine ⟨clear,u,v,a,b,edge,⟨left,high⟩,hit,piece,?_,(path.onLane _ edge.1).2,
    (path.onLane _ edge.2.1).2⟩
  obtain ⟨p,q,pair,rfl,rfl⟩ := DisjointCoreCreate.Bridge.from_adjacent lane.chain.order edge
  rw [path.inverse _ pair.mem.1,path.inverse _ pair.mem.2]
  exact pair
end Contact

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

include post
theorem front_visible (legal : J.Legal) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side (!b)).toFinset
      let T := ((painted τ J G).side b).toFinset
      let H := x.family τ b
      ∀ loc, Contact.AccessPath data b ext τ T H loc →
        ∀ lo hi, RoofSite S T (discretize T H) H lo hi →
        ∀ e : EdgeEquality S T H, e.point.1 ∈ Icc lo hi →
          Contact.CrossingData data b τ T H e.point loc := by
  filter_upwards [Stage2Input.ofPostFront post legal,front_access post legal,post.model.exact] with τ input lane now
  obtain ⟨d,_⟩ := input
  intro S T H loc path l r model e range
  have fr := d.fr
  apply path.crossing (lane _) fr.gp fr.dis
    (fun k m => (fr.cuts k m).shrink Subset.rfl fr.shrink) model e range
  have facing := (front_unchanged (fun k m => (fr.cuts k m).shrink Subset.rfl fr.shrink)
    e.inner).mp e.facing
  have mem := fr.shrink (show e.point ∈ upperClosure T by
    rw [←(isClosed_upperClosure T).closure_eq];exact facing.1)
  have off : e.point ∉ ((painted τ I K).side b).toFinset := by
    intro bad
    exact no_partner_boundary (S:=((painted τ I K).side b).toFinset) (T:=S)
      (by rw [Finset.union_comm];exact fr.oldGP) bad (Finset.disjoint_left.mp fr.oldDis.symm bad) e.front
  intro k mk
  have le := (mem_clippedRegion.mp ((clipped_classification fr.cuts e.inner).1.mpr mem)).2 k mk
  exact le.lt_of_ne fun eq => by
    have col : e.point.1 ∈ k.extent (upperClosure ((painted τ I K).side b).toFinset) := by
      change (e.point.1,k.height e.point.1) ∈ upperClosure ((painted τ I K).side b).toFinset
      rwa [←eq,Prod.mk.eta]
    have eqS := (now (!b)).2.1
    rw [post.model.other] at eqS
    have prev := (d.cert.directions b).strictLocal k mk
    erw [←(d.cert.directions (!b)).source, eqS] at prev
    rcases prev _ e.inner col with lt|⟨h,m⟩|⟨h,m⟩
    · exact lt.ne eq
    · exact off (h.symm ▸ m)
    exact off (h.symm ▸ m)

end DCH.Unified.Merger.TwoPhaseEngine
