module

public import DCH.Merger.ReverseSite
public import DCH.Merger.ClassifyEquality
import Mathlib.Tactic

/-! Exact reporting on ordinary positive-width sites. A phase-I certificate
does not omit a transverse meeting in the interior of a normal slab.
The proof uses general position of the original inputs before clipping. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay

variable {S T U : Finset Point} {H : Finset Shortcut}

theorem edge_roof {a b : Point} (e : Adjacent (upperVertices S) a b) {x : ℝ} (span : x ∈ Icc a.1 b.1) :
    roof (UpperChain S) x = edgeHeight a b x := by
  have mem : (x,edgeHeight a b x) ∈ upperClosure S := (mem_upperClosure_over_edge e span).mpr le_rfl
  have h := closure_iff_roof.mp mem
  exact (upperEdge_support e (x,roof (UpperChain S) x) (closure_iff_roof.mpr ⟨h.1,le_rfl⟩)).antisymm h.2

private theorem cannot_touch_from_below {a b c d : Point} {lo hi : ℝ} {p : Point}
    (ab : Adjacent (upperVertices S) a b) (cd : Adjacent (upperVertices T) c d)
    (ax : p.1 ∈ Ioo a.1 b.1) (cx : p.1 ∈ Ioo c.1 d.1) (same : edgeHeight a b p.1 = edgeHeight c d p.1)
    (slopes : edgeSlope a b ≠ edgeSlope c d) (range : p.1 ∈ Ioo lo hi)
    (below : ∀ x ∈ Icc lo hi, roof (UpperChain S) x ≤ roof (UpperChain T) x) : False := by
  let l := max lo (max a.1 c.1)
  let r := min hi (min b.1 d.1)
  have left : l < p.1 := max_lt range.1 (max_lt ax.1 cx.1)
  have right : p.1 < r := lt_min range.2 (lt_min ax.2 cx.2)
  have le (x) (h : x ∈ Icc l r) : edgeHeight a b x ≤ edgeHeight c d x := by
    have lim := below x ⟨(le_max_left ..).trans h.1,h.2.trans (min_le_left ..)⟩
    rwa [edge_roof ab ⟨(le_max_left _ _).trans ((le_max_right ..).trans h.1),
      h.2.trans ((min_le_right ..).trans (min_le_left ..))⟩,
      edge_roof cd ⟨(le_max_right _ _).trans ((le_max_right ..).trans h.1),
      h.2.trans ((min_le_right ..).trans (min_le_right ..))⟩] at lim
  have h₁ := le l ⟨le_rfl,(left.trans right).le⟩
  have h₂ := le r ⟨(left.trans right).le,le_rfl⟩
  unfold edgeHeight at h₁ h₂ same
  rcases lt_or_gt_of_ne slopes with sl|sl
  · nlinarith [mul_pos (sub_pos.mpr sl) (sub_pos.mpr left)]
  · nlinarith [mul_pos (sub_pos.mpr sl) (sub_pos.mpr right)]

private theorem inner_not_extreme {z : Point} {x : ℝ} (earlier : InnerSpan (UpperChain S) x) (col : z.1=x)
    {left : Bool} (edge : if left then ∀ p ∈ S, z.1 ≤ p.1 else ∀ p ∈ S, p.1 ≤ z.1) : False := by
  obtain ⟨⟨a,ha,ax⟩,b,hb,bx⟩ := earlier
  cases left with
  | false => exact bx.not_ge ((edge b (upperVertices_subset _ (mem_upperChain.mp hb))).trans_eq col)
  | true => exact ax.not_ge (col ▸ edge a (upperVertices_subset _ (mem_upperChain.mp ha)))

theorem no_interior_meeting {lo hi} (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (below : ∀ x ∈ Icc lo hi, roof (UpperChain S) x ≤ roof (UpperChain T) x)
    {p : Point} (x : p.1 ∈ Ioo lo hi) (spanS : InnerSpan (UpperChain S) p.1) (spanT : InnerSpan (UpperChain T) p.1)
    (a : p ∈ upperHull S) (b : p ∈ upperHull T) : False := by
  rcases classify_equality gp dis a b with g|g
  · cases g with
    | finite a b c d ab cd ax cx ay cy sl =>
      exact cannot_touch_from_below ab cd ax cx (ay.symm.trans cy) sl x below
    | side _ _ _ _ _ _ _ _ col _ edge => exact inner_not_extreme spanT col edge
  · cases g with
    | finite c d a b cd ab cx ax cy ay sl =>
      exact cannot_touch_from_below ab cd ax cx (ay.symm.trans cy) sl.symm x below
    | side _ _ _ _ _ _ _ _ col _ edge => exact inner_not_extreme spanS col edge

namespace Band

def endpoints : Band S T H → List (EdgeEquality S T H)
  | .normal (.equality a) (.equality b) => [a,b]
  | .normal (.selected _) (.equality b) => [b]
  | .normal (.equality a) (.selected _) => [a]
  | .normal (.selected _) (.selected _) => []
  | .inverted a b => [a,b]

theorem Tiles.covers {lo hi : ℝ} {bs : List (Band S T H)} (h : Tiles lo hi bs) {x : ℝ} (pos : lo < hi)
    (range : x ∈ Icc lo hi) : ∃ b ∈ bs, x ∈ Icc b.lo b.hi := by
  induction bs generalizing lo with
  | nil => exact (pos.ne (show lo = hi from h)).elim
  | cons a bs ih =>
    obtain ⟨eq,width,tail⟩ := h
    by_cases inside : x ≤ a.hi
    · exact ⟨a,by simp,eq ▸ range.1,inside⟩
    · have gt := lt_of_not_ge inside
      obtain ⟨b,hb,hx⟩ := ih tail (gt.trans_le range.2) ⟨gt.le,range.2⟩
      exact ⟨b,List.mem_cons_of_mem _ hb,hx⟩

end Band

/-- Every meeting in a positive-width sound band is one of its stored
equality endpoints. The opposing strict slopes exclude a contact inside a
normal tangent or boundary slab. -/
theorem Band.reports {lo hi} (b : Band S T H) (geom : b.Sound U)
    (model : RoofSite S T U H lo hi) (bounds : lo ≤ b.lo ∧ b.hi ≤ hi)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (spans : ∀ x ∈ Icc lo hi, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {z : Point} (range : z.1 ∈ Icc b.lo b.hi) (frontS : z ∈ upperHull S) (frontT : z ∈ upperHull T) :
    ∃ e ∈ b.endpoints, e.point=z := by
  have col : z.1 ∈ Icc lo hi := ⟨bounds.1.trans range.1,range.2.trans bounds.2⟩
  let lower := fun (X : Finset Point) (h : z ∈ upperHull X) (dom : InnerSpan (UpperChain X) z.1) =>
    (closure_iff_roof.mp ((isClosed_upperClosure X).closure_eq ▸ h.1)).2.antisymm
      (le_of_not_gt (fun lt => h.2 (interior_iff_roof.mpr ⟨dom,lt⟩)))
  have hs := lower S frontS (spans _ col).1
  have inner := (isClosed_upperClosure S).closure_eq ▸ frontS.1
  have hz := model.frontier_height ((front_unchanged cuts inner).mpr frontT) col
  have eqPoint (e : EdgeEquality S T H) (eq : e.point.1=z.1) : e.point=z :=
    Prod.ext eq (e.height.trans ((congrArg (roof (UpperChain S)) eq).trans hs.symm))
  have noSel (c : PointCertificate S T H) (eq : c.origin.1=z.1) : False := by
    have same := Prod.ext eq ((RoofSite.vertex_height c.rays.vertex).trans
      ((congrArg (roof (UpperChain S)) eq).trans hs.symm))
    exact frontT.2 ((clipped_classification cuts inner).2.mp (same ▸ c.inside))
  cases b with
  | inverted e f =>
    rcases range.1.eq_or_lt with eq|lt
    · exact ⟨e,by simp [Band.endpoints],eqPoint e eq⟩
    rcases range.2.eq_or_lt with eq|gt
    · exact ⟨f,by simp [Band.endpoints],eqPoint f eq.symm⟩
    exact ((geom z.1 ⟨lt,gt⟩).ne (hz.symm.trans hs)).elim
  | normal a b =>
    have inside := geom.2
    rcases range.1.eq_or_lt with eq|lt
    · cases a with
      | selected c => exact (noSel c eq).elim
      | equality e => exact ⟨e,by cases b <;> simp [Band.endpoints],eqPoint e eq⟩
    rcases range.2.eq_or_lt with eq|gt
    · cases b with
      | selected c => exact (noSel c eq.symm).elim
      | equality e => exact ⟨e,by cases a <;> simp [Band.endpoints],eqPoint e eq.symm⟩
    apply False.elim (no_interior_meeting gp dis (lo := a.point.1) (hi := b.point.1) ?_ ⟨lt,gt⟩
      (spans _ col).1 (spans _ col).2 frontS frontT)
    intro x range
    have dom : x ∈ Icc lo hi := ⟨bounds.1.trans range.1,range.2.trans bounds.2⟩
    have low : (x,roof (UpperChain S) x) ∈ upperClosure U := closure_iff_roof.mpr ⟨model.span dom,inside x range⟩
    rw [model.clipped] at low
    exact (closure_iff_roof.mp (mem_clippedRegion.mp low).1).2

/-- The list of equality handles of the phase-I output, modulo duplication
at adjacent endpoints, is exactly the original two-boundary intersection
on the slab. -/
theorem PhaseRun.exact_equalities {W : EdgeWindows S U} {read : ℝ → SiteInput S}
    {p q : SiteEnd S T H} {xs s bands n} (run : PhaseRun read W p q xs s bands n)
    (model : RoofSite S T U H p.point.1 q.point.1) (width : p.point.1 < q.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T))
    (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (spans : ∀ x ∈ Icc p.point.1 q.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    {z : Point} (col : z.1 ∈ Icc p.point.1 q.point.1) :
    (∃ e ∈ bands.flatMap Band.endpoints, e.point=z) ↔ z ∈ upperHull S ∧ z ∈ upperHull T := by
  constructor
  · rintro ⟨e,_,rfl⟩
    exact ⟨e.front,(front_unchanged cuts e.inner).mp e.facing⟩
  rintro ⟨frontS,frontT⟩
  obtain ⟨tile,geom⟩ := run.certificate model
  obtain ⟨b,inB,range⟩ := tile.covers width col
  have bounds := tile.in_range.2 _ inB
  obtain ⟨e,he,eq⟩ := b.reports (geom _ inB) model ⟨bounds.1,bounds.2.2⟩ cuts gp dis spans range frontS frontT
  exact ⟨e,List.mem_flatMap.mpr ⟨b,inB,he⟩,eq⟩

end DCH.Merger
