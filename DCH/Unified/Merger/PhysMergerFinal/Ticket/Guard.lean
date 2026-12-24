module
public import DCH.Merger.MarkerScheduleZone
public import DCH.Merger.ReestablishExtension
public import DCH.Unified.Merger.DisjointCoreWindow.HistoricalBracket
import Mathlib.Tactic

/-! Fresh contacts lie strictly inside the updated interval. At either end of the interval the old face is a selected vertex or an existing intersection. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open scoped Classical
set_option maxHeartbeats 800000

open DCH.Merger Overlay DisjointCore DisjointCoreWindow PerturbCmp

open Set
variable {S T U V : Finset Point} {H : Finset Shortcut}
  {a : SiteBand S T H} {bs : List (SiteBand S T H)}
  {d : Bool} {z : Point} {c : EdgeEquality S T H}


open Historical GuardIndex

theorem guard_old (g : SiteEnd S V H) (old : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure V))
    (fresh : c.point ∉ upperHull V) : c.point.1 ≠ g.point.1 := by
  cases g with
  | selected a => exact (c.no_vertex a.rays.vertex).symm
  | equality f =>
    intro eq
    have same : c.point = f.point :=
      Prod.ext eq (c.height.trans ((congrArg (roof (UpperChain S)) eq).trans f.height.symm))
    apply fresh
    rw [same]
    exact (front_unchanged old f.inner).mp f.facing

variable {τ : Params} {L : Finset Shortcut} {ss us : List SiteData} {view : SpliceView}
  {l r : Point} {own : SpliceView.AnchorOwners view}

theorem guard_range (ctx : History.Guarded τ S V T H L ss us view l r own)
    (hulls : z ∈ upperHull S ∩ upperHull T)
    (new : z ∉ upperHull V) :
    z.1 ∈ Ioo ctx.faces.p.point.1 ctx.faces.q.point.1 := by
  have inside : ¬view.Outside z.1 := by
    intro outside
    have old : z ∈ upperHull V ↔ z ∈ upperHull T := by
      simpa [clippedRegion,upperHull] using (ctx.facts.valid.outside_clipped ∅ (p:=z) outside).2.2
    exact new (old.mpr hulls.2)
  have lo : l.1 ≤ z.1 := le_of_not_gt fun gt => inside (.inl ⟨_,ctx.facts.west,gt⟩)
  have hi : z.1 ≤ r.1 := le_of_not_gt fun gt => inside (.inr ⟨_,ctx.facts.east,gt⟩)
  have pos : z.1 ∈ Icc ctx.pair.e.point.1 ctx.pair.f.point.1 :=
    ⟨ctx.faces.low.1.trans lo,hi.trans ctx.faces.high.2⟩
  have spans := ctx.faces.domains z.1 pos
  have cuts := fun k m => (ctx.facts.cuts k m).shrink Set.Subset.rfl ctx.facts.shrink
  have model := RoofSite.on_domains ctx.facts.gp ctx.facts.dis cuts ctx.faces.domains
  have insideS : z ∈ upperClosure S := (isClosed_upperClosure _).closure_eq ▸ hulls.1.1
  have height : z.2 = roof (UpperChain S) z.1 :=
    (closure_iff_roof.mp insideS).2.antisymm
      (le_of_not_gt fun lt => hulls.1.2 (interior_iff_roof.mpr ⟨spans.1,lt⟩))
  have above := model.frontier_height ((front_unchanged cuts insideS).mpr hulls.2) pos
  have fw : z.1 ∈ forwardZone S T H :=
    height.symm.trans_le above.le
  obtain ⟨e,rfl⟩ := model.equality_record ⟨pos,height,above⟩
  have left := lt_of_le_of_ne lo (opposite_avoids e
    (ctx.facts.valid.anchor_present (.inl ctx.facts.west)).2 spans.2 ctx.facts.gp ctx.facts.dis cuts).symm
  have right := lt_of_le_of_ne hi (opposite_avoids e
    (ctx.facts.valid.anchor_present (.inr ctx.facts.east)).2 spans.2 ctx.facts.gp ctx.facts.dis cuts)
  obtain ⟨u,_,m,lu,_⟩ := ctx.faces.part.left_margin ctx.faces.low.1 ctx.faces.first
  obtain ⟨v,_,n,hv,_⟩ := ctx.faces.part.right_margin ctx.faces.high.2 ctx.faces.last
  have uw : u.point.1 < e.point.1 := ((owner_before false u).trans lu).trans_lt left
  have ve : e.point.1 < v.point.1 :=
    right.trans_le (hv.trans (neg_le_neg_iff.mp (owner_before true v)))
  refine ⟨lt_of_le_of_ne ?_ (guard_old _ ctx.facts.cuts new).symm,
    lt_of_le_of_ne ?_ (guard_old _ ctx.facts.cuts new)⟩
  · exact le_of_not_gt fun gt => m.negative ctx.facts.shrink (model.span pos) ⟨uw,gt⟩ fw
  exact le_of_not_gt fun gt => n.negative ctx.facts.shrink (model.span pos) ⟨gt,ve⟩ fw

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
