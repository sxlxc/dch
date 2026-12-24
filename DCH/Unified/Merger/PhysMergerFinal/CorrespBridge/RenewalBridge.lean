module
public import DCH.Unified.Merger.DisjointCoreBack.Spacing
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.ArchiveMarkers
public import DCH.Unified.Merger.PhysMergerFinal.CorrespBridge.GapBridge
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
open Set Filter DCH.Merger DisjointCore DisjointCoreBack PerturbCmp Historical GuardIndex
open MergerBands
open scoped Classical

theorem bandCoverage_of_archive_fields {w : Renew.Window} {x old : Data} {t : Params}
    {I J : Inputs} {b : Bool} (a : Band w x t J b)
    (exteriorPrior : externalCuts t a.exterior ⊆ old.family t b)
    (localPrior : a.prior ⊆ old.family t b)
    (away : ∀ g ∈ a.gaps, ∀ k ∈ externalCuts t a.exterior,
      Disjoint g.slab (k.extent (upperClosure (J.side b).toFinset)))
    {Q : Finset (PointCertificate (J.side (!b)).toFinset (J.side b).toFinset (x.family t b))}
    {X : Finset (EdgeEquality (J.side (!b)).toFinset (J.side b).toFinset (x.family t b))}
    (origins : Q.image PointCertificate.origin =
      archiveOrigins t ((x.archive (!b)).filter fun z => z.owner.isNone))
    (cross : ∀ e : EdgeEquality (J.side (!b)).toFinset (J.side b).toFinset (x.family t b),
      e.point ∈ X.image EdgeEquality.point)
    {P : Finset (PointCertificate (I.side (!b)).toFinset (I.side b).toFinset (old.family t b))}
    {Y : Finset (EdgeEquality (I.side (!b)).toFinset (I.side b).toFinset (old.family t b))}
    (oldOrigins : P.image PointCertificate.origin =
      archiveOrigins t ((old.archive (!b)).filter fun z => z.owner.isNone))
    (oldCross : ∀ e : EdgeEquality (I.side (!b)).toFinset (I.side b).toFinset (old.family t b),
      e.point ∈ Y.image EdgeEquality.point)
    (window : LocalGapWindow (I.side b).toFinset (J.side b).toFinset (old.family t b)
      (x.family t b) (fields P Y) (fields Q X)
      (forwardZone (I.side (!b)).toFinset (I.side b).toFinset (old.family t b))
      (forwardZone (J.side (!b)).toFinset (J.side b).toFinset (x.family t b)) a.gaps) :
    a.Coverage old I := by
  refine ⟨exteriorPrior,localPrior,away,Q,X,origins,cross,?_⟩
  intro R U otherOrigins otherCross
  rw [← fields_eq_of_origins (oldOrigins.trans otherOrigins.symm) oldCross otherCross]
  exact window.frame

theorem bandCoverage_of_local_window {w : Renew.Window} {x old : Data} {t : Params}
    {I J : Inputs} {b : Bool} (a : Band w x t J b)
    (prior : Certificate t I old)
    (exteriorPrior : externalCuts t a.exterior ⊆ old.family t b)
    (localPrior : a.prior ⊆ old.family t b)
    (away : ∀ g ∈ a.gaps, ∀ k ∈ externalCuts t a.exterior,
      Disjoint g.slab (k.extent (upperClosure (J.side b).toFinset)))
    {Q : Finset (PointCertificate (J.side (!b)).toFinset (J.side b).toFinset (x.family t b))}
    {X : Finset (EdgeEquality (J.side (!b)).toFinset (J.side b).toFinset (x.family t b))}
    (origins : Q.image PointCertificate.origin =
      archiveOrigins t ((x.archive (!b)).filter fun z => z.owner.isNone))
    (cross : ∀ e : EdgeEquality (J.side (!b)).toFinset (J.side b).toFinset (x.family t b),
      e.point ∈ X.image EdgeEquality.point)
    (window : ∀ F, SpliceView.SpacedOn (I.side b).toFinset (old.family t b) F
        (forwardZone (I.side (!b)).toFinset (I.side b).toFinset (old.family t b)) →
      (∃ (P : Finset (PointCertificate (I.side (!b)).toFinset (I.side b).toFinset (old.family t b)))
        (Y : Finset (EdgeEquality (I.side (!b)).toFinset (I.side b).toFinset (old.family t b))),
        P.image PointCertificate.origin =
          archiveOrigins t ((old.archive (!b)).filter fun z => z.owner.isNone) ∧
        (∀ e : EdgeEquality (I.side (!b)).toFinset (I.side b).toFinset (old.family t b),
          e.point ∈ Y.image EdgeEquality.point) ∧ F = fields P Y) →
      LocalGapWindow (I.side b).toFinset (J.side b).toFinset (old.family t b) (x.family t b) F
        (fields Q X) (forwardZone (I.side (!b)).toFinset (I.side b).toFinset (old.family t b))
        (forwardZone (J.side (!b)).toFinset (J.side b).toFinset (x.family t b)) a.gaps) :
    a.Coverage old I := by
  have spacing := (prior.directions (!b)).spaced
  rw [Bool.not_not] at spacing
  obtain ⟨P,Y,oldOrigins,oldCross,spaced⟩ := spacing
  exact bandCoverage_of_archive_fields a exteriorPrior localPrior away origins cross oldOrigins oldCross
    (window (fields P Y) spaced ⟨P,Y,oldOrigins,oldCross,rfl⟩)

theorem renewal_of_bands {p : Plan} {old y : Data} {I J : Inputs}
    {K G : Finset Point} {t : Params}
    (legal : (painted t I K).Legal)
    (shrink : ∀ b, upperClosure ((painted t J G).side b).toFinset ⊆
      upperClosure ((painted t I K).side b).toFinset)
    (bands : ∀ b, Band (p.band b) y t (painted t J G) b)
    (cover : ∀ b, (bands b).Coverage old (painted t I K)) :
    Renewal p old y (painted t I K) (painted t J G) t :=
  ⟨legal,shrink,fun b => ⟨bands b,cover b⟩⟩

theorem renewal_eventually_of_bands {p : Plan} {old y : Data} {I J : Inputs}
    {K G : Finset Point}
    (legal : ∀ᶠ t in levels, (painted t I K).Legal)
    (shrink : ∀ᶠ t in levels, ∀ b, upperClosure ((painted t J G).side b).toFinset ⊆
      upperClosure ((painted t I K).side b).toFinset)
    (west : ∀ᶠ t in levels, ∃ a : Band (p.band false) y t (painted t J G) false,
      a.Coverage old (painted t I K))
    (east : ∀ᶠ t in levels, ∃ a : Band (p.band true) y t (painted t J G) true,
      a.Coverage old (painted t I K)) :
    ∀ᶠ t in levels, Renewal p old y (painted t I K) (painted t J G) t := by
  filter_upwards [legal,shrink,west,east] with t ok sub l r
  refine ⟨ok,sub,?_⟩
  intro b
  cases b
  · exact l
  · exact r

end DCH.Unified.Merger.PhysMergerFinal.CorrespBridge
