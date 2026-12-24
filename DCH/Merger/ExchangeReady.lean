module

public import DCH.Merger.ExchangeBoundary
public import DCH.Merger.ArchiveSpace
import Mathlib.Tactic

/-! A reusable certificate for a strip bounded by two proper crossings.
Reorienting it preserves the order and identity of all saved searches,
the next-call marker conditions, the credit bound and the space bound. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex
open scoped Classical

namespace Exchange
variable {S T : Finset Point} {G K : Finset Shortcut}
  {table : CandidateTable S} {other : CandidateTable T}
local notation "P" => SiteEnd S T G
local notation "Q" => SiteEnd T S K
local notation "X" => EdgeEquality S T G
local notation "Y" => EdgeEquality T S K
local notation "A" => discretize T G
local notation "B" => discretize S K

structure Ready {a b : P} (s : Sites table a b) (r : Opposite (K:=K) other s.bands) : Prop where
  boundaries : Braced a b K
  forward : SpliceView.SpacedOn T G (fields s.certs s.equalities) (forwardZone S T G)
  reverse : SpliceView.SpacedOn S K (fields r.selections r.crossings) (reverseZone S T G)

structure Reoriented {a b : P} {c d : Q} (s : Sites table a b)
    (r : Opposite (K:=K) other s.bands) (t : Sites other c d)
    (u : Opposite (K:=G) table t.bands) : Prop extends Swapped s r t u where
  low : c.point=a.point
  high : d.point=b.point
  valid : Ready t u

variable {a b : SiteEnd S T G} {c d : SiteEnd T S K}
    {s : Sites table a b} {r : Opposite (K:=K) other s.bands}
    {t : Sites other c d} {u : Opposite (K:=G) table t.bands}

theorem Ready.turn (ok : Ready s r) :
    ∃ (c d : Q) (t : Sites other c d) (u : Opposite (K:=G) table t.bands), Reoriented s r t u := by
  obtain ⟨e,f,x,y,rfl,rfl,w,before,after⟩ := ok.boundaries
  obtain ⟨t,u,sw⟩ := Exchange.turn w.toGeometry s r w.lo w.hi
  obtain ⟨left,right⟩ := w.swapped_spacing sw ok.forward ok.reverse
  refine ⟨_,_,t,u,sw,w.lo,w.hi,⟨⟨x,y,e,f,rfl,rfl,w.flip,?_,?_⟩,left,right⟩⟩
  · simpa only [SiteEnd.point,w.lo,w.hi] using after
  · simpa only [SiteEnd.point,w.lo,w.hi] using before

theorem Ready.geometry (ok : Ready s r) : Geometry S T G K := by
  obtain ⟨_,_,_,_,_,_,w,_⟩ := ok.boundaries
  exact w.toGeometry

theorem Ready.domain (ok : Ready s r) :
    ∀z∈Icc a.point.1 b.point.1,InnerSpan (UpperChain S) z ∧ InnerSpan (UpperChain T) z := by
  obtain ⟨_,_,_,_,rfl,rfl,w,_⟩ := ok.boundaries
  exact w.domains

theorem Ready.covers (ok : Ready s r) :
    ∀ i : X, i.point.1∈Icc a.point.1 b.point.1 := by
  obtain ⟨_,_,_,_,_,_,_,reach,_⟩ := ok.boundaries
  exact reach

theorem Ready.markers (ok : Ready s r) :
    ∀z∈fields r.selections r.crossings,z∈MarkerGap.selectedMarkers r.selections ∨ ∃e : X,e.point=z :=
  s.reverse_markers r (RoofSite.on_domains ok.geometry.gp ok.geometry.dis ok.geometry.front ok.domain)
    ok.geometry.front ok.geometry.back (fun z h => (ok.domain z h).1)

theorem Ready.space (ok : Ready s r) (csp : ℕ) :
    ArchiveSpace.volume s r≤12*(S.card+T.card) ∧
    archivePotential S T s.selected (r.selections.image PointCertificate.origin) s.energy r.energy csp≤
      (68+7*(csp+3))*(S.card+T.card) :=
  ArchiveSpace.linear s r ok.geometry.gp ok.geometry.dis ok.geometry.front ok.geometry.back ok.domain csp

theorem Reoriented.account (out : Reoriented s r t u) (old : Ready s r) :
    t.selected=r.selections.image PointCertificate.origin ∧
    u.selections.image PointCertificate.origin=s.selected ∧
    t.energy≤r.energy ∧ u.energy=s.energy := by
  obtain ⟨_,_,_,_,rfl,rfl,_⟩ := old.boundaries
  obtain ⟨_,_,_,_,rfl,rfl,_⟩ := out.valid.boundaries
  have labels := out.toSwapped.selections
  refine ⟨by rw [←cert_origins,labels.1],by rw [labels.2,cert_origins],?_,?_⟩
  · rw [←credit_inside,←credit_outside,out.forward]
    exact credit_active _
  · rw [←credit_inside,←credit_outside,out.reverse]

theorem Reoriented.paid (out : Reoriented s r t u) (old : Ready s r) (csp : ℕ) :
    archivePotential T S t.selected (u.selections.image PointCertificate.origin) t.energy u.energy csp≤
      archivePotential S T s.selected (r.selections.image PointCertificate.origin) s.energy r.energy csp := by
  obtain ⟨_,_,_,_,rfl,rfl,_⟩ := old.boundaries
  obtain ⟨_,_,_,_,rfl,rfl,_⟩ := out.valid.boundaries
  exact out.toSwapped.reserve csp

end Exchange

end DCH.Merger
