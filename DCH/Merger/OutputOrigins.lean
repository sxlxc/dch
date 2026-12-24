module

public import DCH.Merger.PayloadInitial
import Mathlib.Tactic

/-! Read reported selection coordinates from the normal bands' actual
endpoint handles. Temporary reversed cuts and inverted bands carry none. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "B" => SiteBand S T H

def SiteBand.names : B → List C
  | .ordinary (.normal p q) => p.names++q.names
  | _ => []

def siteOrigins (F : List B) : Finset Point := ((F.flatMap SiteBand.names).map PointCertificate.origin).toFinset

theorem siteOrigins_append (F G : List B) : siteOrigins (F++G)=siteOrigins F ∪ siteOrigins G := by
  simp only [siteOrigins,List.flatMap_append,List.map_append,List.toFinset_append]

theorem packed_names (F : List (StoredBand S T H)) :
    ((F.map StoredBand.band).map SiteBand.ordinary).flatMap SiteBand.names=F.flatMap StoredBand.names := by
  induction F with
  | nil => rfl
  | cons b F ih => cases b <;> simp only [List.map_cons,List.flatMap_cons,ih,StoredBand.band,StoredBand.names,SiteBand.names]

theorem packed_origins (F : List (StoredBand S T H)) :
    siteOrigins ((F.map StoredBand.band).map SiteBand.ordinary)=storedOrigins F := by
  simp only [siteOrigins,packed_names,storedOrigins]

theorem reversed_prepend (a b : ReverseEnd S T H) (F : List B) :
    siteOrigins (.reversed a b :: F)=siteOrigins F := by simp only [siteOrigins,List.flatMap_cons,SiteBand.names,List.nil_append]

theorem reversed_append (F : List B) (a b : ReverseEnd S T H) : siteOrigins (F++[.reversed a b])=siteOrigins F := by
  simp [siteOrigins,SiteBand.names]

theorem selected_events_append (xs ys : List (PhaseEvent S T H)) :
    PhaseEvent.selections (xs++ys)=PhaseEvent.selections xs ∪ PhaseEvent.selections ys := by
  simp only [PhaseEvent.selections,List.filterMap_append,List.toFinset_append]

theorem mem_siteOrigins {z : Point} {F : List B} : z∈siteOrigins F ↔
    ∃ (p q : SiteEnd S T H) (c : C), SiteBand.ordinary (.normal p q)∈F ∧ c∈p.names++q.names ∧ c.origin=z := by
  constructor
  · intro h
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
    obtain ⟨b,hb,hc⟩ := List.mem_flatMap.mp hc
    cases b with
    | reversed => cases hc
    | ordinary b =>
      cases b with
      | inverted => cases hc
      | normal p q => exact ⟨p,q,c,hb,hc,rfl⟩
  · rintro ⟨p,q,c,hb,hc,rfl⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨c,List.mem_flatMap.mpr ⟨_,hb,hc⟩,rfl⟩)

end DCH.Merger
