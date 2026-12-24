module

public import DCH.Merger.CandidateTable
public import DCH.Merger.SavedSites
import Mathlib.Tactic

/-! Reverse a new streak using only projections from the original
candidate array, preserving the actual saved payload state of every site. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S T U V : Finset Point} {H K : Finset Shortcut}

theorem reverse_payload (e f : EdgeEquality S T H) (width : e.point.1<f.point.1)
    (forward : RoofSite S T U H e.point.1 f.point.1) (reverse : RoofSite T S V K e.point.1 f.point.1)
    (cuts : ∀ h ∈ H, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k ∈ K, k.Local (upperClosure T) (upperClosure S))
    (spans : ∀ x ∈ Icc e.point.1 f.point.1, InnerSpan (UpperChain S) x ∧ InnerSpan (UpperChain T) x)
    (above : ∀ x ∈ Ioo e.point.1 f.point.1, roof (UpperChain U) x < roof (UpperChain S) x)
    (W : EdgeWindows T V) (t : CandidateTable T) (arr : ColumnArray (UpperChain T))
    (lo : arr.Valid e.point.1) (hi : arr.Valid f.point.1) :
    ∃ (a b : EdgeEquality T S K) (bs : List (StoredBand T S K)) (n : ℕ) (sites : StoredSites (.equality a) (.equality b)),
      a.point=e.point ∧ b.point=f.point ∧
      PayloadRun W (.equality a) (.equality b) (.fresh (t.interval arr e.point f.point).handle) bs n ∧
      Saved bs sites ∧ Band.Tiles e.point.1 f.point.1 (bs.map StoredBand.band) ∧
      ∀ z ∈ bs.map StoredBand.band, ∃ p q, z = .normal p q ∧ Nonempty (SlabWitness T S K p.toRight q.toLeft) := by
  obtain ⟨a,ha⟩ := e.exchange cuts revCuts reverse ⟨le_rfl,width.le⟩ (spans _ ⟨le_rfl,width.le⟩).2
  obtain ⟨b,hb⟩ := f.exchange cuts revCuts reverse ⟨width.le,le_rfl⟩ (spans _ ⟨width.le,le_rfl⟩).2
  let s := (t.interval arr e.point f.point).handle
  have rows : SliceRows (SiteEnd.equality a).point (SiteEnd.equality b).point s := by
    simpa only [SiteEnd.point,ha,hb] using t.interval_correct arr e.point f.point width.le lo hi
  have model : RoofSite T S V K a.point.1 b.point.1 := by rwa [ha,hb]
  obtain ⟨bs,n,run⟩ := refinePayload W (.equality a) (.equality b) (.fresh s) rows
    (.inr ⟨by simpa only [SiteEnd.point,ha,hb] using width,trivial⟩) model (.fresh rows)
  obtain ⟨tile,sound⟩ := run.certificate model
  change Band.Tiles a.point.1 b.point.1 _ at tile
  rw [ha,hb] at tile
  have normal (g h : EdgeEquality T S K) (mem : StoredBand.inverted g h ∈ bs) : False := by
    obtain ⟨ll,ord,rr⟩ := tile.in_range.2 _ (List.mem_map.mpr ⟨_,mem,rfl⟩)
    change e.point.1 ≤ g.point.1 at ll
    change g.point.1 < h.point.1 at ord
    change h.point.1 ≤ f.point.1 at rr
    let x := (g.point.1+h.point.1)/2
    have mid : x ∈ Ioo g.point.1 h.point.1 := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
    have inner : x ∈ Ioo e.point.1 f.point.1 := ⟨ll.trans_lt mid.1,mid.2.trans_le rr⟩
    have polarity := reverse_polarity forward reverse cuts revCuts (spans _ (Ioo_subset_Icc_self inner)).1 (Ioo_subset_Icc_self inner) (above _ inner)
    exact ((sound _ mem).2 x mid).not_gt polarity
  obtain ⟨sites,saved⟩ := run.saved normal
  refine ⟨a,b,bs,n,sites,ha,hb,run,saved,tile,?_⟩
  rintro z hz
  obtain ⟨band,mem,rfl⟩ := List.mem_map.mp hz
  cases band with
  | normal u v st => exact ⟨u,v,rfl,(sound _ mem).2.1⟩
  | inverted g h => exact (normal g h mem).elim

end DCH.Merger
