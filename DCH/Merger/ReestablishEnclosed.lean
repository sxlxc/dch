module

public import DCH.Merger.ReestablishPadding
import Mathlib.Tactic

/-! Restore the forward certificate through both original reversed
margins. Their remaining equality handles close the entire augmented
slab. The saved splitters come from the actual forward pass. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "New" => SiteEnd S T G
local notation "U" => discretize T G
local notation "B" => SiteBand S T G

/-- Closing a window only uses its two updated ends and the stored normal cells. -/
theorem Expanded.enclose_rows {a b p q : Old} {all : Sites table a b} {s : all.Local p q} (w : Expanded s)
    {v : SpliceView} (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V)
    (low : StableEnd v w.low) (high : StableEnd v w.high) (width : p.point.1<q.point.1)
    (model : RoofSite S T U G w.low.point.1 w.high.point.1) (start : Updated T U G p) (last : Updated T U G q) {F : List B}
    (available : Available table F) (tile : SiteBand.Tiling U p.point.1 q.point.1 F)
    {credit : ℕ} (keep : SavedCredit table F credit) :
    ∃ (x y : New) (localSites : Sites table x y),
      x.point.1=w.low.point.1 ∧ y.point.1=w.high.point.1 ∧ localSites.energy=credit ∧ localSites.selected=siteOrigins F ∧
      let L := w.left.bands (Retagged edit shrunk w.low low) start
      let R := w.right.bands last (Retagged edit shrunk w.high high)
      localSites.bands=SiteBand.fuse (L++F++R) := by
  let x := retype edit shrunk w.low low
  let y := retype edit shrunk w.high high
  let L := w.left.bands (Retagged edit shrunk w.low low) start
  let R := w.right.bands last (Retagged edit shrunk w.high high)
  let src := L++F++R
  have lo := (w.left.sites table).order
  have hi := (w.right.sites table).order
  obtain ⟨tl,al,kl,sl⟩ := w.left.spec (table:=table) (Retagged edit shrunk w.low low) start (model.restrict le_rfl (width.le.trans hi)) shrunk
  obtain ⟨tr,ar,kr,sr⟩ := w.right.spec (table:=table) last (Retagged edit shrunk w.high high) (model.restrict (lo.trans width.le) le_rfl) shrunk
  have tiled : SiteBand.Tiling U w.low.point.1 w.high.point.1 src := (tl.append tile).append tr
  have fused := SiteBand.fuse_correct tiled model
  have oldrows : Available table src := (al.append available).append ar
  have rows : Available table (SiteBand.fuse src) := fun a b mem => oldrows a b ((SiteBand.fuse_normal a b).mp mem)
  have xpoint := congrArg Prod.fst (retype_point edit shrunk w.low low)
  have ypoint := congrArg Prod.fst (retype_point edit shrunk w.high high)
  have fullwidth := lo.trans_lt (width.trans_le hi)
  have leftHeight := model.endpoint_height x (by simp only [x,retype_point]; exact ⟨le_rfl,fullwidth.le⟩)
  have rightHeight := model.endpoint_height y (by simp only [y,retype_point]; exact ⟨fullwidth.le,le_rfl⟩)
  simp only [x,y,retype_point] at leftHeight rightHeight
  obtain ⟨z,tmp,shape,rcol⟩ := of_fused fused rows ⟨leftHeight,rightHeight⟩ x xpoint
  have pairs : tmp.bands.flatMap SiteBand.pair=F.flatMap SiteBand.pair := by
    rw [shape,SiteBand.fuse_pairs]; dsimp only [src,L,R]; simp only [List.flatMap_append,kl,kr,List.nil_append,List.append_nil]
  obtain ⟨ledger⟩ := keep
  obtain ⟨done,repr,_,bank⟩ := tmp.restore (pairs ▸ ledger)
  have raw : siteOrigins src=siteOrigins F := by
    dsimp only [src,L,R]; rw [siteOrigins_append,siteOrigins_append,sl,sr,Finset.empty_union,Finset.union_empty]
  have sz : x.point.1<z.point.1 := (show x.point.1=w.low.point.1 from xpoint).trans_lt (fullwidth.trans_eq rcol.symm)
  have marks := (done.nonempty_origins sz).symm.trans ((congrArg siteOrigins (repr.trans shape)).trans ((fuse_origins src).trans raw))
  exact ⟨x,z,done,xpoint,rcol,bank,marks,repr.trans shape⟩

theorem Expanded.enclose {a b p q : Old} {all : Sites table a b} {s : all.Local p q} (w : Expanded s)
    {v : SpliceView} (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V)
    (low : StableEnd v w.low) (high : StableEnd v w.high) (width : p.point.1<q.point.1)
    (model : RoofSite S T U G w.low.point.1 w.high.point.1) {start : Updated T U G p} {arr F}
    (pass : Pass (sharpWindows S U) s.live start arr F) (tile : SiteBand.Tiling U p.point.1 q.point.1 F)
    {credit : ℕ} (keep : SavedCredit table F credit) :
    ∃ (last : Updated T U G q) (_ : Terminal (sharpWindows S U) pass last) (x y : New) (localSites : Sites table x y),
      x.point.1=w.low.point.1 ∧ y.point.1=w.high.point.1 ∧ localSites.energy=credit ∧ localSites.selected=siteOrigins F ∧
      let L := w.left.bands (Retagged edit shrunk w.low low) start
      let R := w.right.bands last (Retagged edit shrunk w.high high)
      localSites.bands=SiteBand.fuse (L++F++R) := by
  obtain ⟨last,terminal⟩ := pass.terminal
  exact ⟨last,terminal,w.enclose_rows edit shrunk low high width model start last pass.available tile keep⟩

end DCH.Merger.Historical
