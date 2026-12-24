module

public import DCH.Merger.OpenPhaseTwo
import Mathlib.Tactic

/-! When both old working endpoints are inward equalities and the first
pass reports none, the whole fused output is precisely the open reversed
fragment that joins the two formerly separate streaks. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
variable {S V T U : Finset Point} {G K : Finset Shortcut}
local notation "B" => SiteBand S T G

theorem SiteBand.Fused.single_reverse {l r : ℝ} {F : List B} (clean : SiteBand.Fused U l r F)
    (width : l<r) (left : roof (UpperChain U) l<roof (UpperChain S) l)
    (empty : ∀ e : EdgeEquality S T G, e.point.1∈Icc l r → False) :
    F=[.reversed (.cut l) (.cut r)] ∧ (SiteBand.reversed (S:=S) (T:=T) (H:=G) (.cut l) (.cut r)).Sound U := by
  obtain ⟨tile,ends,norm⟩ := clean
  cases tile with
  | nil => exact width.false.elim
  | @cons b r tail sound w rest =>
    have member : b∈b::tail := List.mem_cons_self
    have bounds : b.lo≤b.hi ∧ b.hi≤r := ⟨w.le,rest.span⟩
    cases b with
    | ordinary b =>
      cases b with
      | normal p q => exact (left.not_ge (sound.2 _ ⟨le_rfl,w.le⟩)).elim
      | inverted e f => exact (norm _ member e f rfl).elim
    | reversed lo hi =>
      cases lo with
      | equality e => exact (empty e ⟨le_rfl,bounds.1.trans bounds.2⟩).elim
      | cut l =>
        cases hi with
        | equality e => exact (empty e ⟨bounds.1,bounds.2⟩).elim
        | cut x =>
          have equal : x=r := (ends _ member).2 rfl
          subst r
          have nil_ : tail=[] := by
            apply List.eq_nil_iff_forall_not_mem.mpr
            intro z hz
            obtain ⟨_,low,mid,last⟩ := rest.restrictions z hz
            exact mid.not_ge (last.trans low)
          exact ⟨by rw [nil_]; rfl,sound⟩

theorem joined_fragment {a b : EdgeEquality S V K} {F : List B}
    (width : a.point.1<b.point.1) (tile : SiteBand.Tiling U a.point.1 b.point.1 F)
    (model : RoofSite S T U G a.point.1 b.point.1)
    (shrunk : clippedRegion (upperClosure T) G⊆clippedRegion (upperClosure V) K)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T))
    (exact_ : ∀ z : Point, z.1∈Icc a.point.1 b.point.1 →
      ((∃ e∈F.flatMap SiteBand.handles, e.point=z) ↔ z∈upperHull S ∧ z∈upperHull T))
    (none_ : F.flatMap SiteBand.handles=[]) :
    SiteBand.fuse F=[.reversed (.cut a.point.1) (.cut b.point.1)] ∧
    (SiteBand.reversed (S:=S) (T:=T) (H:=G) (.cut a.point.1) (.cut b.point.1)).Sound U := by
  have empty (e : EdgeEquality S T G) (range : e.point.1∈Icc a.point.1 b.point.1) : False := by
    obtain ⟨z,hz,_⟩ := (exact_ e.point range).mpr ⟨e.front,(front_unchanged cuts e.inner).mp e.facing⟩
    simp [none_] at hz
  have range : a.point.1∈Icc a.point.1 b.point.1 := ⟨le_rfl,width.le⟩
  have above : roof (UpperChain U) a.point.1<a.point.2 := by
    apply lt_of_not_ge
    intro le
    have eq := le.antisymm (le_of_not_gt (fun lt => by
      have inside := (interior_iff_roof (S:=U) (p:=a.point)).mpr ⟨model.outerSpan _ range,lt⟩
      rw [model.clipped] at inside
      exact a.facing.2 (interior_mono shrunk inside)))
    obtain ⟨g,same⟩ := model.equality_record (z:=a.point) ⟨range,a.height,eq⟩
    exact empty g (same ▸ range)
  exact (SiteBand.fuse_correct tile model).single_reverse width (above.trans_eq a.height) empty

end DCH.Merger
