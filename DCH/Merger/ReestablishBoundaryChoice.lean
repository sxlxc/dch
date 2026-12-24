module

public import DCH.Merger.ReestablishGuardBoundary
import Mathlib.Tactic

/-! Recover the actual case of each inward guard from the saved
endpoint and the bands returned by the first phase. The single streak
crossing both ends is the only alternative to these two local cases. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex
open scoped Classical
variable {S T V U : Finset Point} {G : Finset Shortcut}
local notation "B" => SiteBand S T G
local notation "E" => EdgeEquality S T G
local notation "Old" => SiteEnd S V G

namespace SiteBand

theorem Tiling.outer_member {lo hi : ℝ} {stream : List B} (tile : Tiling U lo hi stream) (width : lo<hi) (d : Bool) :
    ∃ b∈stream, (if d then b.hi else b.lo)=(if d then hi else lo) := by
  induction tile with
  | nil => exact width.false.elim
  | @cons first high tail sound w later ih =>
    cases d with
    | false => exact ⟨first,List.mem_cons_self,rfl⟩
    | true =>
      rcases eq_or_lt_of_le later.span with eq|step
      · exact ⟨first,List.mem_cons_self,eq⟩
      · obtain ⟨b,m,eq⟩ := ih step
        exact ⟨b,List.mem_cons_of_mem _ m,eq⟩

theorem Fused.open_at {lo hi : ℝ} {F : List B} (clean : Fused U lo hi F) (model : RoofSite S T U G lo hi) (width : lo<hi)
    (d : Bool) (x : ℝ) (at_ : x=(if d then hi else lo)) (lost : roof (UpperChain U) x<roof (UpperChain S) x)
    (separate : ¬∃ a b, .reversed (.cut a) (.cut b)∈F) :
    ∃ e : E, (if d then SiteBand.reversed (.equality e) (.cut x) else .reversed (.cut x) (.equality e))∈F := by
  obtain ⟨band,mem,eq⟩ := clean.tiling.outer_member width d
  obtain ⟨sound,ll,w,rr⟩ := clean.tiling.restrictions _ mem
  have sign := cut_sign model band sound ⟨ll,w.le.trans rr⟩ ⟨ll.trans w.le,rr⟩ w.le
  cases d with
  | false =>
    have col : band.lo=x := eq.trans at_.symm
    have bit := sign.1.mpr (col ▸ lost)
    cases band with
    | ordinary => cases bit
    | reversed a b =>
      cases a with
      | equality => cases bit
      | cut y =>
        change y=x at col
        subst y
        cases b with | equality f => exact ⟨f,mem⟩ | cut y => exact (separate ⟨x,y,mem⟩).elim
  | true =>
    have col : band.hi=x := eq.trans at_.symm
    have bit := sign.2.mpr (col ▸ lost)
    cases band with
    | ordinary => cases bit
    | reversed a b =>
      cases b with
      | equality => cases bit
      | cut y =>
        change y=x at col
        subst y
        cases a with | equality f => exact ⟨f,mem⟩ | cut y => exact (separate ⟨y,x,mem⟩).elim

end SiteBand
namespace Historical

theorem boundary_choice {low hi anchor : ℝ} {raw : List B} (clean : SiteBand.Fused U low hi raw) (model : RoofSite S T U G low hi) (width : low<hi)
    (d : Bool) {e : EdgeEquality S V G} (u : Updated T U G (.equality e)) (at_ : e.point.1=if d then hi else low)
    (inward : key d anchor<key d e.point.1) (separate : ¬∃ a b, .reversed (.cut a) (.cut b)∈raw) :
    ∃ (f : E) (lost : Bool), BoundaryCase d anchor e.point raw f lost := by
  cases u with
  | equality _ f same => exact ⟨f,false,.kept same inward⟩
  | lost _ above =>
    obtain ⟨f,placed⟩ := clean.open_at model width d _ at_ (above.trans_eq e.height) separate
    exact ⟨f,true,.opened placed⟩

theorem Choice.location {a : Old} {Q X} {anchor center : ℝ} (d : Bool) (ch : Choice d Q X anchor center a) :
    key d (face d a).1≤key d anchor ∨ ∃ e, a=.equality e ∧ key d anchor<key d e.point.1 := by
  cases ch with
  | outside near _ => exact .inl near.2.1
  | inside e _ at_ _ => exact .inr ⟨e,rfl,at_.1⟩

end Historical
end DCH.Merger
