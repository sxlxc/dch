module

public import DCH.Merger.Machine.ReplaceAugmentExpose
import Mathlib.Tactic

/-! Thread the extra charge through the precise gate state. Its intermediate potential cancels before the caller converts the report to public locators. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
open Specialized (Setting)
open Labelled (Core Allowed Stored)
open scoped Classical

def Patch (M : Meter) (s : Setting) (b : Core s.inner) (d : Bool) (id : ℕ)
    (L : List Point) (out : CallResult (Core s.inner)) (k : ℕ) :=
  ∃gate raw i j,Expose M s b d id gate i ∧
    Strike M s gate.state d gate.handle (Labelled.load s.code d L).ret.1
      (Labelled.load s.code d L).ret.2 raw j ∧
    out=Labelled.spliceResult s.code gate d L raw ∧ k=i+j

variable {M : Meter} {s : Setting} {A H : Finset Point}
  {I : Inputs} {d : Bool} {p : Point} {L : List Point}
  {loc : LocatorTable} {b : Core s.inner} {out : CallResult (Core s.inner)}
local notation "quote_" => Prices s A (Meter.charged M s) (Meter.extra M s) (Meter.rate M)
local notation "handle_" => LocatorTable.locate loc (Tie.Coding.top (Setting.code s) I H p)
local notation "after_" => Inputs.replace I d p L
local notation "range_" => Rim.Frame.full (Setting.outer s) (Setting.domain s)

theorem Patch.run {id k : ℕ} (pay : Patch M s b d id L out k) :
    Labelled.Patch s.code b d id L out := by
  obtain ⟨gate,raw,i,j,start,call,eq,_⟩ := pay
  exact ⟨gate,raw,start.run,call.run,eq⟩

private theorem combine {i j first mid last n rate : ℕ}
    (lower : i+mid≤first+rate*2) (strike : j+last≤mid+rate*(1+n)) :
    i+j+last≤first+rate*3*(1+n) := by
  rw [Nat.mul_assoc rate 3]
  have more := Nat.mul_le_mul_left rate (show 2+(1+n)≤3*(1+n) by omega)
  rw [Nat.mul_add rate 2] at more
  omega

theorem patch_spec (prices : quote_) (old : Covered s A I) (new_ : Covered s A after_)
    (ok : Allowed range_ I) (bits : Tie.Flags I H) (valid : Stored s.code b I H loc)
    (edit : LegalReplace I d p L) (next : Allowed range_ after_) (gone : p∉L)
    (exec : Labelled.Patch s.code b d handle_ L out) :
    (∃k,Patch M s b d handle_ L out k) ∧ ∀k,Patch M s b d handle_ L out k →
      k+M.extra s out.state.raw ≤ M.extra s b.raw+M.rate*3*(1+L.length) := by
  have form := Labelled.patch_form s.code ok bits edit next gone
  constructor
  · obtain ⟨gate,raw,start,run,rfl⟩ := exec
    obtain ⟨i,low⟩ := (expose_spec prices old ok bits valid edit start).1
    obtain ⟨_,owner⟩ := start.correct s.cover ok bits valid edit
    rw [owner.owner,(Labelled.load_spec ..).1,Labelled.mapped] at run
    obtain ⟨j,high⟩ := (strike_spec prices old new_ form owner.valid run).1
    refine ⟨i+j,gate,raw,i,j,low,?_,rfl,rfl⟩
    rw [owner.owner,(Labelled.load_spec ..).1,Labelled.mapped]
    exact high
  · rintro k ⟨gate,raw,i,j,low,high,rfl,rfl⟩
    have earlier := (expose_spec prices old ok bits valid edit low.run).2 i low
    obtain ⟨_,owner⟩ := low.run.correct s.cover ok bits valid edit
    rw [owner.owner,(Labelled.load_spec ..).1,Labelled.mapped] at high
    have later := (strike_spec prices old new_ form owner.valid high.run).2 j high
    rw [Labelled.row,List.length_map] at later
    exact combine earlier later

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
