module

public import DCH.Merger.Machine.ReplaceAugmentMeter
import Mathlib.Tactic

/-! Attach one charge to the exact bordered transition hidden by a labelled strike. The fees always refer to its input state, raw output and locator. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
open Specialized (Setting)
open Labelled (Core Stored Shape)
open scoped Classical

def Covered (s : Setting) (A : Finset Point) (I : Inputs) : Prop :=
  ∃U : Inputs,U.points⊆A ∧ I=s.outer.pad U

def Strike (M : Meter) (s : Setting) (b : Core s.inner) (d : Bool) (id : ℕ)
    (ms : List Tie.Mark) (L : List Point) (out : CallResult (Core s.inner)) (k : ℕ) :=
  ∃raw,(Bordered.ops s.inner).replace b.raw d id L raw ∧
    out=Labelled.finish b d ms L raw ∧ M.charged s b.raw d id L raw k

variable {M : Meter} {s : Setting} {A H K : Finset Point}
  {I Y : Inputs} {d : Bool} {p : Point} {L : List Point} {ms : List Tie.Mark}
  {loc : LocatorTable} {b : Core s.inner} {out : CallResult (Core s.inner)}
local notation "quote_" => Prices s A (Meter.charged M s) (Meter.extra M s) (Meter.rate M)
local notation "handle_" => LocatorTable.locate loc (Tie.Coding.top (Setting.code s) I H p)
local notation "tags_" => List.map (Tie.Coding.send (Setting.code s)) ms

theorem Strike.run {id k : ℕ} (pay : Strike M s b d id ms L out k) :
    Labelled.Strike b d id ms L out := by
  obtain ⟨raw,call,eq,_⟩ := pay
  exact ⟨raw,call,eq⟩

theorem strike_spec (prices : quote_) (old : Covered s A I) (new_ : Covered s A Y)
    (form : Shape s.code I H d p ms Y K) (valid : Stored s.code b I H loc)
    (exec : Labelled.Strike b d handle_ ms tags_ out) :
    (∃k,Strike M s b d handle_ ms tags_ out k) ∧
    ∀k,Strike M s b d handle_ ms tags_ out k →
      k+M.extra s out.state.raw ≤ M.extra s b.raw+M.rate*(1+ms.length) := by
  obtain ⟨U,hu,rfl⟩ := old
  obtain ⟨B,hb,rfl⟩ := new_
  have cost (raw : CallResult (Bordered.State s.inner)) (call :
      (Bordered.ops s.inner).replace b.raw d (loc.locate (s.code.top (s.outer.pad U) H p))
        (ms.map s.code.send) raw) :=
    prices U B H K d _ _ b.raw loc raw hu hb form.effect form.removed form.legal
      (form.old.domain s.code H) (form.now.domain s.code K) valid.ready call
  constructor
  · obtain ⟨raw,call,rfl⟩ := exec
    obtain ⟨k,paid⟩ := (cost raw call).1
    exact ⟨k,raw,call,rfl,paid⟩
  · rintro k ⟨raw,call,rfl,paid⟩
    have bound := (cost raw call).2 k paid
    rw [List.length_map] at bound
    exact bound

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
