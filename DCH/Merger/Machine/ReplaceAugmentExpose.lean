module

public import DCH.Merger.Machine.ReplaceAugmentStrike
import Mathlib.Tactic

/-! A hidden right occurrence costs one extra replacement by a singleton. Its return is the handle used by the second strike. A visible occurrence incurs no extra search. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
open Specialized (Setting)
open Labelled (Core Gate Allowed Stored)
open scoped Classical

inductive Expose (M : Meter) (s : Setting) (b : Core s.inner) (d : Bool) (id : ℕ) :
    Gate s.inner → ℕ → Prop where
  | same (test : (b.find id).ret.side=d) :
      Expose M s b d id (Labelled.immediate b id) 0
  | lower {out : CallResult (Core s.inner)} {q k : ℕ}
      (test : (b.find id).ret.side≠d)
      (run : Strike M s b false id (Labelled.single (b.find id).ret.pt)
        [s.code.lower (b.find id).ret.pt] out k)
      (one : out.output=[q]) :
      Expose M s b d id (Labelled.forwarded b id out q) k

variable {M : Meter} {s : Setting} {A H : Finset Point}
  {I : Inputs} {d : Bool} {p : Point} {L : List Point}
  {loc : LocatorTable} {b : Core s.inner} {out : CallResult (Core s.inner)}
local notation "quote_" => Prices s A (Meter.charged M s) (Meter.extra M s) (Meter.rate M)
local notation "handle_" => LocatorTable.locate loc (Tie.Coding.top (Setting.code s) I H p)
local notation "range_" => Rim.Frame.full (Setting.outer s) (Setting.domain s)

variable {gate : Gate s.inner}

theorem Expose.run {id k : ℕ} (pay : Expose M s b d id gate k) :
    Labelled.Expose s.code b d id gate := by
  cases pay with
  | same test => exact .same test
  | lower test call one => exact .lower test call.run one

theorem expose_spec (prices : quote_) (old : Covered s A I) (ok : Allowed range_ I)
    (bits : Tie.Flags I H) (valid : Stored s.code b I H loc) (edit : LegalReplace I d p L)
    (exec : Labelled.Expose s.code b d handle_ gate) :
    (∃k,Expose M s b d handle_ gate k) ∧ ∀k,Expose M s b d handle_ gate k →
      k+M.extra s gate.state.raw ≤ M.extra s b.raw+M.rate*2 := by
  obtain ⟨side,site⟩ := Labelled.owner_read s.cover ok valid edit.exposed
  constructor
  · cases exec with
    | same test => exact ⟨_,.same test⟩
    | @lower ans q test run one =>
      have form := Labelled.lower_form s.code ok bits edit (fun eq => test (side.trans eq))
      rw [site] at run
      obtain ⟨k,pay⟩ := (strike_spec prices old old form valid run).1
      exact ⟨k,.lower test (by rw [site];exact pay) one⟩
  · intro k tagged
    cases tagged with
    | same =>
      rw [Nat.zero_add]
      exact Nat.le_add_right _ _
    | lower test pay _ =>
      have form := Labelled.lower_form s.code ok bits edit (fun eq => test (side.trans eq))
      rw [site] at pay
      exact (strike_spec prices old old form valid pay.run).2 _ pay

end DCH.Merger.Physical.PaperReplace.Direct.Symbolic.Augment
