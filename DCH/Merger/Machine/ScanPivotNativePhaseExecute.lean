module

public import DCH.Merger.Machine.ScanPivotNativePhaseQuiet
import Mathlib.Tactic

/-! Opposite-side protection follows directly from the physical trace through the old-guard prepass and the new search. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Phase
open March Memo Trim Region Glide Turn
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem Stable.splice (e : Change I d p L left right) (old : Stable I d f F) (law : Law I F) :
    Stable I d f (spliced F p L) := by
  intro u watch x seen off
  have same := old u watch x seen off
  have hit : x∈prior F u := by simpa only [prior,same] using seen
  exact (e.splice_stable law u watch x hit off).trans same

theorem stable_same (e : Change I d p L left (y::right)) (old : Law I f)
    (initial : ∀a∈left.getLast?,a∈I.side (!d)) (high : y∈I.side d) (quiet : Quiet I d left)
    (path : Full.Receipt I d p L f F j skipped) : Stable I d f F := by
  have away : p∉I.side (!d) := fun h => distinct e.off e.legal.present h rfl
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path.same e.cut high away e.dis
  obtain ⟨rfl,rfl⟩ := same_position e.cut eq
  obtain ⟨mid,_,guards⟩ := move.sweep old e.ok e.legal.present e.off e.cut
  obtain ⟨on,_,_⟩ := guards y rfl high
  obtain ⟨_,U,V,P,Q,piece,cut,process⟩ := plan.resolve_left (fun m => e.gone m.1)
  obtain ⟨rfl,rfl⟩ := same_position e.cut cut
  have stay : y≠p := fun eq => (advance_guard e.cut (show y∈(y::right).head? from rfl)).2.ne'
    (congrArg Prod.fst eq)
  have hit := active_after e.ok e.legal e.gone mid e.dis away high stay on
  have eq := (process.traced (Trim.split_after piece) hit (keep_side high stay)).1
  subst F
  apply Stable.splice e _ mid
  cases move with
  | still wrong => exact False.elim (wrong ⟨_,rfl,high⟩)
  | @glide z R _ at_ _ _ =>
    obtain rfl : y=z := Option.some.inj at_
    have loc : enroll f (target R y) y y=some (target R y) := by
      unfold enroll;split;exact congrArg some (by assumption);simp
    obtain ⟨x,link,le⟩ := on
    obtain rfl := Option.some.inj ((show _=some x from link).symm.trans loc)
    exact stable_enroll e.cut e.legal.present initial high quiet e.off old mid loc le

theorem stable_other (e : Change I d p L left (y::right)) (old : Law I f)
    (high : y∈I.side (!d)) (path : Full.Receipt I d p L f F j skipped) :
    Stable I d f F := by
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position e.cut eq
  cases move with
  | glide at_ side _ =>
    have other : ∀x∈(y::right).head?,x∈I.side (!d) := by simpa using high
    exact False.elim (distinct e.off side (other _ at_) rfl)
  | still =>
    obtain ⟨_,U,V,P,Q,_,where_,survey_⟩ := plan.resolve_left (fun m => e.gone m.1)
    obtain ⟨rfl,rfl⟩ := same_position e.cut where_
    cases survey_ with
    | empty _ no => contradiction
    | @search window rest g Q z P T cold_ bad j k F top part sub seed choice shift walk =>
      obtain rfl : y=z := Option.some.inj top
      have eq : g=d := by
        have now : y∈(target_).side (!d) := by rw [Solo.other_after];exact high
        simpa using unique_owner seed.site.dis seed.site.own_y now
      cases choice with
      | consult wrong _ => exact False.elim (wrong eq.symm)
      | direct => exact e.splice_stable old

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
