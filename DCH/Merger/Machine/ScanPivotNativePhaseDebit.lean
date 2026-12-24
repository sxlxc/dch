module

public import DCH.Merger.Machine.ScanPivotNativePhaseBirth
import Mathlib.Tactic

/-! Both directions of the calibrated walk use only newly released support positions and possibly the terminal contact. -/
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

variable {S : Finset Point}

theorem count (h : P.Nodup) (sub : ∀x∈P,x∈S ∨ x∈R.getLast?) : P.length≤S.card+1 := by
  have len : R.getLast?.toList.length≤1 := by cases R.getLast? <;>simp
  have part : P⊆S.toList++R.getLast?.toList :=
    fun _ m => List.mem_append.mpr ((sub _ m).imp Finset.mem_toList.mpr Option.mem_toList.mpr)
  have le := List.Nodup.length_le_of_subset h part
  rw [List.length_append,Finset.length_toList] at le
  omega

theorem exchange (site : Slice J left (arc++[x]) right d (P++[x]) Q y)
    (owned : b∈J.side (!d)) (low : left.getLast?=some b)
    (walk : Glide.Climb J (!d) x b R j) (head_ : Head J (!d) x R)
    (next : Trail J left arc (y::right) (!d) R P x skipped)
    (pay : Visit J d left (arc++[x]) S) :
    j≤S.card+1 ∧ (due J d (clip barrier skipped)).length≤S.card+1 := by
  obtain ⟨_,W,⟨nd,part,live⟩,rfl⟩ := climbed site.exchange owned low walk
  have charge := pay _ _ _ _ next.site.cut (site.candidates x (by simp)) (List.Subset.refl _) head_
  refine ⟨count nd (fun _ h => charge _ (part h) (live _ h)),?_⟩
  apply count (R:=R) (((List.takeWhile_prefix _).sublist.nodup next.ledger.unique).filter _)
  intro z hz
  have seen := (List.takeWhile_prefix _).subset (List.mem_filter.mp hz).1
  have inR := (List.mem_append.mp (next.ledger.members seen)).resolve_right
    (fun h => distinct site.dis (site.candidates _ (List.mem_append_left _ h))
      (of_decide_eq_true (List.mem_filter.mp hz).2) rfl)
  exact charge _ inR (next.ledger.low _ seen)

theorem road_paid (path : Road J left b arc right d P Q y j skipped)
    (owned : b∈J.side (!d)) (low : left.getLast?=some b)
    (pay : Visit J d left arc S) :
    j≤S.card+1 ∧ (due J d (clip barrier skipped)).length≤S.card+1 := by
  induction path with
  | stop => simp [due,clip]
  | @skip arc right d P Q x y j bad site live reject next ih =>
    obtain ⟨le,cap⟩ := ih owned pay
    refine ⟨le,?_⟩
    by_cases eq : barrier=some x
    · simp [clip,eq,due]
    have off : x∉J.side (!d) := fun h => distinct site.dis (site.candidates _ (by simp)) h rfl
    simpa [due,clip,eq,off] using cap
  | exchange site _ _ _ walk head_ next => exact exchange site owned low walk head_ next pay
  | advance site _ _ _ _ ih => exact ih owned (pay.sub (fun _ h => List.mem_append_left _ h))

theorem survey_paid (path : Turn.Survey J d U L V left arc (y::right) f F j skipped)
    (a : b∈J.side (!d)) (low : left.getLast?=some b)
    (high : y∈J.side (!d)) (pay : Visit J d left arc S) :
    F=f ∧ j≤S.card+1 ∧ skipped.length≤S.card+1 := by
  cases path with
  | empty _ end_ => contradiction
  | @search window rest g Q z P T cold_ bad j k F top part sub seed choice shift walk =>
    obtain rfl : y=z := Option.some.inj top
    have eq : g=d := by simpa using unique_owner seed.site.dis seed.site.own_y high
    subst g
    have on : Turn.Enabled J d d left := ⟨rfl,_,low,a⟩
    cases choice with
    | consult wrong _ => contradiction
    | direct =>
      cases shift with
      | stay yes _ _ => exact False.elim (yes.1 rfl)
      | slide yes _ _ _ _ _ => exact False.elim (yes.1 rfl)
      | off =>
        cases walk with
        | straight closed _ => contradiction
        | turn _ owned now road_ =>
          rw [Nat.zero_add,List.nil_append]
          exact ⟨rfl,road_paid road_ owned now (pay.sub sub)⟩

end Zig.Phase

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
