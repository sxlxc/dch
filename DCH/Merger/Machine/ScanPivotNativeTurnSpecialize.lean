module

public import DCH.Merger.Machine.ScanPivotNativeTurnSequence
import Mathlib.Tactic

/-! If the crossing is absent the old receipt remains valid. Otherwise a sparse report pays for all extra work. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

open Glide

theorem Survey.reduce (path : Survey J d U L V left arc right f F j skipped) :
    Swing.Survey J d U L V left arc right f F j skipped ∨
    (F=f ∧ ∃u∈left.getLast?,u∈J.side (!d)) ∧
      (∀v∈right.head?,v∈J.side (!d)) ∧
      (Sparse J d arc → j≤arc.length ∧ skipped.length≤1) := by
  cases path with
  | empty none_ end_ => exact Or.inl (.empty none_ end_)
  | @search window rest g Q z P T cold_ bad j k F top part sub seed choice shift walk =>
    cases walk with
    | straight _ trail_ =>
      rw [Nat.add_zero]
      exact Or.inl (.search top part sub seed choice shift trail_)
    | turn same owned low road_ =>
      subst g
      right
      have high : ∀v∈right.head?,v∈J.side (!d) := by
        intro v hv
        obtain ⟨right,rfl⟩ := List.head?_eq_some_iff.mp hv
        obtain rfl : v=z := Option.some.inj top
        exact seed.site.own_y
      cases choice with
      | consult wrong _ => contradiction
      | direct =>
        cases shift with
        | stay on _ _ => exact False.elim (on.1 rfl)
        | slide on _ _ _ _ _ => exact False.elim (on.1 rfl)
        | off =>
          refine ⟨⟨rfl,_,low,owned⟩,high,?_⟩
          intro one
          obtain ⟨le,bill⟩ := road_.sparse (barrier:=U.dropLast.getLast?) owned low (one.sub sub)
          have len := congrArg List.length part
          have card : right.head?.toList.length≤1 := by cases right <;>simp
          rw [Nat.zero_add,List.nil_append]
          rw [List.length_append,List.length_append,List.length_singleton] at len
          exact ⟨by omega,bill⟩

theorem Receipt.same (path : Receipt I d p L f F j skipped)
    (cut : I.visible=left++p::y::right) (own : y∈I.side d)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    Swing.Receipt I d p L f F j skipped := by
  rcases path with keep|⟨gone,U,V,P,Q,piece,where_,plan⟩
  · exact Or.inl keep
  obtain ⟨rfl,rfl⟩ := same_position cut where_
  refine Or.inr ⟨gone,U,V,_,_,piece,cut,plan.reduce.resolve_right ?_⟩
  intro h
  have other := h.2.1 y rfl
  rw [Solo.other_after] at other
  exact distinct (was_exclusive away dis) own other rfl

theorem Survey.sparse (path : Survey J d U L V left arc (y::right) f F j skipped)
    (a : b∈J.side (!d)) (low : left.getLast?=some b)
    (high : y∈J.side (!d)) (one : Sparse J d arc) :
    F=f ∧ j≤arc.length ∧ skipped.length≤1 := by
  cases path with
  | empty _ end_ => contradiction
  | @search window rest g Q z P T cold_ bad j k F top part sub seed choice shift walk =>
    obtain rfl : y=z := Option.some.inj top
    have eq : g=d := by simpa using unique_owner seed.site.dis seed.site.own_y high
    subst g
    have on : Enabled J d d left := ⟨rfl,_,low,a⟩
    have len := congrArg List.length part
    simp only [List.length_append,List.length_singleton,List.head?_cons,Option.toList_some] at len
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
          obtain ⟨le,bill⟩ := road_.sparse (barrier:=U.dropLast.getLast?) owned now (one.sub sub)
          exact ⟨rfl,by omega,by simpa using bill⟩

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
