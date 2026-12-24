module

public import DCH.Merger.Machine.ScanPivotNativeAnchorCall
import Mathlib.Tactic

/-! If the public right guard itself belongs to the untouched source, every charged skip lies strictly between the two public guards. -/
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

namespace Zig.Anchor
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

open Trim
variable {b : Point}

theorem survey_end (plan : Swing.Survey J d U L V left arc (y::right) f F j skipped)
    (own : y∈J.side (!d)) :
    j=0 ∧ ∀z∈skipped,Live left.getLast? z ∧ z.1<y.1 := by
  cases plan with
  | empty _ no => contradiction
  | @search window rest g Q z P T cold_ bad j F top _ _ seed choice shift walk =>
    have eq : y=z := Option.some.inj top
    subst z
    have same : g=d := by simpa using unique_owner seed.site.dis seed.site.own_y own
    subst g
    cases choice with
    | consult wrong _ => contradiction
    | direct _ =>
      cases shift with
      | stay on _ _ => exact False.elim (on.1 rfl)
      | slide on _ _ _ _ _ => exact False.elim (on.1 rfl)
      | off =>
        refine ⟨rfl,?_⟩
        rw [List.nil_append]
        intro z hz
        have seen := (List.takeWhile_prefix _).subset (List.mem_filter.mp hz).1
        have sibling := of_decide_eq_true (List.mem_filter.mp hz).2
        have inQ := (List.mem_append.mp (walk.ledger.members seen)).resolve_left (fun m =>
          distinct seed.site.dis (seed.site.candidates _ m) sibling rfl)
        obtain ⟨_,cut⟩ := seed.site.own
        have ord := (BaseChain.of_canonical (seed.site.ok.side_canonical (!d))).increasing
        rw [cut] at ord
        exact ⟨walk.ledger.low _ seen,(List.pairwise_append.mp ord).2.2 _ inQ _ List.mem_cons_self⟩

theorem Receipt.boundary (path : Receipt I d p L f F j skipped)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (own : y∈I.side (!d)) :
    j=0 ∧ skipped.Nodup ∧ skipped⊆I.side (!d) ∧ ∀z∈skipped,Live left.getLast? z ∧ z.1<y.1 := by
  obtain ⟨P,Q,M,j₁,j₂,eq,move,plan,rfl⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position cut eq
  have zero : j₁=0 := by
    cases move with
    | still => rfl
    | glide at_ side _ =>
      have id := Option.some.inj (show some y=_ from at_)
      exact False.elim (distinct (was_exclusive away dis) (id ▸ side) own rfl)
  refine ⟨?_,plan.bound.1,plan.bound.2.1,?_⟩
  · rcases plan with ⟨_,_,rfl,_⟩|⟨_,U,V,P,Q,part,eq,body⟩
    · simp [zero]
    obtain ⟨rfl,rfl⟩ := same_position cut eq
    have high : y∈(target_).side (!d) := by rw [Solo.other_after];exact own
    rw [zero,(survey_end body high).1]
  · rcases plan with ⟨_,_,_,rfl⟩|⟨_,U,V,P,Q,part,eq,body⟩
    · simp
    obtain ⟨rfl,rfl⟩ := same_position cut eq
    have high : y∈(target_).side (!d) := by rw [Solo.other_after];exact own
    exact (survey_end body high).2

theorem Receipt.bound (path : Receipt I d p L f F j skipped) (ok : I.Legal)
    (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) :
    j≤2*(I.side (!d)).length ∧ skipped.Nodup ∧ skipped⊆I.side (!d) ∧ ∀x∈skipped,x∉fresh_ := by
  obtain ⟨left,right,M,j₁,j₂,cut,move,plan,rfl⟩ := path
  have a := (move.sweep law ok legal.present (was_exclusive away dis) cut).2.1
  have b := plan.probes
  exact ⟨by omega,plan.bound⟩

end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
