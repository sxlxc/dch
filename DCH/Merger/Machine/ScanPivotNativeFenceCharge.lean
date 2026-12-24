module

public import DCH.Merger.Machine.ScanPivotNativeFenceSlide
import Mathlib.Tactic

/-! Cost on the edited side and the joined potential for both directions. -/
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

namespace Zig.Fence
open March Memo Trim Region Glide Turn Phase Bypass
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
theorem stable_other (e : Change I d p L left (y::right)) (old : Law I f)
    (high : y∈I.side (!d)) (path : Full.Receipt I d p L f F j skipped) :
    Anchored I d f F := by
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
      | direct => exact splice_stable e old
theorem paid (safe : Safe I d p L) (pass : Starts I d p L) (ready : Ready a I dir l r A B es)
    (old : Law I f) (next : Law target_ F)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (path_ : Full.Receipt I d p L f F j skipped) :
    150*j+350*skipped.length+potential target_ d F≤potential I d f+650+500*(fresh_).length := by
  rcases pass with ⟨allowed,front⟩|⟨_,_,alone⟩|⟨left,right,b,y,cut,low,own,high,gone,block⟩
  · obtain ⟨_,_,_,e,h⟩ := allowed.edit ready legal away dis
    exact Sliding.paid e front safe ready old next h path_
  · have bound := Clearing.cleared safe path_ ready.legal old legal away dis (absent ready legal alone.gone away) alone
    omega
  · have gap : Gap I d p L left (y::right) := ⟨cut,by simpa [low] using own,by simpa using high,
      gone,legal,absent ready legal gone away,away,was_exclusive away dis⟩
    have bound := Clearing.paid safe path_ ready.legal old dis gap low block
    omega

def joint (I : Inputs) (f : Mate) := potential I false f+potential I true f

theorem joint_at : joint I f=potential I d f+potential I (!d) f := by
  cases d
  · rfl
  · exact Nat.add_comm _ _

theorem joint_cap : joint I f≤800*(I.left.length+I.right.length) := by
  have a : potential I false f≤800*I.right.length := cap
  have b : potential I true f≤800*I.left.length := cap
  unfold joint
  omega

theorem alone_anchored (alone : Alone I d p L left right) (e : Change I d p L left right)
    (law : Law I f) (path : Full.Receipt I d p L f F j skipped) : Anchored I d f F := by
  have away : p∉I.side (!d) := fun h => distinct e.off e.legal.present h rfl
  have single : Region.Single I d p L := by
    intro z m own
    exact False.elim (distinct e.dis own (by rw [Solo.other_after];exact alone.sibling m) rfl)
  have final : F=spliced f p L := by
    rcases path.single single away e.dis with orig|res
    · exact (alone.path e.off orig).1
    · exact res.1
  rw [final];exact splice_stable e law

end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
