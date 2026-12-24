module

public import DCH.Merger.Machine.ScanPivotNativeMemoGuard
import Mathlib.Tactic

/-! The cold predecessor search visits precisely the suffix charged to its first use. The contact is retained even when the guard test lets us drop the entire prefix. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

inductive Retreat (J : Inputs) (arc right : List Point) (g : Bool) (Q : List Point) (y : Point) :
    List Point → List Point → List Point → Prop
  | empty (site : Slice J [] arc right g [] Q y) : Retreat J arc right g Q y [] [] []
  | stop (P : List Point) (x : Point) (site : Slice J [] arc right g (P++[x]) Q y)
      (pass : Good none P.getLast? x y) : Retreat J arc right g Q y (P++[x]) (P++[x]) []
  | step {P R skipped : List Point} {x : Point} (site : Slice J [] arc right g (P++[x]) Q y)
      (bad : ¬Good none P.getLast? x y)
      (tail : Retreat J arc right g Q y P R skipped) :
      Retreat J arc right g Q y (P++[x]) R (x::skipped)

theorem retreat (site : Slice J [] arc right g P Q y) :
    ∃R skipped,Retreat J arc right g Q y P R skipped := by
  induction P using List.reverseRecOn with
  | nil => exact ⟨_,_,.empty site⟩
  | append_singleton P x ih =>
    by_cases pass : Good none P.getLast? x y
    · exact ⟨_,_,.stop P x site pass⟩
    obtain ⟨_,_,tail⟩ := ih (site.skip pass)
    exact ⟨_,_,.step site pass tail⟩

theorem Retreat.best (t : Retreat J arc right g Q y P R skipped) :
    P=R++skipped.reverse ∧ Best P y R.getLast? := by
  induction t with
  | empty => exact ⟨rfl,by simp [Best]⟩
  | stop P x site pass => exact ⟨by simp,by simpa using Best.pass site pass⟩
  | step site bad _ ih => exact ⟨by simp [ih.1],ih.2.extend site bad⟩

theorem Retreat.complete (t : Retreat J arc right g Q y (J.side g) P skipped)
    (vis : y∈J.visible) : Head J g y P :=
  ⟨⟨_,t.best.1⟩,t.best.2.support vis⟩

theorem Retreat.beginning (site : Slice J left arc right g (J.side g) Q y) :
    ∃P skipped,Retreat J (left++arc) right g Q y (J.side g) P skipped :=
  retreat ⟨site.ok,site.dis,by simpa using site.cut,site.own,site.other,fun _ _ h => h⟩

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
