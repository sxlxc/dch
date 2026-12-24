module

public import DCH.Merger.Machine.ScanPivotNativeStrideSwap
import Mathlib.Tactic

/-! A resumed prepass charges every advance to rank gain even when the retained guard is several visible edges behind the pivot. -/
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

namespace Zig.Stride
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

inductive Move (I : Inputs) (d : Bool) (p : Point) (left right : List Point)
    (f : Mate) (wallet : Wallet) : Mate → ℕ → Prop
  | regular {F : Mate} {j : ℕ} (test : Same I d right → ¬Jump I d left p wallet)
      (path : Anchor.Move I d p left right f F j) : Move I d p left right f wallet F j
  | leap {u x y : Point} {R : List Point} {j : ℕ}
      (at_ : y∈right.head?) (side : y∈I.side d)
      (nil_ : mixed I left.getLast? p=none) (hit : wallet d=some (u,x)) (lt : u.1<p.1)
      (path : Glide.Route I (!d) y (cursor f u y (I.side (!d))) R j) :
      Move I d p left right f wallet (enroll f (target R y) y) j

theorem choose (law : Law I f) (valid : Relay.Valid I wallet) (hp : p∈I.side d) (dis : exclusive I)
    (cut : I.visible=left++p::right) : ∃F j,Move I d p left right f wallet F j := by
  by_cases h : Same I d right ∧ Jump I d left p wallet
  · obtain ⟨⟨y,at_,side⟩,nil_,u,x,hit,lt⟩ := h
    have ⟨vy,step⟩ := advance_guard cut at_
    obtain ⟨hu,vu⟩ := (valid _ _ _ hit).1
    obtain ⟨_,_,path⟩ := Glide.route (initial_cursor dis law hu side vu vy (lt.trans step))
    exact ⟨_,_,.leap at_ side nil_ hit lt path⟩
  · obtain ⟨_,_,go⟩ := Anchor.choose_move law hp dis cut
    exact ⟨_,_,.regular (fun a b => h ⟨a,b⟩) go⟩

theorem progress (law : Law I f) (ok : I.Legal) (valid : Relay.Valid I wallet) (dis : exclusive I)
    (cut : I.visible=left++p::right) (at_ : y∈right.head?) (side : y∈I.side d)
    (hit : wallet d=some (u,x)) (lt : u.1<p.1)
    (path : Glide.Route I (!d) y (cursor f u y (I.side (!d))) R j) :
    let F := enroll f (target R y) y
    Law I F ∧ Memo.Active F y ∧ j+rank f u (I.side (!d))≤rank F y (I.side (!d)) := by
    have ⟨vy,step⟩ := advance_guard cut at_
    obtain ⟨hu,vu⟩ := (valid _ _ _ hit).1
    have init := initial_cursor dis law hu side vu vy (lt.trans step)
    obtain ⟨head_,prev,_⟩ := path.support vy ok init rfl
    have hy := upperVertices_subset _ (mem_upperChain.mp vy)
    have hx : target R y∈I.points := by
      unfold target
      cases eq : R.getLast? with
      | none => exact hy
      | some x => exact Tangent.side_subset _ _ (List.mem_toFinset.mpr (head_.members (List.mem_of_getLast? eq)))
    have own : y∈I.side (!(!d)) := by simpa using side
    have chosen : Hit I (!d) y (enroll f (target R y) y) R :=
      ⟨by unfold enroll;split;exact congrArg some (by assumption);simp,head_⟩
    rw [←rank_of_hit ok chosen] at prev

    exact ⟨law.enroll hx hy (head_.directed own),chosen.active own,prev⟩

theorem Move.active (mv : Move I d p left right f wallet F j)
    (law : Law I f) (valid : Relay.Valid I wallet) (ok : I.Legal)
    (hp : p∈I.side d) (dis : exclusive I) (cut : I.visible=left++p::right) :
    Law I F ∧ j≤(I.side (!d)).length ∧ ∀y∈right.head?,y∈I.side d → Memo.Active F y := by
  cases mv with
  | regular _ path =>
    obtain ⟨h,k,next⟩ := path.sweep law ok hp dis cut
    exact ⟨h,k,fun _ pos high => (next _ pos high).1⟩
  | leap at_ side _ hit lt path =>
    obtain ⟨after,on,charge⟩ := progress law ok valid dis cut at_ side hit lt path
    refine ⟨after,le_trans (Nat.le_add_right _ _) (le_trans charge rank_le),?_⟩
    intro z hz _
    have id := Option.some.inj (Option.mem_def.mp at_ |>.symm.trans hz)
    exact id ▸ on

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
