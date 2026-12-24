module

public import DCH.Merger.Machine.ScanPivotNativeZigRun
import Mathlib.Tactic

/-! A post-edit search path exists for every disjoint input and every visible splice, regardless of the number of ownership changes. Its extra charge is exactly the list of discarded candidates. -/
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

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

variable {R : List Point}

inductive Plan (J : Inputs) (left R right : List Point) : List Point → Prop
  | empty (none_ : R=[]) (end_ : right=[]) : Plan J left R right []
  | search {arc rest : List Point} {d : Bool} {Q : List Point} {y : Point} {skipped : List Point}
      (far_ : far J right=some y) (part : R++right.head?.toList=arc++[y]) (sub : arc⊆R)
      (walk : Trail J left arc rest d (J.side d) Q y skipped) :
      Plan J left R right skipped

theorem segment (ok : J.Legal) (dis : exclusive J)
    (cut : J.visible=left++arc++y::right) :
    ∃d Q skipped,Trail J left arc right d (J.side d) Q y skipped := by
  have mem : y∈J.visible := cut ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨g,own⟩ := Retained.visible_owned _ mem
  obtain ⟨Q,tail,part⟩ := List.append_of_mem own
  exact ⟨!g,Q,trail ⟨ok,dis,cut,⟨tail,by simpa using part⟩,⟨[],by simp⟩,fun _ _ hit => hit⟩⟩

theorem plan (ok : J.Legal) (dis : exclusive J) (cut : J.visible=left++R++right) :
    ∃skipped,Plan J left R right skipped := by
  cases right with
  | cons y ys =>
    obtain ⟨_,_,_,walk⟩ := segment ok dis cut
    exact ⟨_,.search rfl rfl (List.Subset.refl _) walk⟩
  | nil =>
    cases R using List.reverseRecOn with
    | nil => exact ⟨_,.empty rfl rfl⟩
    | append_singleton arc y =>
      obtain ⟨_,_,_,walk⟩ := segment (right:=[]) (arc:=arc) (y:=y) ok dis (by simpa using cut)
      exact ⟨_,.search (by simp [far,cut]) (by simp) (fun _ m => List.mem_append_left _ m) walk⟩

theorem count_le (edge : Option Point) (xs : List Point) : count edge xs≤xs.length :=
  List.length_filter_le _ _

theorem Plan.limit (p : Plan J left R right skipped) :
    skipped.length+R.length≤J.left.length+J.right.length := by
  cases p with
  | empty none_ => simp [none_]
  | @search arc rest d Q y bad _ part _ walk =>
    obtain ⟨tail,eq⟩ := walk.site.own
    have len := congrArg List.length eq
    have len' := congrArg List.length part
    simp only [List.length_append,List.length_nil,List.length_cons] at len len'
    have total : (J.side d).length+(J.side (!d)).length=J.left.length+J.right.length := by
      cases d <;> simp [Inputs.side,add_comm]
    have cap := walk.limit
    have le := count_le left.getLast? (J.side d)
    have more := count_le left.getLast? Q
    omega

theorem Plan.cost (p : Plan J left R right skipped) :
    skipped.length≤count left.getLast? J.left+count left.getLast? J.right := by
  cases p with
  | empty => simp
  | @search arc rest d Q y bad _ part _ walk =>
    obtain ⟨tail,eq⟩ := walk.site.own
    have total : count left.getLast? (J.side d)+count left.getLast? (J.side (!d))=
        count left.getLast? J.left+count left.getLast? J.right := by
      cases d <;> simp [Inputs.side,add_comm]
    have le : count left.getLast? Q≤count left.getLast? (J.side (!d)) := by
      simp [count,eq]
    have cap := walk.limit
    omega

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
