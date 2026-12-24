module

public import DCH.Merger.Machine.ScanPivotNativeMemoRun
import Mathlib.Tactic

/-! The complete receipt records the new cache and all output-independent traversal costs. No unchanged point can occur twice in a receipt. -/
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

variable {f F : Mate}

inductive Survey (J : Inputs) (d : Bool) (U L V : List Point) (left R right : List Point) (f : Mate) : Mate → List Point → Prop
  | empty (none_ : R=[]) (end_ : right=[]) : Survey J d U L V left R right f f []
  | search {arc rest : List Point} {g : Bool} {Q : List Point} {y : Point} {P cold_ skipped : List Point} {F : Mate}
      (far_ : far J right=some y) (part : R++right.head?.toList=arc++[y]) (sub : arc⊆R)
      (ready : Seeded J d U L V left arc rest g Q y)
      (path : Route J f d U L V left arc rest g Q y P cold_ F)
      (walk : Trail J left arc rest g P Q y skipped) :
      Survey J d U L V left R right f F (cold_++due J d (clip U.dropLast.getLast? skipped))

theorem survey (old : Law target_ f) (ok : I.Legal) (legal : LegalReplace I d p L) (dis : exclusive target_)
    (cut : Tie.Cut I d p L U V) (before : I.visible=left++p::right)
    (now : (target_).visible=left++fresh_++right) :
    ∃F skipped,Survey target_ d U L V left fresh_ right f F skipped := by
  cases right with
  | cons y ys =>
    obtain ⟨g,Q,init⟩ := seeded ok legal dis cut before now (List.Subset.refl _)
      (List.mem_append_right _ List.mem_cons_self)
    obtain ⟨_,_,_,open_⟩ := route old init
    obtain ⟨_,path⟩ := trail (open_.chosen init (split_after cut)).site
    exact ⟨_,_,.search rfl rfl (List.Subset.refl _) init open_ path⟩
  | nil =>
    generalize eq : fresh_=R at now ⊢
    cases R using List.reverseRecOn with
    | nil => exact ⟨_,_,.empty rfl rfl⟩
    | append_singleton arc y =>
      have sub : arc⊆fresh_ := fun _ h => eq ▸ List.mem_append_left _ h
      obtain ⟨g,Q,init⟩ := seeded (rest:=[]) (y:=y) ok legal dis cut before (by simpa using now) sub
        (by simp [eq])
      obtain ⟨_,_,_,open_⟩ := route old init
      obtain ⟨_,path⟩ := trail (open_.chosen init (split_after cut)).site
      exact ⟨_,_,.search (by simp [far,now]) (by simp) (fun _ m => List.mem_append_left _ m) init open_ path⟩

theorem Survey.law (t : Survey J d U L V left R right f F skipped) (old : Law J f) : Law J F := by
  cases t with
  | empty => exact old
  | search _ _ _ s path _ => exact path.next s old

theorem Survey.bound (t : Survey J d U L V left R right f F skipped) :
    skipped.Nodup ∧ skipped⊆J.side (!d) ∧ skipped.Disjoint R := by
  cases t with
  | empty => simp
  | search _ part _ s path walk =>
    obtain ⟨nd,own,off⟩ := invoice path s walk
    refine ⟨nd,own,?_⟩
    rw [←part] at off
    exact fun _ h m => off h (List.mem_append_left _ m)

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
