module

public import DCH.Merger.Machine.ScanPivotNativeSwingFace
import Mathlib.Tactic

/-! An edited winner is a new right guard of the residual interval. Climb toward it from the existing opposing left guard. -/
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

namespace Zig.Swing
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

open Trim
variable {b : Point} {T cold_ : List Point}

def Enabled (J : Inputs) (d g : Bool) (left P : List Point) :=
  d≠g ∧ P≠[] ∧ ∃b∈left.getLast?, b∈J.side g

inductive Plan (J : Inputs) (d g : Bool) (left P Q : List Point) (y : Point) :
    List Point → ℕ → Prop
  | off (closed : ¬Enabled J d g left P) : Plan J d g left P Q y P 0
  | stay {T : List Point} {x : Point}
      (on : Enabled J d g left P) (face : Face left y P T x)
      (hold : ¬Move x y Q.getLast?) : Plan J d g left P Q y (T++[x]) 0
  | slide {T R : List Point} {x b q : Point} {j : ℕ}
      (on : Enabled J d g left P) (face : Face left y P T x)
      (advance_ : Move x y Q.getLast?) (high : Q.getLast?=some q)
      (low : left.getLast?=some b) (path : Glide.Climb J g q b R j) :
      Plan J d g left P Q y R j

theorem enabled_route (path : Memo.Route J f d U L V left arc right g Q y P cold_ F)
    (seed : Seeded J d U L V left arc right g Q y)
    (on : Enabled J d g left P) : Head J g y P ∧ Pass left.getLast? y P := by
  cases path with
  | direct same => exact False.elim (on.1 same)
  | @consult T _ _ diff lookup =>
    have head_ := lookup.head seed.site.visible
    unfold reduced at on ⊢
    split
    · exact ⟨head_,by assumption⟩
    · rename_i bad
      exact False.elim (on.2.1 (by simp [bad]))

theorem plan (path : Memo.Route J f d U L V left arc right g Q y P cold_ F)
    (seed : Seeded J d U L V left arc right g Q y)
    (split : J.side d=bounded U L V++V.tail) :
    ∃R j,Plan J d g left P Q y R j := by
  by_cases on : Enabled J d g left P
  · obtain ⟨head_,pass⟩ := enabled_route path seed on
    obtain ⟨b,low,own⟩ := on.2.2
    have site := (path.chosen seed split).site
    obtain ⟨T,x,face⟩ := first site head_ own low pass on.2.1
    by_cases go : Move x y Q.getLast?
    · obtain ⟨q,high,wins⟩ := go
      obtain ⟨_,_,cut⟩ := List.append_of_mem own
      obtain ⟨_,_,walk⟩ := Glide.climb (y:=q) cut
      exact ⟨_,_,.slide on face ⟨_,high,wins⟩ high low walk⟩
    · exact ⟨_,_,.stay on face go⟩
  · exact ⟨_,_,.off on⟩

theorem enabled_owner (on : Enabled J d g left P) (low : left.getLast?=some b) :
    b∈J.side g := by
  obtain ⟨z,eq,h⟩ := on.2.2
  exact Option.some.inj ((show left.getLast?=some z from eq).symm.trans low) ▸ h

theorem lower (site : Slice J left (arc++[q]) right g P Q y)
    (owned : b∈J.side g) (low : left.getLast?=some b) :
    Glide.Lower (J.side g) q b := by
  have vis := site.bound low
  have targetVis : q∈J.visible := by simp [site.cut]
  have lt := site.toward (show q∈arc++[q] by simp) _ low
  refine ⟨owned,lt,?_⟩
  intro z hz zb
  have slope := upperVertex_slopes (mem_upperChain.mp vis)
    (Tangent.side_subset _ _ (List.mem_toFinset.mpr hz))
    (upperVertices_subset _ (mem_upperChain.mp targetVis)) zb lt
  rw [←dual_le_left (zb.trans lt),←dual_eq_slope lt,dual_le_left zb]
  exact slope.le

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
