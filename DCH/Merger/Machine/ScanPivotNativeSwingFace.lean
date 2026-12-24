module

public import DCH.Merger.Machine.ScanPivotNativeSwingTie
import Mathlib.Tactic

/-! One extra predecessor read suffices for the unique tied edge of a strictly convex source. -/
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

variable {b : Point} {T : List Point}

inductive Face (left : List Point) (y : Point) : List Point → List Point → Point → Prop
  | direct {P : List Point} {x : Point}
      (pass : Good left.getLast? P.getLast? x y) : Face left y (P++[x]) P x
  | tied {P : List Point} {x z : Point}
      (bad : ¬Good left.getLast? (P++[z]).getLast? x y)
      (pass : Good left.getLast? P.getLast? z y) : Face left y (P++[z]++[x]) P z

theorem first (site : Slice J left arc right g P Q y)
    (head_ : Head J g y P) (earlier : b∈J.side g)
    (low : left.getLast?=some b) (pass : Pass left.getLast? y P)
    (nonempty : P≠[]) : ∃T x,Face left y P T x := by
  cases P using List.reverseRecOn with
  | nil => contradiction
  | append_singleton P x =>
    by_cases direct : Good left.getLast? P.getLast? x y
    · exact ⟨_,_,.direct direct⟩
    have high : Ceiling (J.side g) y (some x) := by simpa using head_.cap
    have check := pass x (by simp)
    have bad : ¬∀z∈P.getLast?, Scan.strictTurn z x y :=
      fun m => direct ⟨high.1,check,m⟩
    push Not at bad
    obtain ⟨z,last,flat⟩ := bad
    obtain ⟨T,rfl⟩ := List.getLast?_eq_some_iff.mp last
    exact ⟨_,_,.tied direct (previous site head_ earlier low (check _ low) (not_lt.mpr flat))⟩

theorem Face.good (face : Face left y P T x) : Good left.getLast? T.getLast? x y := by
  cases face <;> assumption

theorem Face.site (face : Face left y P T x) (site : Slice J left arc right g P Q y) :
    Slice J left arc right g (T++[x]) Q y := by
  cases face with
  | direct => exact site
  | tied bad _ => exact site.skip bad

theorem Face.subset (face : Face left y P T x) : T++[x]⊆P := by
  cases face with
  | direct => exact List.Subset.refl _
  | tied => exact fun _ h => List.mem_append_left _ h

theorem Face.exchange (face : Face left y P T x) (site : Slice J left arc right g P Q y)
    (hold : ¬Move x y Q.getLast?) :
    ∃R,arc=R++[x] := by
  rcases (face.site site).steer face.good with ⟨_,eq,_⟩|⟨_,q,_,_,eq,wins⟩
  · exact ⟨_,eq⟩
  · exact False.elim (hold ⟨q,by simp [eq],wins⟩)

theorem Face.advance (face : Face left y P T x) (site : Slice J left arc right g P Q y)
    (advance_ : Move x y Q.getLast?) (high : Q.getLast?=some q) :
    ∃R,arc=R++[q] := by
  rcases (face.site site).steer face.good with ⟨_,_,no⟩|⟨_,z,_,eq,hz,_⟩
  · exact False.elim (no advance_)
  · have same : z=q := Option.some.inj ((show Q.getLast?=some z by simp [hz]).symm.trans high)
    exact ⟨_,same ▸ eq⟩

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
