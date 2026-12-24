module

public import DCH.Merger.Machine.ScanPivotNativeReboundRun
import Mathlib.Tactic

/-! The inexpensive geometric case requires one surviving point of the other list on each side. No hypothesis concerns the report or the eventual bridge. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def Window (J : Inputs) (d : Bool) (U L V left right : List Point) :=
  (bounded U L V).dropLast.getLast?=U.dropLast.getLast? ∧
  (∃b∈left.getLast?,b∈J.side (!d)) ∧ (∃y∈right.head?,y∈J.side (!d))

def Special (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  ∃U V left right,Tie.Cut I d p L U V ∧ I.visible=left++p::right ∧
    Window I d U L V left right

theorem Special.view (h : Special I d p L) (view : Tie.Cut I d p L U V)
    (cut : I.visible=left++p::right) :
    Window target_ d U L V left right := by
  obtain ⟨_,_,_,_,other,eq,mode⟩ := h
  obtain ⟨rfl,rfl⟩ := same_position cut eq
  obtain ⟨rfl,rfl⟩ := unique_position view.left other.left (view.old.symm.trans other.old)
  simpa only [Window,Solo.other_after] using mode

theorem Special.maximal (view : Tie.Cut I d p [] U [])
    (cut : I.visible=left++p::y::right)
    (low : b∈left.getLast?) (own : b∈I.side (!d)) (high : y∈I.side (!d)) :
    Special I d p [] :=
  ⟨_,_,_,_,view,cut,by simp [bounded],⟨_,low,own⟩,⟨_,rfl,high⟩⟩

theorem Special.minimal (view : Tie.Cut I d p [] [] V)
    (cut : I.visible=left++p::y::right)
    (low : b∈left.getLast?) (own : b∈I.side (!d)) (high : y∈I.side (!d)) :
    Special I d p [] := by
  refine ⟨_,_,_,_,view,cut,?_,⟨_,low,own⟩,⟨_,rfl,high⟩⟩
  cases V <;> simp [bounded]

theorem Special.singleton (view : Tie.Cut I d p [q] [] [])
    (cut : I.visible=left++p::y::right)
    (low : b∈left.getLast?) (own : b∈I.side (!d)) (high : y∈I.side (!d)) :
    Special I d p [q] :=
  ⟨_,_,_,_,view,cut,by simp [bounded],⟨_,low,own⟩,⟨_,rfl,high⟩⟩

theorem signal (h : Window J d U L V left right)
    (at_ : far J right=some y)
    (seed : Seeded J d U L V left arc seen g Q y)
    (path : Memo.Route J f d U L V left arc seen g Q y P cold_ F)
    (shift : Swing.Plan J d g left P Q y T j) :
    Last J d g left T U.dropLast.getLast? ∧ cold_=[] := by
  obtain ⟨mark,lo,z,pos,own⟩ := h
  obtain ⟨tail,rfl⟩ := List.head?_eq_some_iff.mp pos
  obtain rfl : z=y := Option.some.inj at_
  have same : g=d := by simpa using Trim.unique_owner seed.site.dis seed.site.own_y own
  subst g
  cases path with
  | consult wrong _ => contradiction
  | direct =>
    cases shift with
    | stay on _ _ => exact False.elim (on.1 rfl)
    | slide on _ _ _ _ _ => exact False.elim (on.1 rfl)
    | off => exact ⟨⟨rfl,by simpa [prefixOf] using mark,lo⟩,rfl⟩

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
