module

public import DCH.Merger.Machine.ScanPivotNativeMemoWalk
import Mathlib.Tactic

/-! The reserved handle slot stores a reciprocal pair. A self-link denotes an empty left range. A deletion unlinks at most one pair, so no retained search can dereference a retired address. -/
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

abbrev Mate := Point → Option Point

variable {f : Mate}

def Directed (J : Inputs) (x y : Point) :=
  ∃g : Bool,y∈J.side (!g) ∧ ((x=y ∧ Ceiling (J.side g) y none) ∨
    (x∈J.side g ∧ Ceiling (J.side g) y (some x)))

structure Law (J : Inputs) (f : Mate) : Prop where
  close : ∀y∈J.points,∀x∈f y,x∈J.points ∧ f x=some y
  cap : ∀y∈J.points,∀x∈f y,x.1≤y.1 → Directed J x y

def detach (f : Mate) (p : Point) : Mate :=
  fun q => if q=p ∨ f p=some q then none else f q

def enroll (f : Mate) (x y : Point) : Mate :=
  fun q => if q=x then some y else if q=y then some x else detach (detach f x) y q

def target (P : List Point) (y : Point) := P.getLast?.getD y

theorem Directed.keep (prev : Directed I x y) (legal : LegalReplace I d p L)
    (first : x≠p) (second : y≠p) : Directed target_ x y := by
  obtain ⟨g,side,a|b⟩ := prev
  · exact ⟨g,keep_side side second,.inl ⟨a.1,a.2.keep legal⟩⟩
  · exact ⟨g,keep_side side second,.inr ⟨keep_side b.1 first,b.2.keep legal⟩⟩

theorem Directed.le (a : Directed J x y) : x.1≤y.1 := by
  obtain ⟨_,_,b|c⟩ := a
  · exact le_of_eq (congrArg Prod.fst b.1)
  · exact c.2.1.le

theorem Directed.eq (a : Directed J x y) (h : y.1≤x.1) : x=y := by
  obtain ⟨_,_,b|c⟩ := a
  · exact b.1
  · exact False.elim (c.2.1.not_ge h)

theorem Head.directed (h : Head J g y P) (own : y∈J.side (!g)) : Directed J (target P y) y := by
  have cap := h.cap
  unfold target
  cases eq : P.getLast? with
  | none => exact ⟨g,own,.inl ⟨rfl,eq ▸ cap⟩⟩
  | some x => exact ⟨g,own,.inr ⟨h.members (List.mem_of_getLast? eq),eq ▸ cap⟩⟩

theorem Law.detach (old : Law J f) (hp : p∈J.points) : Law J (Memo.detach f p) := by
  have keep (q) (hq : q∈J.points) (a) (pair : a∈Memo.detach f p q) :
      a∈f q ∧ a≠p ∧ f p≠some a := by
    unfold Memo.detach at pair
    split at pair
    · contradiction
    rename_i ne
    obtain ⟨_,back⟩ := old.close _ hq _ pair
    refine ⟨pair,fun eq => ne (.inr (eq ▸ back)),?_⟩
    intro also
    exact ne (.inl (Option.some.inj (back.symm.trans (old.close p hp _ also).2)))
  constructor
  · intro q hq a pair
    obtain ⟨orig,off,ne⟩ := keep _ hq _ pair
    obtain ⟨ok,b⟩ := old.close _ hq _ orig
    exact ⟨ok,by simp [Memo.detach,off,ne,b]⟩
  · intro q hq a pair
    exact old.cap _ hq _ (keep _ hq _ pair).1

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
