module

public import DCH.Merger.Machine.ScanPivotNativeDualJourney
public import DCH.Machine.RegisterBank
import Mathlib.Tactic

/-! Independent retained fingers for the two chains. An edited contact may occupy the reciprocal slot of the idle finger. -/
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

namespace Zig.Relay
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

abbrev Wallet := Bool → Option (Point × Point)

def empty : Wallet := fun _ => none

def renew (wallet : Wallet) (d : Bool) (y x : Point) : Wallet :=
  fun g => if g=d then some (y,x) else wallet g

def Valid (I : Inputs) (wallet : Wallet) :=
  ∀d y x,wallet d=some (y,x) → Public I d y ∧ Directed I x y ∧ x∈I.points

def revive (f : Mate) (wallet : Wallet) (d : Bool) : Mate :=
  match wallet d with
  | none => f
  | some (y,x) => enroll f x y

variable {wallet : Wallet}

theorem Valid.empty : Valid I Relay.empty := by intro d y x h;cases h

theorem Valid.law (valid : Valid I wallet) (old : Law I f) : Law I (revive f wallet d) := by
  unfold revive
  cases eq : wallet d with
  | none => exact old
  | some pair =>
    obtain ⟨y,x⟩ := pair
    obtain ⟨hy,rel,hx⟩ := valid d y x eq
    exact old.enroll hx (upperVertices_subset _ (mem_upperChain.mp hy.2)) rel

theorem revive_at (eq : wallet d=some (y,x)) : revive f wallet d y=some x := by
  unfold revive
  rw [eq]
  change enroll f x y y=some x
  unfold enroll
  split
  · exact congrArg some (by assumption)
  · simp

theorem Directed.vertices (off : exclusive I) (rel : Directed I x y) (hy : y∈I.side d) :
    x=y ∨ x∈I.side (!d) ∧ Ceiling (I.side (!d)) y (some x) := by
  obtain ⟨g,hit,self|cap⟩ := rel
  · exact Or.inl self.1
  · have eq : g=(!d) := by rw [←unique_owner off hit hy]; simp
    exact Or.inr (eq ▸ cap)

theorem Valid.renew (old : Valid I wallet) (off : exclusive I) (legal : LegalReplace I d p L)
    (cut : I.visible=left++p::y::right) (high : y∈I.side d) (rel : Directed I x y)
    (hx : x∈I.points) : Valid target_ (Relay.renew wallet d y x) := by
  have vy := advance_guard cut (show y∈(y::right).head? from rfl)
  have keep : y≠p := fun eq => vy.2.ne' (congrArg Prod.fst eq)
  intro g u q eq
  by_cases side : g=d
  · subst g
    obtain ⟨rfl,rfl⟩ : y=u ∧ x=q := by simpa [Relay.renew] using eq
    have safe : x≠p := by
      rcases Directed.vertices off rel high with rfl|opp
      · exact keep
      · exact Ne.symm (distinct off legal.present opp.1)
    exact ⟨⟨keep_side high keep,legal.survivors vy.1 keep⟩,rel.keep legal safe keep,retains_input hx safe⟩
  · have id : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
    have link := old g u q (by simpa [Relay.renew,side] using eq)
    subst g
    obtain ⟨hu,rel',hq⟩ := link
    have away : u≠p := Ne.symm (distinct off legal.present hu.1)
    have safe : q≠p := by
      rcases Directed.vertices off rel' hu.1 with rfl|opp
      · exact away
      · rw [Bool.not_not] at opp
        intro eq
        subst q
        exact (Dual.prev cut legal.present high).excludes off hu.1 hu.2 opp.2
    exact ⟨⟨keep_side hu.1 away,legal.survivors hu.2 away⟩,rel'.keep legal safe away,retains_input hq safe⟩

end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
