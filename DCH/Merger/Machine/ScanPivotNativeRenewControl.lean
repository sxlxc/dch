module

public import DCH.Merger.Machine.ScanPivotNativeRenewCall
import Mathlib.Tactic

/-! A geometric admission criterion for arbitrary direction changes. A decrease of the guard can reuse a tangent which either spans the entire window or supports both guards. -/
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

namespace Zig.Renew
open March Memo Trim Glide Region Anchor Relay
open Shield (marks Test Trace)
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def Lower (I : Inputs) (d : Bool) (left : List Point) (u : Point) :=
  ∀x∈I.side (!d),Ceiling (I.side (!d)) u (some x) → Shield.Screen left.getLast? u x

def Pass (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet) :=
  Accept I d p f wallet ∨ ∃left y right,I.visible=left++p::y::right ∧ Swing.Eligible I d p L y ∧
    Handoff.Enter I d left y (Shield.spot wallet d)

def Calm (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  ∃left y right,I.visible=left++p::y::right ∧ Swing.Eligible I d p L y ∧
    ∀u,Public I d u → y.1<u.1 → Back.Common I d u y ∨ Lower I d left u

theorem Calm.pass (h : Calm I d p L) (off : exclusive I) (valid : Relay.Valid I wallet) :
    Pass I d p L f wallet := by
  obtain ⟨left,y,right,cut,eligible,back⟩ := h
  have ordinary (enter : Handoff.Enter I d left y (Shield.spot wallet d)) :
      Pass I d p L f wallet := .inr ⟨_,_,_,cut,eligible,enter⟩
  cases e : wallet d with
  | none => exact ordinary (.inl (by rw [Shield.spot,e];exact trivial))
  | some pair =>
    obtain ⟨u,x⟩ := pair
    have high := valid d u x e
    have here : Shield.spot wallet d=.vertex u := by rw [Shield.spot,e]
    rcases le_or_gt u.1 y.1 with earlier|later
    · exact ordinary (.inl (by rw [here];exact earlier))
    rcases back _ high.1 later with common|lower
    · exact ordinary (.inr ⟨_,here,common⟩)
    have py := (advance_guard cut (show y∈(y::right).head? from rfl)).2
    have ne : u≠p := fun v => (py.trans later).ne' (congrArg Prod.fst v)
    have span : Shield.Spans left.getLast? y u x := by
      refine ⟨later.le,?_⟩
      exact (Relay.Directed.vertices off high.2.1 high.1.1).imp_right
        (fun h => lower x h.1 h.2)
    exact .inl ⟨⟨_,_,cut,_,rfl,eligible.1,.inr (.inl ⟨_,_,e,span⟩)⟩,by simp [Pivot,e,ne]⟩

theorem Calm.last (high : y∈I.side d) (cut : I.visible=left++p::y::right)
    (top : ∀u,Public I d u → u.1≤y.1) : Calm I d p [] :=
  ⟨_,_,_,cut,⟨high,_,_,cut,.inl rfl⟩,fun u vis gt => (gt.not_ge (top u vis)).elim⟩

theorem Calm.same (high : y∈I.side d) (cut : I.visible=left++p::y::right)
    (gap : ∀u,Public I d u → y.1≤u.1 → ∀x∈I.side (!d),x.1<u.1 → Shield.Screen left.getLast? u x) :
    Calm I d p L := by
  have permit : Swing.Eligible I d p L y := by
    refine ⟨high,_,_,cut,.inr (.inl (.inl ?_))⟩
    rw [Solo.other_after]
    intro x hx lt
    obtain ⟨b,hb,block⟩ := gap y ⟨high,(advance_guard cut (show y∈(y::right).head? from rfl)).1⟩ le_rfl _ hx lt
    exact ⟨b,hb,fun good => block good.2⟩
  exact ⟨_,_,_,cut,permit,fun u m lt => .inr (fun x hx support => gap _ m lt.le x hx support.1)⟩

end Zig.Renew

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
