module

public import DCH.Merger.Machine.ScanPivotNativeShieldLocal
import Mathlib.Tactic

/-! Input-only criteria for automatic payment. Horizontal separation suffices on either side whenever the old neighbors do not change source. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open RimDelete (Maximum)
open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {log_ : Trace}

def Clear (I : Inputs) (d : Bool) (p : Point) :=
  ∃left y right,I.visible=left++p::y::right ∧ y∈I.side d ∧ Outside (I.side (!d)) left.getLast? y

def Horizontal (I : Inputs) (d : Bool) :=
  (∀a∈I.side d,∀b∈I.side (!d),a.1≤b.1) ∨ (∀a∈I.side d,∀b∈I.side (!d),b.1≤a.1)

def Internal (I : Inputs) (d : Bool) (p : Point) :=
  ∃left u y right,I.visible=(left++[u])++p::y::right ∧ u∈I.side d ∧ y∈I.side d

theorem Internal.clear (h : Internal I d p) (horizontal : Horizontal I d) : Clear I d p := by
  obtain ⟨left,u,y,right,cut,lo,hi⟩ := h
  refine ⟨_,_,_,cut,hi,?_⟩
  rcases horizontal with lower|upper
  · exact .inl (fun x hx => lower _ hi _ (List.mem_of_mem_head? hx))
  cases last : (I.side (!d)).getLast? with
  | none =>
    have empty_ := List.getLast?_eq_none_iff.mp last
    exact .inl (by simp [empty_])
  | some x =>
    exact .inr ⟨x,last,u,by simp,upper _ lo _ (List.mem_of_getLast? last)⟩

theorem Clear.test (h : Clear I d p) : Test I d p f wallet := by
  obtain ⟨left,y,right,cut,high,pass⟩ := h
  exact ⟨_,_,cut,_,rfl,high,.inl pass⟩

def Simple : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => (Maximum I e.side e.point e.packet ∨ Clear I e.side e.point) ∧ Simple (e.next I) es

theorem simple (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped log_)
    (path : Simple before.input jobs) : Covered before.input jobs log_ := by
  induction run with
  | nil => exact trivial
  | cons head _ ih =>
    obtain ⟨step,tail⟩ := path
    exact ⟨step.imp_right Clear.test,head.update ▸ ih (head.update ▸ tail)⟩

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
