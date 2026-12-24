module

public import DCH.Merger.Machine.ScanPivotNativeBackIdle
import Mathlib.Tactic

/-! A standing credit per side covers its first search. Thereafter the retained contact determines both rank and remaining uncharged opposing vertices. -/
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

namespace Zig.Back
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

variable {k : ℕ}

abbrev Directions := Bool → Bool
abbrev Guards := Bool → Option Point

def guards (wallet : Wallet) : Guards := fun d => (wallet d).map Prod.fst

def shift (a : Guards) (d : Bool) (y : Point) : Guards :=
  fun g => if g=d then some y else a g

def work (I : Inputs) (wallet : Wallet) (d g : Bool) :=
  match guards wallet d with
  | none => 1450*(I.side (!d)).length
  | some u => reserveAt I wallet d u g

def potential (I : Inputs) (wallet : Wallet) (mode : Directions) :=
  work I wallet true (mode true)+work I wallet false (mode false)

variable {mode : Directions}

theorem split (d : Bool) : potential I wallet mode=
    work I wallet d (mode d)+work I wallet (!d) (mode (!d)) := by
  cases d
  · exact Nat.add_comm _ _
  · rfl

theorem cap : potential I wallet mode≤1450*(I.left.length+I.right.length) := by
  have one (d g : Bool) : work I wallet d g≤1450*(I.side (!d)).length := by
    unfold work
    cases guards wallet d with
    | none => exact le_rfl
    | some u => exact le_trans reserve_cap (Nat.mul_le_mul_right _ (by decide))
  unfold potential
  rw [Nat.mul_add]
  exact Nat.add_le_add (one _ _) (one _ _)

def Travel (mode : Directions) (a : Guards) (I : Inputs) (d : Bool) (p : Point)
    (L : List Point) (y : Point) :=
  Next I d p y ∧ (L=[] ∨ Swing.Eligible I d p L y) ∧
    ∀u∈a d,Permitted I d u y (mode d)

theorem Receipt.active (receipt : Receipt I d p L f wallet F new_ k j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (pass : Travel mode (guards wallet) I d p L y) :
    guards new_ d=some y ∧
      180*k+150*j+320*skipped.length+work target_ new_ d (mode d)≤work I wallet d (mode d)+1310 := by
  obtain ⟨⟨own,left,right,cut⟩,rule,next⟩ := pass
  have h : Swing.Eligible I d p L y := rule.elim
    (fun empty => ⟨own,left,right,cut,Or.inl empty⟩) id
  obtain ⟨_,_,_,eq,app,path⟩ := id receipt
  have mid := app.valid valid ready.legal eq
  obtain ⟨_,v,link⟩ := found path ready old mid legal away dis cut h
  have fresh : guards new_ d=some y := by simp [guards,link]
  refine ⟨fresh,?_⟩
  unfold work
  rw [fresh]
  cases pos : wallet d with
  | none =>
    have before : guards wallet d=none := by simp [guards,pos]
    have ⟨probe,nd,part,_⟩ := path.bound ready.legal old mid legal away dis
    have forward := List.Nodup.length_le_of_subset nd part
    have backward := app.limit
    have after := reserve_cap (I:=target_) (wallet:=new_) (d:=d) (u:=y) (g:=mode d)
    rw [Solo.other_after] at after
    rw [before];simp only;omega
  | some pair =>
    obtain ⟨u,x⟩ := pair
    have before : guards wallet d=some u := by simp [guards,pos]
    rw [before]
    exact (receipt.direct ready old valid legal away dis cut h pos (next _ before)).2

theorem Receipt.passive (receipt : Receipt I d p L f wallet F new_ k j skipped)
    (ok : I.Legal) (valid : Relay.Valid I wallet) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (next : Next I d p y) :
    work target_ new_ (!d) g ≤ work I wallet (!d) g+150+1450*L.length := by
  have id : guards new_ (!d)=guards wallet (!d) := by simp [guards,receipt.other next]
  unfold work
  rw [id]
  cases pos : wallet (!d) with
  | none =>
    have before : guards wallet (!d)=none := by simp [guards,pos]
    have bound := (Anchor.other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=p)).1
    rw [before];simp only;omega
  | some pair =>
    obtain ⟨u,x⟩ := pair
    have before : guards wallet (!d)=some u := by simp [guards,pos]
    have bound := receipt.idle (g:=g) ok valid legal away dis next pos
    rw [before];simp only;omega

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
