module

public import DCH.Merger.Machine.ScanPivotNativeBackDescending
import Mathlib.Tactic

/-! Idle edits preserve the parked contact. In reverse orientation its rank increases by at most the number of inserted points, and in forward orientation its rank drops by at most one. -/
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

theorem prefix_add : prefixLen (splice p L P) x≤prefixLen P x+L.length := by
  induction P with
  | nil => simp [splice,prefixLen]
  | cons q P ih =>
    by_cases eq : q=p
    · have h := List.length_filter_le (fun z : Point => decide (z.1<x.1)) L
      subst q
      by_cases lt : p.1<x.1 <;> simp [splice,prefixLen,lt] at * <;> omega
    · by_cases lt : q.1<x.1 <;> simp [splice,eq,prefixLen,lt] at * <;> omega

theorem rank_add (id : new_ (!d)=wallet (!d)) :
    pos new_ target_ (!d) u ≤ pos wallet I (!d) u+L.length := by
  unfold pos rank revive
  rw [id,Bool.not_not,Solo.side_after]
  cases prior _ u with
  | none => simp
  | some x => exact prefix_add

theorem Receipt.other (receipt : Receipt I d p L f wallet F new_ k j skipped)
    (next : Next I d p y) : new_ (!d)=wallet (!d) := by
  obtain ⟨_,_,_,_,app,path⟩ := receipt
  exact (path.other next).trans app.other

theorem Receipt.idle (receipt : Receipt I d p L f wallet F new_ k j skipped)
    (ok : I.Legal) (valid : Relay.Valid I wallet) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (next : Next I d p y) (hit : wallet (!d)=some (u,x)) :
    reserveAt target_ new_ (!d) u g≤reserveAt I wallet (!d) u g+150+650*L.length := by
  have id := receipt.other next
  have eq : revive bare new_ (!d) u=revive bare wallet (!d) u := by simp [revive,id]
  have low : pos wallet I (!d) u≤pos new_ target_ (!d) u+1 := by
    unfold pos
    rw [Bool.not_not]
    exact Dual.marked ok legal (fun _ _ => eq)
  have high := rank_add (I:=I) (p:=p) (L:=L) (u:=u) id
  have zone := Relay.available legal away dis (valid _ _ _ hit).1 next
  have length_ := (Anchor.other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=u)).1
  unfold reserveAt
  split <;> omega

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
