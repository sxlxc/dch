module

public import DCH.Merger.Machine.ScanPivotNativeBackTrace
import Mathlib.Tactic

/-! The two sweeps have opposite rank charges. Forward jumps use the old lower bound. Backward jumps move to an earlier prefix and settle the prepared contact exactly once. -/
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

def reserveAt (I : Inputs) (w : Wallet) (d : Bool) (u : Point) (down : Bool) :=
  (if down then 180*pos w I d u else 150*((I.side (!d)).length-pos w I d u)) +
    470*(FreshZone I d u).card

theorem pos_le : pos wallet I d u≤(I.side (!d)).length := rank_le

theorem charge (path : Stride.Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
    (hit : wallet d=some (u,x)) (le : u.1≤y.1) :
    150*j+320*skipped.length+470*(FreshZone target_ d y).card+150*pos wallet I d u ≤
      470*(FreshZone I d u).card+150*pos new_ I d y+470 := by
  obtain ⟨_,v,link⟩ := found path ready old valid legal away dis cut h
  have paid := (path.resume ready old valid legal away dis cut h hit le).2
  have before : rank (revive f wallet d) u (I.side (!d))≤(I.side (!d)).length := rank_le
  have after : rank (revive F new_ d) y (I.side (!d))≤(I.side (!d)).length := rank_le
  simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,Swing.Both.potential,Glide.credit,
    Solo.other_after] at paid
  rw [rank_at hit] at before paid
  rw [rank_at link] at after paid
  omega

def Permitted (I : Inputs) (d : Bool) (u y : Point) (down : Bool) :=
  (if down then y.1≤u.1 ∧ Band I d u y else u.1≤y.1) ∨ Common I d u y

theorem zone_same (h : Band I d u y) : FreshZone I d u=FreshZone I d y := by
  ext z
  simp only [FreshZone,Finset.mem_filter]
  exact and_congr_right (fun _ => not_congr (exists_congr fun a => and_congr_right fun own =>
    and_congr_right fun vis => and_congr_right fun _ => h _ ⟨own,vis⟩))

theorem forward_cost (path : Stride.Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (h : Swing.Eligible I d p L y)
    (hit : wallet d=some (u,x)) (le : u.1≤y.1)
    (allowed : Permitted I d u y g) :
    150*j+320*skipped.length+reserveAt target_ new_ d y g≤reserveAt I wallet d u g+1130 := by
  obtain ⟨next,v,link⟩ := found path ready old valid legal away dis cut h
  have fee := charge path ready old valid legal away dis cut h hit le
  have lo := pos_le (wallet:=wallet) (I:=I) (d:=d) (u:=u)
  have hi := pos_le (wallet:=new_) (I:=I) (d:=d) (u:=y)
  have age : pos new_ target_ d y=pos new_ I d y := by simp [pos,Solo.other_after]
  unfold reserveAt
  rw [age,Solo.other_after]
  cases g with
  | false => simp only [Bool.false_eq_true,↓reduceIte];omega
  | true =>
    have off := was_exclusive away dis
    have upper : pos new_ I d y≤pos wallet I d u+2 := by
      rcases allowed with decl|c
      · have eq := (valid _ _ _ hit).1.same (next _ _ _ link).1
          (le.antisymm (show y.1≤u.1 ∧ Band I d u y from decl).1)
        subst u
        have id := steady path ready.legal old valid off legal.present cut h.1 hit
        simp [pos,revive,id]
      · exact (c.cost ready.legal off valid hit next link).2
    simp only [↓reduceIte]
    omega

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
