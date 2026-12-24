module

public import DCH.Merger.Machine.ScanPivotNativeStrideDeparture
import Mathlib.Tactic

/-! On the idle side, the saved contact persists exactly as for the adjacent-guard program. The barrier estimate depends only on the successor's side. -/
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

namespace Zig.Stride
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}
variable {o : Spot}

theorem Receipt.other (path : Receipt I d p L f wallet F new_ j skipped) (next : Next I d p y) :
    new_ (!d)=wallet (!d) := by
  obtain ⟨high,left,right,cut⟩ := next
  obtain ⟨_,_,_,_,_,pos,_,saved,_⟩ := path
  obtain ⟨rfl,rfl⟩ := same_position cut pos
  cases saved with
  | end_ wrong => exact False.elim (wrong ⟨_,rfl,high⟩)
  | next => cases d <;> simp [renew]

theorem Receipt.idle (path : Receipt I d p L f wallet F new_ j skipped)
    (ok : I.Legal) (valid : Relay.Valid I wallet) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (old : Tracked wallet (!d) o)
    (standing : Standing I d p o) :
    Tracked new_ (!d) o ∧
      Anchor.potential target_ (revive F new_ (!d)) (!d) o≤
        Anchor.potential I (revive f wallet (!d)) (!d) o+150+1240*L.length := by
  rcases standing with parked|⟨y,next⟩
  · have cost := Anchor.idle (p:=p) (L:=L) (I:=I) (d:=d) (f:=revive f wallet (!d))
      (F:=revive F new_ (!d)) parked
    exact ⟨fun u eq => False.elim (parked u eq),by omega⟩
  have kept := path.other next
  refine ⟨fun u eq => by rw [kept]; exact old u eq,?_⟩
  by_cases parked : Parked o
  · have cost := Anchor.idle (p:=p) (L:=L) (I:=I) (d:=d) (f:=revive f wallet (!d))
      (F:=revive F new_ (!d)) parked
    omega
  unfold Parked at parked
  push Not at parked
  obtain ⟨u,rfl⟩ := parked
  obtain ⟨x,link⟩ := old u rfl
  have eq := (revive_at (f:=F) (kept.trans link)).trans (revive_at (f:=f) link).symm
  have rank_ := Dual.marked ok legal (fun _ _ => eq)
  have zone := Relay.available legal away dis (valid _ _ _ link).1 next
  have length_ := (other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=u)).1
  simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,Swing.Both.potential,Glide.credit,
    Bool.not_not] at length_ ⊢
  omega

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
