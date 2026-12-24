module

public import DCH.Merger.Machine.ScanPivotNativeHandoffIdle
import Mathlib.Tactic

/-! Transfer the idle-side potential to its new guard, allowing the previous guard itself to have just lost its contact. -/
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

namespace Zig.Handoff
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

variable {o : Spot}

def Returning (p y : Point) : Spot → Prop
  | .start => True
  | .vertex b => b.1≤y.1
  | .across b => b.1≤p.1
  | .done => False

theorem Exit.idle (h : Exit I d p u y) (ok : I.Legal) (off : exclusive I)
    (legal : LegalReplace I d p L) (path : Climb target_ d y u R j)
    (valid : Relay.Valid I wallet) (held : Tracked wallet (!d) o) (pass : Returning p y o) :
    Anchor.potential target_ (revive F (renew empty (!d) y (target R y)) (!d)) (!d) (.vertex y)≤
      Anchor.potential I (revive f wallet (!d)) (!d) o+450+1240*L.length := by
  have zone := h.available ok legal
  have len := (Anchor.other_cost (I:=I) (d:=d) (p:=p) (L:=L) (b:=u)).1
  have step := h.lower_rank ok legal path
  have cap := (h.climb_bound legal ok path).2.1.cap
  obtain ⟨x,last⟩ := endpoint path
  rw [last] at cap
  have low : (target R y).1<y.1 := by simpa [target,last] using cap.1
  have hit : renew empty (!d) y (target R y) (!d)=some (y,target R y) := by simp [renew]
  have fee := (Back.rank_at (f:=F) (I:=target_) hit).trans (Back.pos_of hit low)
  simp only [Bool.not_not] at fee len
  cases o with
  | done => exact False.elim pass
  | start =>
    refine Anchor.cap.trans ?_
    simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,Bool.not_not]
    omega
  | vertex b =>
    obtain ⟨_,at_⟩ := held b rfl
    have old := h.previous (f:=f) ok off legal.present valid at_ pass
    have earlier := Finset.card_le_card (Stride.subset (I:=I) (d:=!d) (u:=b) (y:=y) pass)
    simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,Swing.Both.potential,Glide.credit,
      Bool.not_not]
    omega
  | across b =>
    obtain ⟨_,_,P,Q,cut⟩ := h
    have before := Finset.card_le_card (restrict_old (d:=!d) (x:=b) (b:=p)
      (show I.visible=(P++[u,p])++y::Q by simpa using cut)
      (by simpa using legal.present) (by simp) pass)
    have size := remaining_size (d:=!d) (x:=b) ok
    have prior := Glide.prefix_mono (P:=I.side d) (x:=b) (y:=p) pass
    simp only [Bool.not_not] at size
    simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,Swing.Both.potential,Glide.credit,
      Bool.not_not]
    omega

end Zig.Handoff

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
