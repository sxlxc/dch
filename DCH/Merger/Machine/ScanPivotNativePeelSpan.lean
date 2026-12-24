module

public import DCH.Merger.Machine.ScanPivotNativeRenewTotal
import Mathlib.Tactic

/-! A protected interval may lose its upper endpoint. The replacement packet may have arbitrary length in the interior, and deleting the tracked maximum renews the right endpoint at its immediate predecessor. -/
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

namespace Zig.Peel
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

structure Span (I : Inputs) (d : Bool) (b u : Point) : Prop where
  low : Public I d b
  high : Public I d u
  last : (I.side d).getLast?=some u
  below : ∀x∈I.side (!d),x.1<u.1 → ¬Scan.strictTurn b x u

structure Tracked (I : Inputs) (d : Bool) (b u : Point) (wallet : Wallet)  : Prop extends Span I d b u where
  valid : Relay.Valid I wallet
  hit : ∃x,wallet d=some (u,x)

def Allowed (I : Inputs) (d : Bool) (b p : Point) (L : List Point) :=
  b.1<p.1 ∧ ((I.side d).getLast?=some p → L=[])

theorem Span.maximal (h : Span I d b u) (ok : I.Legal) (present : p∈I.side d) : p.1≤u.1 := by
  obtain ⟨v,last,le⟩ := last_ge present (BaseChain.of_canonical (ok.side_canonical d)).increasing
  exact Option.some.inj (last.symm.trans h.last) ▸ le

theorem Span.public_last (h : Span I d b u) (ok : I.Legal) : Shield.Last I d=some u := by
  let P := I.visible.filter fun q => decide (q∈I.side d)
  have member : u∈P := List.mem_filter.mpr ⟨h.high.2,decide_eq_true h.high.1⟩
  have inc : P.Pairwise fun x y => x.1<y.1 := (upperChain_increasing I.points).filter _
  obtain ⟨x,last,le⟩ := last_ge member inc
  obtain ⟨vis,own⟩ := List.mem_filter.mp (List.mem_of_getLast? last)
  have eq := upperVertex_x_injective (mem_upperChain.mp h.high.2) (mem_upperChain.mp vis)
    (le.antisymm (h.maximal ok (of_decide_eq_true own)))
  exact eq ▸ last

theorem Tracked.shelter (h : Tracked I d b u wallet) (off : exclusive I) (lt : b.1<u.1) :
    ∃x,Shelter I d b u x wallet := by
  obtain ⟨x,hit⟩ := h.hit
  have hv := h.valid _ _ _ hit
  refine ⟨_,h.low.2,h.high,lt,hit,?_⟩
  exact (Relay.Directed.vertices off hv.2.1 h.high.1).imp_right (fun c => h.below _ c.1 c.2.1)

theorem Span.inner (h : Span I d b u) (ok : I.Legal) (legal : LegalReplace I d p L)
    (perm : Allowed I d b p L) (ne : p≠u) : Span target_ d b u := by
  have lb : b≠p := fun e => perm.1.ne (congrArg Prod.fst e)
  refine ⟨⟨keep_side h.low.1 lb,legal.survivors h.low.2 lb⟩,
    ⟨keep_side h.high.1 ne.symm,legal.survivors h.high.2 ne.symm⟩,?_,?_⟩
  · obtain ⟨P,Q,cut⟩ := List.append_of_mem legal.present
    have inc := (BaseChain.of_canonical (ok.side_canonical d)).increasing
    rw [cut] at inc
    have miss : p∉P := fun hit =>
      lt_irrefl _ ((List.pairwise_append.mp inc).2.2 _ hit _ List.mem_cons_self)
    have last := h.last
    rw [cut] at last
    rw [Solo.side_after,cut,splice_at _ _ _ _ miss]
    cases Q with
    | nil => exact (ne (by simpa using last)).elim
    | cons q qs => simpa using last
  · rw [Solo.other_after];exact h.below

end Zig.Peel

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
