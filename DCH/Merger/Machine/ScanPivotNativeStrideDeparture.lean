module

public import DCH.Merger.Machine.ScanPivotNativeStrideRoute
import Mathlib.Tactic

/-! When the next guard belongs to the opposite side, the physical scan charges its nonreporting visits and releases the saved finger. No directional change is counted for free. -/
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

variable {o o' : Spot}

theorem leave_vertex (path : Anchor.Receipt I d p L f F j skipped) (ok : I.Legal)
    (away : p∉I.side (!d)) (dis : exclusive target_) (cut : I.visible=left++p::y::right)
    (own : y∈I.side (!d)) (hu : Public I d u) (le : u.1≤y.1) :
    150*j+320*skipped.length+Anchor.potential target_ F d (.across y)≤
      Anchor.potential I f d (.vertex u) := by
  obtain ⟨rfl,nd,mem,range⟩ := path.boundary away dis cut own
  have eq : remaining target_ d y=remaining I d y := by unfold remaining;rw [Solo.other_after]
  have sub : skipped.toFinset⊆FreshZone I d p := by
    intro z hz
    have m := List.mem_toFinset.mp hz
    exact old_contains cut (.inl rfl) away (mem m) (range _ m).1
  have off : Disjoint skipped.toFinset (remaining target_ d y) := by
    apply Finset.disjoint_left.mpr
    intro z hz tail_
    exact (range _ (List.mem_toFinset.mp hz)).2.not_ge (Finset.mem_filter.mp tail_).2
  have vy := (advance_guard cut (show y∈(y::right).head? from rfl)).1
  have strict := le.lt_of_ne (fun e => distinct (was_exclusive away dis) hu.1 own
    (upperVertex_x_injective (mem_upperChain.mp hu.2) (mem_upperChain.mp vy) e))
  have low : u.1≤p.1 := lower_edge
    (show I.visible=(left++[p])++y::right by simpa using cut) hu.2 strict (by simp)
  have small := Finset.card_le_card (subset (I:=I) (d:=d) low)
  have limit := Finset.card_le_card (Finset.union_subset sub (keep_tail (L:=L) cut away))
  rw [Finset.card_union_of_disjoint off,List.toFinset_card_of_nodup nd,eq] at limit
  have tail_ := rank_tail (d:=d) (f:=f) ok le
  simp only [Anchor.potential,Anchor.saved,reduceCtorEq,↓reduceIte,Swing.Both.potential,Glide.credit]
  rw [eq,Solo.other_after]
  omega

theorem Receipt.leave (path : Receipt I d p L f wallet F new_ j skipped)
    (ready : Ready a I dir l r A B es) (old : Law I f) (valid : Relay.Valid I wallet)
    (legal : LegalReplace I d p L) (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (own : y∈I.side (!d))
    (held : Tracked wallet d o) (pass : Origin I d left y o) :
    Tracked new_ d (.across y) ∧
      150*j+320*skipped.length+Anchor.potential target_ (revive F new_ d) d (.across y)≤
        Anchor.potential I (revive f wallet d) d o+470 := by
  have plan := (path.branch cut).resolve_right (fun h => distinct (was_exclusive away dis) h.2 own rfl)
  cases o with
  | start => exact plan.direct ready old valid legal away dis (.leave cut own trivial)
  | done => exact False.elim pass
  | vertex u =>
    obtain ⟨_,hit⟩ := held u rfl
    have fee := leave_vertex plan.anchor ready.legal away dis cut own (valid _ _ _ hit).1 pass
    refine ⟨fun _ eq => (by cases eq),?_⟩
    have same : Anchor.potential target_ (revive F new_ d) d (.across y)=
        Anchor.potential target_ F d (.across y) := by simp [Anchor.potential,Anchor.saved]
    rw [same];omega
  | across b =>
    rcases pass with all_|at_
    · rw [all_ahead ready.legal all_]
      exact plan.direct ready old valid legal away dis (.leave cut own trivial)
    · exact plan.direct ready old valid legal away dis (.leave cut own at_)

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
