module

public import DCH.Merger.Machine.ScanPivotNativeAnchorReserve
import Mathlib.Tactic

/-! Pay for leaving an edited run from the disjoint interval between the public guards. Keep one final reserve for an arbitrary last call. -/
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

namespace Zig.Anchor
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b : Point} {o : Spot}

def From (I : Inputs) (d : Bool) (p : Point) (left : List Point) : Spot → Prop
  | .start => True
  | .vertex x => x=p
  | .across b => ∃q∈left.getLast?,q∈I.side (!d) ∧ b.1≤q.1
  | .done => False

theorem From.open_ (h : From I d p left o) : o≠.done := by rintro rfl;exact h

theorem From.cost (src : From I d p left o) (ok : I.Legal) (law : Law I f)
    (hp : p∈I.side d) (dis : exclusive I) (cut : I.visible=left++p::right) :
    Swing.Both.potential I (seeded I f left p) d p≤saved I f d o := by
  cases o with
  | start => exact Swing.Both.potential_cap
  | done => exact False.elim src
  | vertex x =>
    obtain rfl : x=p := src
    have h := seeded_monotone (f:=f) (P:=I.side (!d)) cut
    rw [saved];unfold Swing.Both.potential Glide.credit
    omega
  | across b =>
    obtain ⟨q,low,own,le⟩ := src
    have floor := (prefix_mono le).trans (seeded_floor dis law hp cut low own)
    have len := remaining_size (x:=b) (d:=d) ok
    have zone := Finset.card_le_card (restrict_old cut own low le)
    rw [saved];unfold Swing.Both.potential Glide.credit
    omega

theorem Receipt.last (path : Receipt I d p L f F j skipped) (ok : I.Legal)
    (law : Law I f) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_) (active : o≠.done) :
    150*j+320*skipped.length+potential target_ F d .done≤potential I f d o := by
  have ⟨upper,nd,part,_⟩ := path.bound ok law legal away dis
  have lower := List.Nodup.length_le_of_subset nd part
  unfold potential
  rw [ite_eq_left rfl,ite_eq_right active]
  omega

theorem Receipt.leave (path : Receipt I d p L f F j skipped) (ok : I.Legal)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (cut : I.visible=left++p::y::right) (own : y∈I.side (!d)) (src : From I d p left o) :
    150*j+320*skipped.length+potential target_ F d (.across y)≤potential I f d o := by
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
  have limit := Finset.card_le_card (Finset.union_subset sub (keep_tail (L:=L) cut away))
  rw [Finset.card_union_of_disjoint off,List.toFinset_card_of_nodup nd,eq] at limit
  have high : (FreshZone I d p).card≤(I.side (!d)).length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
  have tail_ := rank_tail (d:=d) (f:=f) ok
    (advance_guard cut (show y∈(y::right).head? from rfl)).2.le
  unfold potential
  rw [ite_eq_right (by intro h;cases h),ite_eq_right src.open_,Solo.other_after,saved,eq]
  cases o with
  | start => rw [saved];omega
  | done => exact False.elim src
  | vertex x =>
    obtain rfl : x=p := src
    rw [saved];unfold Swing.Both.potential Glide.credit
    omega
  | across b =>
    obtain ⟨q,low,anchor,le⟩ := src
    have zone := Finset.card_le_card (restrict_old cut anchor low le)
    rw [saved]
    omega

end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
