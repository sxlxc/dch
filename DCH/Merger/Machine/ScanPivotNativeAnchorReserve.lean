module

public import DCH.Merger.Machine.ScanPivotNativeAnchorBoundary
import Mathlib.Tactic

/-! The boundary reserve covers the untouched suffix. The active reserve separates tangent progress from exposed-prefix progress. -/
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

variable {b : Point}

def remaining (I : Inputs) (d : Bool) (x : Point) :=
  (I.side (!d)).toFinset.filter (fun z => x.1≤z.1)

theorem remaining_size (ok : I.Legal) : (remaining I d x).card + prefixLen (I.side (!d)) x =
    (I.side (!d)).length := by
  have sorted := (BaseChain.of_canonical (ok.side_canonical (!d))).increasing
  have nd : (I.side (!d)).Nodup := sorted.imp (fun h e => h.ne (congrArg Prod.fst e))
  have eq : ((I.side (!d)).filter (fun z => decide (z.1<x.1))).toFinset=
      (I.side (!d)).toFinset.filter (fun z => ¬x.1≤z.1) := by ext;simp [and_comm]
  unfold prefixLen remaining
  rw [←List.toFinset_card_of_nodup (nd.filter _),eq,Finset.card_filter_add_card_filter_not,
    List.toFinset_card_of_nodup nd]

theorem restrict_old (cut : I.visible=left++p::right) (own : b∈I.side (!d))
    (low : left.getLast?=some b) (le : x.1≤b.1) :
    FreshZone I d p⊆remaining I d x := by
  have edge := (prev_iff cut).mp low
  intro z hz
  obtain ⟨m,live⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨m,le.trans (le_of_not_gt (fun lt =>
    live ⟨_,own,mem_upperChain.mpr edge.1,lt.le,edge.2.2.1⟩))⟩

theorem keep_tail (cut : I.visible=left++p::y::right) (away : p∉I.side (!d)) :
    remaining target_ d y⊆FreshZone I d p := by
  have edge := (prev_iff (show I.visible=(left++[p])++y::right by simpa using cut)).mp
    (show (left++[p]).getLast?=some p by simp)
  intro z hz
  obtain ⟨m,le⟩ := Finset.mem_filter.mp hz
  rw [Solo.other_after] at m
  refine old_contains cut (.inl rfl) away (List.mem_toFinset.mp m) ?_
  intro a ha
  exact ((prev_iff cut).mp ha).2.2.1.trans_le (edge.2.2.1.le.trans le)

theorem rank_tail (ok : I.Legal) (le : p.1≤y.1) :
    (remaining I d y).card+rank f p (I.side (!d))≤(I.side (!d)).length := by
  have size := remaining_size (d:=d) (x:=y) ok
  unfold rank
  cases eq : prior f p with
  | none => simp;omega
  | some x =>
    have lt := (asc (show x∈prior f p from eq)).2
    have bound := prefix_mono (P:=I.side (!d)) (lt.le.trans le)
    simpa only [Option.map_some,Option.getD_some] using
      (Nat.add_le_add_left bound (remaining I d y).card).trans size.le

inductive Spot
  | start
  | vertex (p : Point)
  | across (b : Point)
  | done

def saved (I : Inputs) (f : Mate) (d : Bool) : Spot → ℕ
  | .start => 620*(I.side (!d)).length
  | .vertex x => Swing.Both.potential I f d x
  | .across b => 620*(remaining I d b).card
  | .done => 0

def potential (I : Inputs) (f : Mate) (d : Bool) (o : Spot) :=
  if o=.done then 0 else 620*(I.side (!d)).length + saved I f d o

theorem saved_cap {o : Spot} : saved I f d o≤620*(I.side (!d)).length := by
  cases o with
  | start => exact le_rfl
  | vertex => exact Swing.Both.potential_cap
  | done => exact Nat.zero_le _
  | across b =>
    exact Nat.mul_le_mul_left 620 ((Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _))

theorem cap {o : Spot} : potential I f d o≤1240*(I.side (!d)).length := by
  have upper := saved_cap (I:=I) (d:=d) (f:=f) (o:=o)
  unfold potential
  split <;> omega

end Zig.Anchor

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
