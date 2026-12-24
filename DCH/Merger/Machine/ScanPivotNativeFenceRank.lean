module

public import DCH.Merger.Machine.ScanPivotNativeBypassTotal
import Mathlib.Tactic

/-! A visible point at the first source position strictly right of a hidden point survives loss of an intervening barrier. Count the second pass separately. -/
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

namespace Zig.Fence
open March Memo Trim Region Glide Turn Phase Bypass
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def First (I : Inputs) (d : Bool) (z u : Point) :=
  Public I d u ∧ z.1<u.1 ∧ ∀v∈I.side d,z.1<v.1 → u.1≤v.1

def Visible (I : Inputs) (d : Bool) (z : Point) := ∃u,First I d z u

def Middle (I : Inputs) (d : Bool) (f : Mate) (z : Point) :=
  Marked I d f z ∨ (Inside I d z ∧ Visible I d z)

def Late (I : Inputs) (d : Bool) (f : Mate) (z : Point) :=
  ∃u,First I d z u ∧ Band I d u z ∧ prefixLen (I.side (!d)) z < rank f u (I.side (!d))

def middle (I : Inputs) (d : Bool) (f : Mate) := released I d (Middle I d f)
def late (I : Inputs) (d : Bool) (f : Mate) := released I d (Late I d f)
def potential (I : Inputs) (d : Bool) (f : Mate) :=
  500*(Phase.outer I d).card+150*((middle I d f).card+(late I d f).card)

theorem cap : potential I d f≤800*(I.side (!d)).length := by
  have a : (Phase.outer I d).card≤(I.side (!d)).length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
  have b : (middle I d f).card≤(I.side (!d)).length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
  have c : (late I d f).card≤(I.side (!d)).length :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans (List.toFinset_card_le _)
  unfold potential
  omega

theorem target_prior (lt : prefixLen P z<rank f u P) :
    ∃x∈prior f u,z.1<x.1 := by
  unfold rank at lt
  cases eq : prior f u with
  | none => simp [eq] at lt
  | some x =>
    have less : prefixLen P z<prefixLen P x := by simpa [eq] using lt
    exact ⟨_,rfl,lt_of_not_ge (fun ge => less.not_ge (prefix_mono ge))⟩

theorem Late.known (m : Late I d f z) (old : Law I f) (off : exclusive I) :
    Inside I d z ∧ Visible I d z := by
  obtain ⟨u,firstMark,same,lt⟩ := m
  obtain ⟨x,hit,low⟩ := target_prior lt
  obtain ⟨own,cap⟩ := held off old firstMark.1.1 hit
  exact ⟨⟨u,x,firstMark.1,same,own,cap,low⟩,_,firstMark⟩

/-- An inserted point cannot precede every surviving edited source strictly
    right of a sibling already in the second phase. Empty packets always qualify. -/
def Safe (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  p∉L ∧ ∀z,Hidden (I.replace d p L) d z → Inside I d z →
    ∀q∈L,z.1<q.1 → ∃v∈I.side d,v≠p ∧ z.1<v.1 ∧ v.1≤q.1

theorem deletion : Safe I d p [] := by simp [Safe]

theorem predecessor (ok : I.Legal) (legal : LegalReplace I d p L)
    (safe : Safe I d p L) (hidden : Hidden target_ d z) (active : Inside I d z)
    (side : v∈(target_).side d) (high : z.1<v.1) :
    ∃q∈I.side d,q≠p ∧ z.1<q.1 ∧ q.1≤v.1 := by
  have ne : v≠p := fun eq => Tie.erased ok legal safe.1 (eq ▸ side)
  rw [Solo.side_after] at side
  rcases List.mem_append.mp (Anchor.splice_bounds.2 side) with before|packet
  · exact ⟨v,before,ne,high,le_rfl⟩
  · exact safe.2 z hidden active v packet high

theorem First.after (m : First I d z u) (ok : I.Legal)
    (legal : LegalReplace I d p L) (safe : Safe I d p L) (hidden : Hidden target_ d z)
    (active : Inside I d z) (ne : u≠p) :
    First target_ d z u := by
  refine ⟨⟨keep_side m.1.1 ne,legal.survivors m.1.2 ne⟩,m.2.1,?_⟩
  intro v hv lt
  obtain ⟨q,hq,_,lo,hi⟩ := predecessor ok legal safe hidden active hv lt
  exact (m.2.2 _ hq lo).trans hi

theorem First.other (m : First I (!d) z u) (e : Change I d p L left right) :
    First target_ (!d) z u := by
  have ne := visible_away e.off e.legal.present m.1
  exact ⟨⟨keep_side m.1.1 ne,e.legal.survivors m.1.2 ne⟩,m.2.1,
    by rw [Solo.other_after];exact m.2.2⟩


theorem Visible.next (m : Visible I d z) (ok : I.Legal) (legal : LegalReplace I d p L)
    (safe : Safe I d p L) (hidden : Hidden target_ d z) (active : Inside I d z)
    (w : Region.Window I d left right p y) (away : p∉I.side (!d)) (near : Band I d p z)
    (lt : z.1<y.1) : First target_ d z y := by
  obtain ⟨u,head⟩ := m
  have uy := head.2.2 _ w.high lt
  have group : Band I d z y := near.symm.trans (w.pair away)
  have low := w.minimum head.1 (near.trans (group.middle head.2.1.le uy))
  rcases low.eq_or_lt with eq|gt
  · have same := head.1.same ⟨legal.present,legal.exposed⟩ eq.symm
    subst u
    have ne : y≠p := fun eq => w.prev.2.2.1.ne' (congrArg Prod.fst eq)
    refine ⟨⟨keep_side w.high ne,legal.survivors (mem_upperChain.mpr w.prev.2.1) ne⟩,lt,?_⟩
    intro v own hi
    obtain ⟨q,before,ne_,lo,le⟩ := predecessor ok legal safe hidden active own hi
    have prior := head.2.2 _ before lo
    have strict := prior.lt_of_ne (fun eq => ne_
      (upperVertex_x_injective (member ok before) (member ok legal.present) eq.symm))
    exact (le_of_not_gt (Region.no_gap ok w.prev legal.present w.high before strict)).trans le
  · obtain rfl := head.1.same ⟨w.high,mem_upperChain.mpr w.prev.2.1⟩
        (uy.antisymm (w.prev.2.2.2 _ (mem_upperChain.mp head.1.2) gt))
    exact head.after ok legal safe hidden active (fun eq => gt.ne' (congrArg Prod.fst eq))

end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
