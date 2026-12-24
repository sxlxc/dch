module

public import DCH.Merger.Machine.ScanPivotNativeRegionSwitchAccounting
import Mathlib.Tactic

/-! Rebase the opposing finger at the first change of source, using the left exposed endpoint as a lower bound. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

theorem lower (site : Slice J left arc right g P Q q)
    (owned : b∈J.side g) (low : left.getLast?=some b) :
    Glide.Lower (J.side g) q b := by
  have vis := site.bound low
  have lt : b.1<q.1 := by
    have ord := upperChain_increasing J.points
    change List.Pairwise _ J.visible at ord
    rw [site.cut] at ord
    exact (List.pairwise_append.mp ord).2.2 _
      (List.mem_append_left _ (List.mem_of_getLast? low)) _ List.mem_cons_self
  refine ⟨owned,lt,?_⟩
  intro z hz zb
  have slope := upperVertex_slopes (mem_upperChain.mp vis)
    (Tangent.side_subset _ _ (List.mem_toFinset.mpr hz))
    (upperVertices_subset _ (mem_upperChain.mp site.visible)) zb lt
  rw [←dual_le_left (zb.trans lt),←dual_eq_slope lt,dual_le_left zb]
  exact slope.le

theorem climbed (site : Slice J left arc right g P Q q)
    (owned : b∈J.side g) (low : left.getLast?=some b)
    (path : Glide.Climb J g q b R j) :
    Head J g q R ∧ ∃W,Swing.Visits left R W ∧ j=W.length := by
  have vis := site.visible
  have ⟨head_,cost⟩ := path.support vis site.ok (lower site owned low)
  refine ⟨head_,?_⟩
  obtain ⟨tail,eq⟩ := head_.part
  have order := (BaseChain.of_canonical (site.ok.side_canonical g)).increasing
  have inc := order
  have mem := owned
  rw [eq] at inc mem
  obtain ⟨ord,_,sep⟩ := List.pairwise_append.mp inc
  have inR : b∈R := by
    rcases List.mem_append.mp mem with yes|no
    · exact yes
    · have full : R.filter (fun z => decide (z.1<b.1))=R :=
        List.filter_eq_self.mpr (fun _ h => decide_eq_true (sep _ h _ no))
      have le : R.length≤Glide.prefixLen (J.side g) b := by
        unfold Glide.prefixLen
        rw [eq,List.filter_append,full,List.length_append]
        exact Nat.le_add_right _ _
      have ne : R≠[] := by
        intro empty
        have cap := head_.cap
        rw [empty,List.getLast?_nil] at cap
        exact (lower site owned low).below.not_ge (cap _ (subset_upperClosure _ (List.mem_toFinset.mpr owned)))
      have pos := List.length_pos_of_ne_nil ne
      omega
  obtain ⟨U,W,cut⟩ := List.append_of_mem inR
  have start_ : J.side g=U++b::(W++tail) := by simp [eq,cut]
  rw [Glide.before_eq start_ order,cut,List.length_append,List.length_cons] at cost
  rw [cut] at ord
  obtain ⟨step,sorted⟩ := List.pairwise_cons.mp (List.pairwise_append.mp ord).2.1
  refine ⟨W,⟨sorted.imp (fun h e => h.ne (congrArg Prod.fst e)),?_,?_⟩,by omega⟩
  · exact fun _ h => cut ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h)
  · intro z hz a ha
    exact Option.some.inj (low.symm.trans ha) ▸ step _ hz


theorem short (site : Slice J left (arc++[x]) right d (P++[x]) Q y)
    (cap : Head J (!d) x R) : R⊆Q := by
  intro z hz
  have m := cap.members hz
  obtain ⟨_,cut⟩ := site.own
  have inc := (BaseChain.of_canonical (site.ok.side_canonical (!d))).increasing
  obtain ⟨_,eq⟩ := cap.part
  have lt : z.1<x.1 := by
    have ord := inc
    rw [eq] at ord
    obtain ⟨a,at_,le⟩ := Trim.last_ge hz (List.pairwise_append.mp ord).1
    have h := cap.cap
    rw [at_] at h
    exact le.trans_lt h.1
  have high := lt.trans (below site.cut (show x∈arc++[x] by simp))
  rw [cut] at inc m
  refine (List.mem_append.mp m).resolve_right ?_
  intro h
  rcases List.mem_cons.mp h with rfl|after
  · exact high.false
  · exact high.asymm ((List.pairwise_cons.mp (List.pairwise_append.mp inc).2.1).1 _ after)

theorem rebase (site : Slice J left arc right g P Q y)
    (head_ : Head J g y R) : Slice J left arc right g R Q y :=
  ⟨site.ok,site.dis,site.cut,site.own,head_.part,fun _ m h => head_.covers site m h⟩

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
