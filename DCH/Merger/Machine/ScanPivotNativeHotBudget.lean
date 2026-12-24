module

public import DCH.Merger.Machine.ScanPivotNativeHotHand
import Mathlib.Tactic

/-! Move both stages of the credit on a deletion within an existing run. The rank at the right contact is high enough for every transferred mark. -/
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

namespace Zig.Hot
open March Memo Trim Region Glide Turn Phase Bypass Fence
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

namespace Site

variable (e : Site I d p L left right y f)
include e

theorem first (h : First I d z p) (now : Hidden target_ d z) (inside : Inside I d z) :
    First target_ d z y := by
  refine ⟨e.public_ e.before e.stay,h.2.1.trans e.next.2.2.1,?_⟩
  intro v own lt
  obtain ⟨q,before,ne_,lo,le⟩ := predecessor e.ok e.legal e.safe now inside own lt
  have prior := h.2.2 _ before lo
  have strict := prior.lt_of_ne (fun eq => ne_
    (upperVertex_x_injective (member e.ok before) (member e.ok e.legal.present) eq.symm))
  exact (le_of_not_gt (Region.no_gap e.ok e.next e.legal.present e.high before strict)).trans le

theorem rank_after (old : Law I f) (m : Hidden target_ d z)
    (vis : Public I d u) (ne : u≠p) (hit : x∈prior f u) (lt : z.1<x.1) :
    prefixLen ((target_).side (!d)) z<rank (spliced f p L) u ((target_).side (!d)) := by
  have link : f u=some x := (asc hit).1
  have own := (held e.off old vis.1 hit).1
  have stay := detach_keeps old (upperVertices_subset _ (mem_upperChain.mp e.legal.exposed)) link
    ne (fun id => e.away (id ▸ own))
  have off := fresh e.ok e.legal e.gone e.dis (upperVertices_subset _ (mem_upperChain.mp vis.2))
  have same : spliced f p L u=f u := by simp [spliced,off,stay,link]
  have found : prior (spliced f p L) u=some x := by
    have pos : prior f u=some x := hit
    simpa only [prior,same] using pos
  simpa [rank,found] using rank_lt m.1 lt

theorem project (old : Law I f) (vis : Public I d u) (near : Band I d u z)
    (lt : prefixLen (I.side (!d)) z<rank f u (I.side (!d))) (m : Hidden target_ d z) :
    ∃v, ((u=p ∧ v=y) ∨ (u≠p ∧ v=u)) ∧ Band target_ d v z ∧
      prefixLen ((target_).side (!d)) z<rank (spliced f p L) v ((target_).side (!d)) := by
  obtain ⟨x,hit,low⟩ := target_prior lt
  by_cases eq : u=p
  · subst u
    obtain ⟨own,cap⟩ := held e.off old vis.1 hit
    obtain ⟨q,found,le⟩ := e.later old own cap
    exact ⟨y,.inl ⟨rfl,rfl⟩,e.band (e.pair.symm.trans near),
      e.rank_after old m e.before e.stay found (low.trans_le le)⟩
  · exact ⟨u,.inr ⟨eq,rfl⟩,e.band near,e.rank_after old m vis eq hit low⟩

theorem active_cost (old : Law I f) :
    Fence.potential target_ d (spliced f p L)≤Fence.potential I d f := by
  have outer_ : Phase.outer target_ d⊆Phase.outer I d := by
    intro z hz
    obtain ⟨m,n⟩ := mem_released.mp hz
    exact mem_released.mpr ⟨m.before e.legal e.away,fun h => n (e.persistent old h)⟩
  have inner_ : Phase.inner target_ d (spliced f p L)⊆Phase.inner I d f := by
    intro z hz
    obtain ⟨m,n⟩ := mem_released.mp hz
    refine mem_released.mpr ⟨m.before e.legal e.away,?_⟩
    rintro ⟨u,h,near,lt⟩
    obtain ⟨v,cond,next,high⟩ := e.project old h.1 near lt m
    apply n
    refine ⟨v,?_,next,high⟩
    rcases cond with ⟨eq,rfl⟩|⟨ne,rfl⟩
    · exact e.transfer (eq ▸ h)
    · exact e.guard h ne
  have m := Finset.card_le_card (middle_sub e.ok e.legal e.away e.safe outer_ inner_
    (fun _ now h inside => ⟨y,e.first h now inside⟩))
  have late_ : late target_ d (spliced f p L)⊆late I d f := by
    intro z hz
    obtain ⟨m,n⟩ := mem_released.mp hz
    refine mem_released.mpr ⟨m.before e.legal e.away,?_⟩
    intro mark
    have inside := (mark.known old e.off).1
    obtain ⟨u,h,near,lt⟩ := mark
    obtain ⟨v,cond,next,high⟩ := e.project old h.1 near lt m
    apply n
    refine ⟨v,?_,next,high⟩
    rcases cond with ⟨eq,rfl⟩|⟨ne,rfl⟩
    · exact e.first (eq ▸ h) m inside
    · exact h.after e.ok e.legal e.safe m inside ne
  have l := Finset.card_le_card late_
  have a := Finset.card_le_card outer_
  unfold Fence.potential
  omega

end Site

end Zig.Hot

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
