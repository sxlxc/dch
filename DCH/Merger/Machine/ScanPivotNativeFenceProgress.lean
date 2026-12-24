module

public import DCH.Merger.Machine.ScanPivotNativeFenceRetain
import Mathlib.Tactic

/-! Each forward step crossing a hidden sibling retires either its first scan or its scan after a neighbor disappears. -/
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

namespace Sliding

variable (e : Region.Edit I d p L left right y) (front : Initial (I.replace d p L) d (I.report (I.replace d p L)))
  (safe : Safe I d p L)
include e

theorem prior_bound (m : Hidden I d z) (old : Law I f) (near : Band I d p z)
    (lt : z.1<y.1) (mark : Late I d f z) :
    prefixLen (I.side (!d)) z<rank f y (I.side (!d)) := by
  obtain ⟨u,h,same,lt'⟩ := mark
  have ne := follows e.ok old e.prev_dis e.cut e.initial m h.1 same lt'
  have low := e.minimum h.1 (near.trans same.symm)
  have strict := low.lt_of_ne (fun eq => ne (h.1.same e.before_p eq.symm))
  have hi := e.prev.2.2.2 _ (mem_upperChain.mp h.1.2) strict
  have eq := h.1.same e.before_y ((h.2.2 _ e.high lt).antisymm hi)
  exact eq ▸ lt'

include front safe

theorem balances {k : ℕ} (move : Shift I d p L left y f F j)
    (path : Full.Receipt I d p L f F k skipped) :
    middle target_ d F⊆middle I d f ∧ late target_ d F⊆late I d f := by
  refine ⟨middle_sub e.ok e.legal e.away safe (Slide.outer_sub e front) (Slide.inner_sub e front move)
    (fun _ => next e.ok e.legal e.away safe e.toWindow),?_⟩
  intro z hz
  obtain ⟨m,n⟩ := mem_released.mp hz
  have prev := m.before e.legal e.away
  refine mem_released.mpr ⟨prev,?_⟩
  rintro ⟨u,h,near,lt⟩
  obtain ⟨x,hit,less⟩ := target_prior lt
  have ne := follows e.ok move.before e.prev_dis e.cut e.initial prev h.1 near lt
  apply n
  refine ⟨u,h.after e.ok e.legal safe m
    ⟨u,x,h.1,near,(held e.prev_dis move.before h.1.1 hit).1,(held e.prev_dis move.before h.1.1 hit).2,less⟩ ne,Slide.steady e front m h.1 near ne,?_⟩
  rw [Solo.other_after]
  by_cases same : Band I d p u
  · by_cases here : u=y
    · subst u
      exact lt.trans_le ((le_max_right _ _).trans ((Nat.le_add_left _ _).trans move.up))
    have low := e.minimum h.1 same
    have strict := low.lt_of_ne (fun eq => ne (h.1.same e.before_p eq.symm))
    have hi := e.prev.2.2.2 _ (mem_upperChain.mp h.1.2) strict
    have le : y.1≤z.1 := le_of_not_gt (fun above =>
      here (h.1.same e.before_y ((h.2.2 _ e.high above).antisymm hi)))
    have stable := stays e move.before path h.1 hit (le.trans_lt less)
    simpa only [rank,prior,stable] using lt
  · have keep := move.stable u h.1 same _ hit
    simpa only [rank,prior,keep] using lt

theorem pays (move : Shift I d p L left y f F j) (side : z∈I.side (!d))
    (lo : floorRank I d left p y f<prefixLen (I.side (!d)) z)
    (hi : prefixLen (I.side (!d)) z<rank F y (I.side (!d))) :
    z∈(middle I d f \ middle target_ d F) ∪ (late I d f \ late target_ d F) := by
  obtain ⟨old,paid⟩ := Finset.mem_sdiff.mp (Slide.pays e front move side lo hi)
  obtain ⟨m,no⟩ := mem_released.mp old
  obtain ⟨x,hx,less⟩ := target_prior hi
  have lt := less.trans (asc hx).2
  have near := (e.entry move.before side lo lt).2
  by_cases blocked : Middle I d f z
  · obtain ⟨inside,visible⟩ := blocked.resolve_left no
    refine Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨mem_released.mpr ⟨m,?_⟩,?_⟩)
    · intro mark
      exact lo.asymm ((prior_bound e m move.before near lt mark).trans_le (le_max_right _ _))
    · intro kept
      obtain ⟨now,off⟩ := mem_released.mp kept
      exact off ⟨y,visible.next e.ok e.legal safe now inside e.toWindow e.away near lt,Slide.free e front now near,
        by rw [Solo.other_after];exact hi⟩
  · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨mem_released.mpr ⟨m,blocked⟩,?_⟩)
    intro kept
    obtain ⟨now,off⟩ := mem_released.mp kept
    exact paid (mem_released.mpr ⟨now,fun mark => off (.inl mark)⟩)

end Sliding

end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
