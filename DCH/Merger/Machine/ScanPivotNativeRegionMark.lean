module

public import DCH.Merger.Machine.ScanPivotNativeRegionChange
import Mathlib.Tactic

/-! Mark a hidden sibling through a retained guard of its own run. Marks survive arbitrary edits in other runs and transfer past disappearing guards. -/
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

namespace Zig.Region
open March Memo Glide
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b u v : Point}

def Marked (I : Inputs) (d : Bool) (f : Mate) (z : Point) :=
  ∃u,Guard I d u ∧ Band I d u z ∧ prefixLen (I.side (!d)) z < rank f u (I.side (!d))

def unused (I : Inputs) (d : Bool) (f : Mate) :=
  (exposed I d).filter (fun z => ¬Marked I d f z)

namespace Edit

variable (e : Edit I d p L left right y)
include e

theorem prior_bound {f : Mate} (same : Band I d p z) (h : Marked I d f z) :
    prefixLen (I.side (!d)) z<floorRank I d left p y f := by
  obtain ⟨u,guard,near,lt⟩ := h
  rcases e.guard_cases guard (same.trans near.symm) with rfl|rfl
  · exact lt.trans_le ((Anchor.seeded_monotone e.cut).trans (le_max_left _ _))
  · exact lt.trans_le (le_max_right _ _)

theorem carried (change : Shift I d p L left y f F j) (need : Needed target_ d z)
    (h : Marked I d f z) : Marked target_ d F z := by
  by_cases same : Band I d p z
  · have le := (e.prior_bound same h).trans_le ((Nat.le_add_left _ _).trans change.up)
    exact ⟨y,e.guard_y,e.future need same,by rw [Solo.other_after];exact le⟩
  obtain ⟨u,guard,near,lt⟩ := h
  have elsewhere : ¬Band I d p u := fun here => same (here.trans near)
  have ne : u≠p := fun eq => elsewhere (eq ▸ Band.refl _)
  have pos : prior f u≠none := by
    intro none_
    simp [rank,none_] at lt
  obtain ⟨x,hit⟩ := Option.ne_none_iff_exists'.mp pos
  have kept := change.stable u guard.1 elsewhere _ hit
  exact ⟨u,e.guard_stays guard ne,e.unchanged_band near same,by
    rw [Solo.other_after];simpa only [rank,prior,kept] using lt⟩

theorem not_reset (change : Shift I d p L left y f F j) :
    unused target_ d F⊆unused I d f := by
  intro z hz
  obtain ⟨m,n⟩ := Finset.mem_filter.mp hz
  exact Finset.mem_filter.mpr ⟨e.nested m,fun h => n (e.carried change (is_needed m) h)⟩

theorem entry (law : Law I f) (side : z∈I.side (!d))
    (low : floorRank I d left p y f<prefixLen (I.side (!d)) z)
    (high : z.1<y.1) : Needed I d z ∧ Band I d p z := by
  apply e.open_member _ high
  apply old_contains e.cut (Or.inl rfl) e.away side
  intro a ha
  by_contra! before
  have bound := (prefix_mono before).trans (Anchor.seeded_floor e.prev_dis law e.legal.present e.cut ha
    (e.initial _ ha))
  exact low.not_ge (bound.trans (le_max_left _ _))

theorem pays (change : Shift I d p L left y f F j) (side : z∈I.side (!d))
    (lo : floorRank I d left p y f<prefixLen (I.side (!d)) z)
    (hi : prefixLen (I.side (!d)) z<rank F y (I.side (!d))) :
    z∈unused I d f \ unused target_ d F := by
  have lt : z.1<y.1 := by
    unfold rank at hi
    cases eq : prior F y with
    | none => simp [eq] at hi
    | some q =>
      have less : prefixLen (I.side (!d)) z<prefixLen (I.side (!d)) q := by simpa [eq] using hi
      exact (lt_of_not_ge (fun ge => less.not_ge (prefix_mono ge))).trans
        (asc (show q∈prior F y from eq)).2
  obtain ⟨need,same⟩ := e.entry change.before side lo lt
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨need.mem,?_⟩,?_⟩
  · exact fun h => lo.not_gt (e.prior_bound same h)
  intro m
  obtain ⟨still,no⟩ := Finset.mem_filter.mp m
  exact no ⟨y,e.guard_y,e.future (is_needed still) same,by rw [Solo.other_after];exact hi⟩

end Edit

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
