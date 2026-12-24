module

public import DCH.Merger.Machine.ScanPivotNativeRegionNeeded
import Mathlib.Tactic

/-! A locally retired sibling prefix consumes distinct vertices that can no longer belong to a two-guard interval. This accounts for nonmonotone edits in disjoint runs. -/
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

namespace Edit

variable (e : Edit I d p L left right y)
include e

theorem open_member (m : z∈FreshZone I d p) (lt : z.1<y.1) :
    Needed I d z ∧ Band I d p z := by
  obtain ⟨own,no⟩ := Finset.mem_filter.mp m
  have side := List.mem_toFinset.mp own
  have pair := e.pair e.away
  have same : Band I d p z := by
    intro a wall
    refine ⟨fun lo => lt_of_not_ge (fun ge => no ⟨_,wall.1,wall.2,ge,lo⟩),?_⟩
    exact fun h => (pair _ wall).mpr (h.trans lt)
  have hidden : z∉I.visible := fun vis => lt_irrefl _ ((same _ ⟨side,vis⟩).mp
    ((pair _ ⟨side,vis⟩).mpr lt))
  exact ⟨⟨side,hidden,p,y,e.before_p,e.before_y,e.prev.2.2.1,same,pair.symm.trans same⟩,same⟩

theorem dropped (m : z∈FreshZone I d p) (n : z∉FreshZone target_ d y) :
    z∈exposed I d ∧ z∉exposed target_ d := by
  have w : ∃a,Barrier target_ d a ∧ z.1≤a.1 ∧ a.1<y.1 := by
    by_contra none_
    apply n
    apply Finset.mem_filter.mpr
    refine ⟨by rw [Solo.other_after];exact (Finset.mem_filter.mp m).1,?_⟩
    rintro ⟨a,own,vis,lo,hi⟩
    exact none_ ⟨_,⟨own,vis⟩,lo,hi⟩
  obtain ⟨a,wall,lo,hi⟩ := w
  obtain ⟨need,group⟩ := e.open_member m (lo.trans_lt hi)
  exact ⟨need.mem,fun hz => lo.not_gt ((e.future (is_needed hz) group _ wall).mp hi)⟩

theorem retired :
    (FreshZone I d p).card+(exposed target_ d).card≤
      (FreshZone target_ d y).card+(exposed I d).card := by
  have part : FreshZone I d p \ FreshZone target_ d y ⊆ exposed I d \ exposed target_ d := by
    intro z hz
    obtain ⟨m,n⟩ := Finset.mem_sdiff.mp hz
    exact Finset.mem_sdiff.mpr (e.dropped m n)
  have paid := Finset.card_le_card part
  have sub := new_subset e.legal e.away e.prev.2.2.1.le
  have a := Finset.card_le_card sub
  have b := Finset.card_le_card e.nested
  rw [Finset.card_sdiff_of_subset sub,Finset.card_sdiff_of_subset e.nested] at paid
  omega

theorem unchanged_band (h : Band I d u z) (away : ¬ Band I d p z) : Band target_ d u z := by
  intro a wall
  by_cases old : a∈I.visible
  · exact h _ ⟨by rw [←Solo.other_after I d p L];exact wall.1,old⟩
  have same : Band I d p a := by
    have eq : origin I p a=p := by simp [origin,old]
    have near := e.band_origin wall.2
    rw [eq] at near
    exact near.symm
  constructor
  · intro lo
    by_contra! hi
    exact away (same.trans (h.symm.middle hi lo.le).symm)
  · intro lo
    by_contra! hi
    exact away (same.trans ((h.middle hi lo.le).symm.trans h))

end Edit

end Zig.Region

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
