module

public import DCH.Merger.Machine.ReplaceSymbolicPadded
public import DCH.Merger.Machine.ReplaceAugmentMeter

import Mathlib.Tactic

/-! For every finite set of original points, one setting works for every mixture of priorities. Neither frame is scanned when charging the search. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation BridgeCode TwoSource
open BridgeCode.Capture BridgeCode.RepairBatch BridgeCode.RayScan BridgeCode.CertificateDifference Overlay
open FiniteQueue (Ticket)
open CertificateEventDelta EqualityIndex Historical GuardIndex LostEquality Publish
open WorkingGuard Reestablish
open Cslib.Algorithms.Lean CreateShortcuts ReverseJobs
open ReversePatch
open scoped Classical


variable {I : Inputs} {d : Bool} {p lo hi : Point} {L : List Point}
local notation "J" => I.replace d p L
local notation "S" => List.toFinset (Inputs.side I (!d))
local notation "V" => List.toFinset (Inputs.side I d)
local notation "T" => List.toFinset (Inputs.side J d)


namespace Direct.Symbolic
open Filter
open Specialized (Setting)
open Labelled (Manager)
variable {Y : Inputs}
namespace Online.Search
open Tie (Payload)
variable {s : Setting} {D : Finset Payload} {j : Journal}
  {X : Finset Point} {w : Model I d X} {a : Active I} {img : SourceImage Y}
  {reuse : Point → Option ℕ} {csp : ℕ}

theorem palette_mono {A B : Finset Point} (sub : A⊆B) : palette A⊆palette B := by
  have pool : Tie.pool A⊆Tie.pool B := fun _ h => Tie.mem_pool.mpr (sub (Tie.mem_pool.mp h))
  exact Finset.union_subset_union (Finset.union_subset_union
    (Finset.image_mono _ pool) (Finset.Subset.refl _)) (Finset.Subset.refl _)

def augmentation : Augment.Meter where
  rate := editRate
  extra _ := rawCredit
  charged := charged
  calls A := by
    filter_upwards [good (palette A),scale.covers A] with s agree domain
    intro I Y H K d p L w loc raw U B _ after_ eq gone legal dom dom' rep run
    have cover : (s.inner.pad B).points⊆(palette A).image (point s) :=
      fun _ m => covered (s:=s) (H:=K) after_ m
    rw [←eq] at cover dom'
    exact padded agree (palette_mono domain) cover dom dom' legal gone rep run

theorem cap (s : Setting) (v : Concrete s) :
    augmentation.extra s v.core.raw ≤ initialRate*v.size := by
  have bound := credit_le (s.inner.pad v.core.raw.inputs)
  refine bound.trans (Nat.mul_le_mul_left _ ?_)
  unfold Labelled.Manager.size Labelled.Core.size
  omega

end Online.Search

end Direct.Symbolic

end DCH.Merger.Physical.PaperReplace
