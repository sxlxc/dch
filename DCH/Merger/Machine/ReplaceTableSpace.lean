module

public import DCH.Merger.Machine.ReplaceThreadRun
public import DCH.Merger.Machine.ReplaceTurnClipped

/-! One field is reserved for each clipped vertex in each
direction. Count those fields separately from the heap and the
interleaved cells, including vertices outside the working slab. -/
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

open Reclaim
namespace Threaded

variable {reuse : Point→Option ℕ} {csp handle : ℕ}
variable {g h : ReversePatch.Links.Store} {time : ℕ}

variable {X : Finset Point} {f : Cabinet I d X} {f₀ : Cabinet I d (I.side (!d)).toFinset}
  {tr : Cabinet.Trace f₀ p L} {silent : Cabinet.BlankTrace f₀ p L lo hi}

variable {Y : Inputs} {w : Depot I d X} {b : CallResult (Depot Y d X)}
  {index : FieldsAt} {lost : List Row} {issued : List Bundle}


variable {book now : Spine.PinTables}

theorem clipped_bound {U : Finset Point} {G : Finset Shortcut} {rs : List CutGuard}
    (index : Extents U G rs) : (UpperChain (discretize U G)).length≤6*U.card := by
  have nd : (UpperChain U).Nodup :=
    (upperChain_increasing U).imp (fun a eq => a.ne (congrArg Prod.fst eq))
  have size : (UpperChain U).length≤U.card := by
    rw [←List.toFinset_card_of_nodup nd]
    exact Finset.card_le_card fun _ h => upperVertices_subset _ (mem_upperChain.mp (List.mem_toFinset.mp h))
  have guard := guards_of_extents rs G index.members
    (fun g m => (index.geometry g m).subset) (Set.Subset.rfl : upperClosure U ⊆ _)
  have shape := (materializeCuts_correct rs guard index.order index.separate).1
  let marks := (cutOwners rs (UpperChain U)).1
  have len : marks.length=(UpperChain U).length := by
    have z := (cutOwners_correct rs _ _ guard (upperChain_increasing _) index.order).1
    rw [←List.length_map (f:=MarkedVertex.p)]
    exact congrArg List.length z
  have cost := Scan.visits_le (allCutSamples marks)
  have ns := samples_length marks
  rw [←shape]
  change (Scan.build (allCutSamples marks)).1.length≤_
  omega

def fields (f : Cabinet I d X) :=
  (UpperChain (discretize V f.arc.G)).length+(UpperChain (discretize X f.K)).length

theorem fields_bound (ok : f.Valid) : fields f≤6*(I.left.length+I.right.length) := by
  have paired := ok.shelled.stationed.ported.tapes.base
  have left := clipped_bound paired.main.index
  have right := clipped_bound paired.back.2.1
  have n : X.card+(V).card≤I.left.length+I.right.length := by
    rw [ok.source]
    exact source_count I d
  unfold fields
  omega

end Threaded
end DCH.Merger.Physical.PaperReplace
