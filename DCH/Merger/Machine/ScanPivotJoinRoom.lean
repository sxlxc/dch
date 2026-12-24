module

public import DCH.Merger.Machine.ScanPivotJoinLedger
import Mathlib.Tactic

/-! The activated search cache occupies one fixed-size descriptor per record in the existing archive. Count both orientations and all untouched handles, including the four retained probe pointers and their counters. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open PointerMachine FingerTree.Code SourceSplice SharedHandle SharedHandle.Creation BridgeCode
open OracleArray OracleArray.ProbeTree.Junction Overlay Historical
open scoped Classical


open Exchange ArchiveSpace

variable {S T : Finset Point} {G K : Finset Shortcut}
  {a b : SiteEnd S T G} {table : CandidateTable S} {tab : CandidateTable T}

private theorem stored_le (s : HeldSites table a b) :
    (Exchange.stored s).length≤heldVolume s := by
  induction s with
  | done => exact le_rfl
  | step _ _ ih =>
    rw [Exchange.stored,List.length_cons,heldVolume]
    omega

private theorem inside_le (s : Sites table a b) : (inside s).length≤s.records.length := by
  induction s with
  | done => exact le_rfl
  | step c _ ih =>
    cases c <;> simp only [inside,Sites.records,List.length_cons] <;> omega

private theorem outside_le {bands : List (SiteBand S T G)} (r : Opposite (K:=K) tab bands) :
    (outside r).length≤(r.blocks.map fun z => heldVolume z.cells).sum := by
  induction r with
  | done => exact le_rfl
  | forward _ _ _ ih => exact ih
  | reverse _ _ _ _ _ _ cells _ ih =>
    simp only [outside,Opposite.blocks,List.map_cons,List.sum_cons,List.length_append]
    exact Nat.add_le_add (stored_le cells) ih

theorem descriptors (s : Sites table a b) (r : Opposite (K:=K) tab s.bands) :
    (inside s).length+(outside r).length≤ArchiveSpace.volume s r := by
  have := inside_le s
  have := outside_le r
  unfold ArchiveSpace.volume
  omega

variable {I : Inputs} {d : Bool} {X : Finset Point} {w : Model I d X}

def slots (w : Model I d X) := (inside w.arc.main).length+(outside w.arc.rev).length

theorem space (ok : w.Valid) :
    slots w≤w.size ∧ w.size+16*slots w≤320*(1+I.left.length+I.right.length) := by
  have bound : slots w≤ArchiveSpace.volume w.arc.main w.arc.rev := descriptors _ _
  have := ok.volume
  have := ok.size
  refine ⟨?_,by omega⟩
  unfold Model.size
  omega

open Symbolic
theorem concrete_space (s : Specialized.Setting) (v : Concrete s) :
    slots v.core.raw.store.model≤v.size := by
  have bound : slots v.core.raw.store.model≤
      ArchiveSpace.volume v.core.raw.store.model.arc.main v.core.raw.store.model.arc.rev := descriptors _ _
  change _≤v.core.raw.store.model.size+_+_+_+2
  unfold Model.size
  omega

end DCH.Merger.Physical.PaperReplace.Direct.Junction
