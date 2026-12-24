module

public import DCH.Unified.Merger.PhysMergerFinal.Assemble
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeCases

/-! Hull corollaries for the intermediate merger interfaces.
The construction of the merger uses only the routines and their cost bounds.
Only these corollaries need the bootstrap and global rebuilding. -/

@[expose] public section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine DisjointCore SpineCore

theorem fullyDynamicHull_of_strongRepair {P : Invariant} (a : StrongRepair P) :
    HullProgram.ExistsWithBounds :=
  fullyDynamicHull_of_physMerger a.merger

theorem fullyDynamicHull_of_producer {P : Invariant} (a : Producer P) :
    HullProgram.ExistsWithBounds :=
  fullyDynamicHull_of_strongRepair a.repair

theorem fullyDynamicHull_of_reverse {P : Invariant} (c : ReverseProgram P) :
    HullProgram.ExistsWithBounds :=
  fullyDynamicHull_of_producer c.producer

theorem fullyDynamicHull_of_publish {P : Invariant} (c : PublishProgram P) :
    HullProgram.ExistsWithBounds :=
  fullyDynamicHull_of_reverse c.reverse

namespace Codec

variable {R S A B α β δ n : ℕ} {P : Invariant}

theorem fullyDynamicHull {width : R_core ≤ R} {code : Bool → Bool → Bool → Routine R 10}
    (edits : ∀ depth, EditRuns P depth width A (code depth)) : HullProgram.ExistsWithBounds :=
  fullyDynamicHull_of_physMerger (TieBookWrapper.physMerger_of_core (core edits))

theorem combine {code : Bool → Routine (Width n) 10}
    {shallow : Bool → Bool → Routine (Width n) 10}
    (finish : Complete P n A code) (front : EditRuns P false (room n) B shallow) :
    HullProgram.ExistsWithBounds := by
  let C := max B (max (A+152) (C_spine+5))
  let all : Bool → Bool → Bool → Routine (Width n) 10 :=
    fun deep => if deep then deepCode code else shallow
  apply fullyDynamicHull (code:=all) (P:=P) (width:=room n) (A:=C)
  intro depth
  cases depth
  · intro D root I K u k h J G b p xs flip f g x s funds lay ends packed deep edit sp ptr top dir input
    obtain ⟨t,v,j,h',w,run,head,rep,res,keep,paid⟩ :=
      front (s:=s) funds lay ends packed deep edit sp ptr top dir input
    have le : B ≤ C := le_max_left ..
    exact ⟨_,_,_,_,w,run.mono le_rfl (Nat.add_le_add_right (Nat.mul_le_mul_right _ le) _),
      head,rep,res,keep,paid.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)⟩
  exact deep_runs finish ((le_max_left ..).trans (le_max_right ..))
    ((le_max_right ..).trans (le_max_right ..))

variable {src : R_core ≤ R} {dst : R_core ≤ S}
  {code : Bool → Bool → Routine R 10}

theorem combine_both {deep : Bool → Bool → Routine S 10}
    (shallow : EditRuns P false src A code)
    (hidden : EditRuns P true dst B deep) :
    HullProgram.ExistsWithBounds :=
  fullyDynamicHull_of_physMerger (merger_both (src:=src) (dst:=dst) shallow hidden)

theorem combine_deep (width : 1000 ≤ α)
    (restore : Reconstruction (Traversal.indexed α β))
    (shallow : EditRuns (Traversal.indexed α β) false src A code) :
    HullProgram.ExistsWithBounds :=
  combine_both (src:=src) (dst:=controller_room) shallow (deep_debited width estimates restore)

theorem of_surface {src : R_core ≤ R} {code : Bool → Bool → Routine R 10}
    (width : 1000 ≤ α)
    (shallow : EditRuns (Traversal.indexed α β) false src A code) :
    HullProgram.ExistsWithBounds :=
  combine_both (src:=src) (dst:=controller_room) shallow (indexed_deep width)

theorem via_surface {src : R_core ≤ R} {code : Bool → Bool → Routine R 10}
    (width : 1000 ≤ α)
    (shallow : EditRuns (Fuse.indexed α β δ) false src A code) :
    HullProgram.ExistsWithBounds :=
  combine_both (src:=src) (dst:=controller_room) shallow (deep_with_energy width)

end Codec

namespace Before
open Block
variable {α β M γ : ℕ}

theorem Producer.hull (a : Producer α β) (width : 1000 ≤ α) : HullProgram.ExistsWithBounds :=
  Codec.via_surface (src:=a.capacity') width a.shallow

theorem PublishProgram.hull (c : PublishProgram α β) (width : 1000 ≤ α) :
    HullProgram.ExistsWithBounds :=
  c.reverse.producer.hull width

theorem Application.hull {look : Bool → Bool → Lookup (3072+M)} (app : Application γ look) :
    HullProgram.ExistsWithBounds :=
  app.program.hull (by decide)

theorem OpenCase.hull {code : CaseRoutine M} {extra : ℕ} (opened : OpenCase M γ code extra) (pos : 1 ≤ γ) :
    HullProgram.ExistsWithBounds :=
  (opened.program pos).hull (by decide)

end Before
end DCH.Unified.Merger.PhysMergerFinal.Finish
