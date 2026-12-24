module

public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeCases
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenImplementation

@[expose] public section
namespace DCH.Merger

open DCH.Unified.Merger.PhysMergerFinal.Finish

/-- Paper Theorem 4. A single geometric pointer machine implements creation,
replacement on either input and reclamation with stable visible locators,
amortized work charged to the input and report, and linear peak space. -/
theorem existsWithBounds : Nonempty Unified.PhysMerger := by
  let program := Block.Opened.implementation.program Block.Opened.openRate_pos
  let producer := program.reverse.producer
  exact ⟨Codec.merger_both (src:=producer.capacity') (dst:=Codec.controller_room)
    producer.shallow (Codec.deep_with_energy (by decide))⟩

end DCH.Merger
