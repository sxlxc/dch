module

public import DCH.Lower.PointerCall
public import DCH.Hull.Main

/-! The upper bound supplies a witness for the extreme-query lower bound.
Keep the dependency on the physical construction out of DCH.Lower itself. -/

@[expose] public section
namespace DCH.Lower

/-- The insertion and extreme-query interface has a real-RAM implementation
with a logarithmic budget on mixed traces, starting from the empty set. -/
theorem extremeProgram_exists :
    ∃ (C : Type) (Q : ExtremeProgram C), ∃ rep, ExtremeSpec Q rep ∧
      ExtremeAmortizedBound Q (fun n => ↑(logBudget n)) (fun n => ↑(logBudget n)) := by
  obtain ⟨P,rep,K,spec⟩ := virtualFullyDynamicHull
  exact ⟨_,_,(Pointer.simulation P).transfer spec⟩

end DCH.Lower
