module

public import DCH.Kinetic.Optimal
public import DCH.Kinetic.MergerPrimary

/-! Functional Theorem 6 instantiated with the recursively checked
merger-based primary. The remaining geometric hypothesis is exactly the
public merger contract. Cost counts the operation model's reads, edits,
rebuilds and occupied records. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic

theorem optimal_of_merger {σ ops rep φ C} (hs : Merger.Spec (σ := σ) ops rep φ C) :
    let A := historicalKineticHeap (BlockState.primary hs)
    Total A ∧
    (∀ {s v : Frame A} {op n}, (calls A).Tr s (op,n) v → Result s op v) ∧
    ∃ c : ℕ, (∀ s : Frame A, s.data.space A ≤ c*(s.lines.card+1)) ∧
      ∀ {v ops states}, CostedTrace (calls A) (Frame.empty A) ops v states →
        traceTime ops ≤ c*traceBudget budget states ops :=
  optimal_of_primary (BlockState.primary hs)

/-- Evaluating the actual returned line answers the numerical version of
kinetic-find-min from §3.5. Empty heaps produce no numerical value. -/
theorem calls_query_value {H} {A : Instance H logBudget} {s v : Frame A} {n t ans}
    (run : (calls A).Tr s (.query t ans,n) v) :
    ans.map (fun p => dual p t) = if h : s.lines.Nonempty then some (envelope s.lines h t) else none := by
  have minimum := (calls_correct run).2.2
  cases ans with
  | none =>
    change s.lines = ∅ at minimum
    simp [minimum]
  | some p =>
    obtain ⟨mem,active⟩ := minimum
    have non : s.lines.Nonempty := ⟨p,mem⟩
    simp [non,(Envelope.active_iff_eq mem t).mp active]

end DCH.Kinetic
