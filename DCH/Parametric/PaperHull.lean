module

public import DCH.Parametric.OptimalHull
public import DCH.Kinetic.MergerOptimal
public import DCH.Merger.Machine.ReplaceSymbolicEnd

/-! Apply both higher-level reductions to the symbolic merger.
These are results in the costed functional model. The instruction
and peak-space requirements of HullProgram are separate. -/

@[expose] public section
noncomputable section
namespace DCH
open Merger.Physical.PaperReplace.Direct

namespace Kinetic

theorem paperKineticHeap :
    ∃H : Type, ∃A : Instance H logBudget, Total A ∧
      (∀ {s v : Frame A} {op n}, (calls A).Tr s (op,n) v → Result s op v) ∧
      ∃ c : ℕ, (∀ s : Frame A, s.data.space A ≤ c*(s.lines.card+1)) ∧
        ∀ {v ops states}, CostedTrace (calls A) (Frame.empty A) ops v states →
          traceTime ops ≤ c*traceBudget budget states ops := by
  exact ⟨_,_,optimal_of_merger Symbolic.Online.Search.specification⟩

end Kinetic

namespace Parametric
open Primal Cslib.Algorithms.Lean

def paperHeap : Σ H : Type,{ h : Heap H logBudget // Stores.Directional h } :=
  optimalHeap Symbolic.Online.Search.specification

namespace PaperHull

/-- Functional guarantees kept separate from instruction-level realization. -/
structure Guarantees {H : Type} (h : Heap H logBudget) : Prop where
  initial : Stores.Valid h (Stores.empty h) ∅ ∧ Stores.credit h (Stores.empty h)=0
  operation : ∀ {s S}, Stores.Valid h s S → ∀ op : HullOp, op.legal S →
    let z := Stores.call h s op
    Stores.Valid h z.ret.1 (op.apply S) ∧ ValidAnswer S op z.ret.2 ∧
      z.time+Stores.credit h z.ret.1≤Stores.credit h s+4*Stores.factor h*logBudget S.card ∧
      (HullProgram.IsQuery op → z.time≤Stores.factor h*logBudget S.card)
  trace : ∀ {u calls states}, CostedTrace (Stores.transitions h) (Stores.initial h) calls u states →
    traceTime calls≤4*Stores.factor h*traceBudget (fun s _ => logBudget s.inputs.card) states calls
  storage : ∀ {s S}, Stores.Valid h s S →
    Stores.space h s≤(16*h.factor+32)*(S.card+1)
  total : ∀ (s : Stores.Configuration h) (op : HullOp), op.legal s.inputs →
    ∃ u,(Stores.transitions h).Tr s (op,(Stores.call h s.state op).time) u

theorem fromMerger {σ : Type} {ops : Merger.Operations σ}
    {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
    (hs : Merger.Spec ops rep φ C) : Guarantees (OptimalHull.heap hs) where
  initial := ⟨Stores.empty_valid _,Stores.empty_credit _⟩
  operation := OptimalHull.operation hs
  trace := OptimalHull.trace hs
  storage := OptimalHull.storage hs
  total := OptimalHull.total hs

theorem verified : Guarantees paperHeap.2.1 :=
  fromMerger Symbolic.Online.Search.specification

end PaperHull
end Parametric
end DCH
