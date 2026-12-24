module

public import DCH.Hull.ChartEpochEditor
import Mathlib.Tactic

/-! Instantiate the historical editor with both arbitrary-time rounds.
The initial query root is null. Maintaining the program's private
representation and its physical query layer across the two individual
heap updates suffices. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric

variable {K : ℕ} {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  (hs : Merger.Spec ops rep φ C)

def OptimalEdits (hs : Merger.Spec ops rep φ C) (K : ℕ) :=
  { P : Engine (optimalHeap hs).1 K // Updates (optimal hs) P }

theorem empty : (optimal hs).At ∅ .nil (OptimalHull.heap hs).empty ∅ := by
  apply Layer.empty
  rfl

def simulation (e : OptimalEdits hs K) : Simulation (optimal hs) K :=
  ⟨e.1,e.2,empty hs⟩

def editor (e : OptimalEdits hs K) : Editor (optimal hs) (K+2) :=
  (simulation hs e).editor

end DCH.Primal.Physical.ChartIndex.Growth.Epoch
