module

public import DCH.Hull.ChartGrowthCurrent
public import DCH.Hull.ChartEpochOptimal
import Mathlib.Tactic

/-! Compose the two-round editor with global rebuilding, both query
controllers and all eight physical charts. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth
open PointerMachine HeapFrame Parametric
open Merger.Physical.BridgeCode
open scoped Classical

variable {K : ℕ} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D} {X : Index hp}

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}

theorem of_editor (hs : Merger.Spec ops rep φ C) (P : Editor (optimal hs) K) :
    HullProgram.ExistsWithBounds :=
  of_edits hs P.edits

theorem of_updates (hs : Merger.Spec ops rep φ C) (e : Epoch.OptimalEdits hs K) :
    HullProgram.ExistsWithBounds :=
  of_editor hs (Epoch.editor hs e)

end DCH.Primal.Physical.ChartIndex.Growth
