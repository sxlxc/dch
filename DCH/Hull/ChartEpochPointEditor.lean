module

public import DCH.Hull.ChartEpochPointSeed
public import DCH.Hull.ChartEpochAssemble
import Mathlib.Tactic

/-! The two tagged rounds require only two point routines with a framed
representation. The controller contributes eight registers for the
replay loop, internal doubling clock, and global rebuilding counters. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine Parametric

variable {K : ℕ} {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  (hs : Merger.Spec ops rep φ C)

theorem fresh_view (j : ℕ) : view hs ((outer hs).init j).ret ∅ .nil := by
  apply Layer.empty
  rfl

def PointEdits (hs : Merger.Spec ops rep φ C) (K : ℕ) :=
  { P : PointProgram (TaggedState hs) K // Points (outer hs) (view hs) P }

def fromPoints (e : PointEdits hs K) : OptimalEdits hs (K+4+2) :=
  fromSeed hs ⟨e.1.program (outer hs),e.2.seed (fun j _ => fresh_view hs (j+1))⟩

def pointEditor (e : PointEdits hs K) : Editor (optimal hs) (K+8) :=
  editor hs (fromPoints hs e)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch
