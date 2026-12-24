module

public import DCH.Hull.ChartEpochKernel
public import DCH.Hull.ChartEpochOptimal
import Mathlib.Tactic

/-! Specialize the boundary controller to the second tagged epoch.
The physical obligations now concern its individual add, erase, and
rebuild routines, with the first compiled round as the query layer. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog

variable {K : ℕ} {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  (hs : Merger.Spec ops rep φ C)

theorem base_mono : Monotone (fun n => n*logBudget n) :=
  fun _ _ le => Nat.mul_le_mul le (Rebuild.logBudget_mono le)

def inner := Tagged.kernel hs baseHeap baseVertical_directional base_mono

def outer := Tagged.updates hs ((inner hs).heap base_mono).toVerticalHeap (boost_mono base_mono)

abbrev TaggedState := Tagged hs ((inner hs).heap base_mono).toVerticalHeap

def view : View (TaggedState hs) :=
  fun {j} a => Layer (round hs mutableBase baseVertical_directional base_mono)
    j a.data.idx a.book.tag

theorem agreement : Agreement (outer hs) (view hs) (optimal hs) where
  empty := rfl
  sound := fun h => h
  query := fun _ _ _ _ => Iff.rfl
  insert := rfl
  delete := rfl

def FixedEdits (hs : Merger.Spec ops rep φ C) (K : ℕ) :=
  { P : Stages (TaggedState hs) K // Fixed (outer hs) (view hs) P }

def fromFixed (e : FixedEdits hs K) : OptimalEdits hs (K+2) :=
  ⟨e.1.engine (outer hs),e.2.updates (agreement hs)⟩

def fixedEditor (e : FixedEdits hs K) : Editor (optimal hs) (K+2+2) :=
  editor hs (fromFixed hs e)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch
