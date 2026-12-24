module

public import DCH.Hull.ChartEpochJournal
import Mathlib.Tactic

/-! The same journal compiler applies to the base resident and the
resident obtained by one arbitrary-time round. Both inherit the same
physical ordering and rebuilding code. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
open PointerMachine Parametric Kinetic

variable {K : ℕ} {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {H : Type} {D : ℕ → ℕ} {hp : Parametric.Heap H D}
  {P : Compiler hs hp K} {X : Index hp} {mono : Monotone D}

theorem blank (hs : Merger.Spec ops rep φ C) (X : Index hp) (mono : Monotone D) (j : ℕ) :
    layer hs X ((updates hs hp mono).init j).ret ∅ .nil := by
  apply Layer.empty
  rfl

theorem fixed (prefix_ : Front X mono P) (last : Publisher X mono P) :
    Fixed (updates hs hp mono) (layer hs X) (P.program mono).assembled :=
  ((points prefix_ last).seed (fun j _ => blank hs X mono (j+1))).fixed

abbrev firstView (hs : Merger.Spec ops rep φ C) := @layer _ _ _ _ _ _ _ _ hs mutableBase

abbrev firstIndex (hs : Merger.Spec ops rep φ C) :=
  round hs mutableBase baseVertical_directional base_mono

theorem innerPoints {Q : Compiler hs baseHeap K}
    (prefix_ : Front mutableBase base_mono Q) (last : Publisher mutableBase base_mono Q) :
    Points (inner hs).toEpochUpdates (layer hs mutableBase) Q.target :=
  points prefix_ last

theorem innerFixed {Q : Compiler hs baseHeap K}
    (prefix_ : Front mutableBase base_mono Q) (last : Publisher mutableBase base_mono Q) :
    Fixed (inner hs).toEpochUpdates (layer hs mutableBase) (Q.program base_mono).assembled :=
  fixed prefix_ last

def outerPoints {Q : Compiler hs ((inner hs).heap base_mono) K}
    (prefix_ : Front (firstIndex hs) (boost_mono base_mono) Q)
    (last : Publisher (firstIndex hs) (boost_mono base_mono) Q) :
    PointEdits hs K := ⟨Q.target,points prefix_ last⟩

def outerEditor {Q : Compiler hs ((inner hs).heap base_mono) K}
    (prefix_ : Front (firstIndex hs) (boost_mono base_mono) Q)
    (last : Publisher (firstIndex hs) (boost_mono base_mono) Q) :
    Editor (optimal hs) (K+8) := pointEditor hs (outerPoints prefix_ last)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal
