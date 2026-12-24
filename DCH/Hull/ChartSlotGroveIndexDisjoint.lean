module

public import DCH.Hull.ChartSlotOwnerJournal
import Mathlib.Tactic

/-! Distinct ranked addresses carry disjoint point sets even if one block has emptied. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Kinetic Tournament Parametric Outer Catalog
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D}
  {j h : ℕ} {m k : Rows 6} {ids : List ℕ} {d : Table (epochHeight j)}
  {stack count : Word}

open Lift.Owner (removedLines)

theorem disjoint_target (v : Tagged hs hp j) (p : Point) (live : p∈v.data.live) :
    ∀ i∈v.data.frame.epoch.head.ranks.flatten, i≠Slot.target v p live →
      Disjoint (v.data.frame.epoch.head.blocks.get i).lines (removedLines v p live) := by
  let f := v.data.frame
  let separate := fun a b => Disjoint (f.epoch.head.blocks.get a).lines (f.epoch.head.blocks.get b).lines
  have : Std.Symm separate := ⟨fun _ _ h => Disjoint.symm h⟩
  have pair : f.epoch.head.ranks.flatten.Pairwise separate := by
    have rel := f.epoch.valid.1.apart
    rw [flatten_rank] at rel
    exact (List.pairwise_map (f := f.epoch.shadow.layer.blocks.get)
      (R := fun a b => Disjoint a.lines b.lines)).mp rel
  intro i hi ne
  exact pair.forall hi (Slot.target_active v p live) ne

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
