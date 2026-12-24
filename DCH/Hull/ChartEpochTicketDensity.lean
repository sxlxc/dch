module

public import DCH.Hull.ChartEpochCommands
import Mathlib.Tactic

/-! At the final command the symbolic comparison proof gives density for the actual post-update index, including for input sets with equal coordinates. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D}


theorem dense (a : State hs hp j) (u : ℕ) : ¬a.data.idx.db.links.dirty u := by
  obtain ⟨_,_,_,_,_,_,_,history,_⟩ := a.data.history
  obtain ⟨η,⟨shadow⟩⟩ := history.comparison.exists
  obtain ⟨_,ok⟩ := shadow.other.represented
  change ¬(a.data.idx.real a.book.tag η).db.links.dirty u
  rw [shadow.project]
  exact ok.dense u

theorem final_dense (a : State hs hp j) (idx : IndexState hp) (cmd : SCall)
    (last : a.data.idx=(batch a idx [cmd]).ret.data) (u : ℕ) :
    ¬(one a idx cmd).ret.data.db.links.dirty u := by
  have exact_ : a.data.idx=(one a idx cmd).ret.data := last
  rw [←exact_];exact dense _ _

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
