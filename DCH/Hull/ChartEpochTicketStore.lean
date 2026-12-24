module

public import DCH.Hull.ChartEpochTicketReady
public import DCH.Hull.ChartSlotPublishTrim
import Mathlib.Tactic

/-! Run a rank operation in the private registers, preserving the other chart handles. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}

open Slot.Primary.Lift
open Buckets (Config)
open Buckets.Lines (Bench)
variable {W : Epoch.Registry.Wiring K} {a : State hs hp j} {cr : ℕ}
  {s t : Memory K 6} {h frame : Rows 6} {p : Point}


variable {Z : Bank P.wiring} {m : Store K 6}


open Buckets.Lines (Outside Contacts)
variable {full : Bench} {after : Rows 6}


namespace Bank
variable (Z : Bank W)
def insert := RegisterMap.program registeredInsert Z.route

def save (t : Memory K 6) (u : Bench) : Memory K 6 := RegisterMap.store Z.route t.reg u

theorem save_kept (i : Fin K) (ne : ∀j,Z.saved j≠i) :
    (Z.save t full).extra i=t.extra i := by
  apply RegisterMap.outside
  intro j
  change Z.wire j≠slot i
  unfold wire
  split_ifs
  · exact (slot_ne _ _).symm
  · exact (slot_ne _ _).symm
  · exact (slot_ne _ _).symm
  · simp [slot,ne]

theorem save_private (i : Fin 39) (x : i≠0) (y : i≠1) (p : i≠38) :
    (Z.save t full).extra (Z.saved i)=full.reg i := by
  change RegisterMap.words Z.route t.reg full.reg (slot (Z.saved i))=_
  rw [← Z.private_ i x y p,RegisterMap.inside]

theorem save_retained (t : Memory K 6) (full : Bench) (after : Rows 6) :
    Retained full (Z.view ⟨(Z.save t full).extra,after⟩) := by
  refine ⟨?_,Z.save_private 35 (by decide) (by decide) (by decide),
    Z.save_private 36 (by decide) (by decide) (by decide),
    Z.save_private 37 (by decide) (by decide) (by decide)⟩
  funext i
  fin_cases i
  · exact Z.save_private 5 (by decide) (by decide) (by decide)
  · exact Z.save_private 10 (by decide) (by decide) (by decide)
  · exact Z.save_private 12 (by decide) (by decide) (by decide)
  · exact Z.save_private 13 (by decide) (by decide) (by decide)
  · exact Z.save_private 14 (by decide) (by decide) (by decide)
  · exact Z.save_private 25 (by decide) (by decide) (by decide)

theorem store_runs {n l : ℕ} (go : registeredInsert.Runs (Z.gather t) full n l) :
    Z.insert.Runs t (Z.save t full) n l := by
  have run := RegisterMap.runs registeredInsert Z.route t.reg go
  unfold gather at run
  rw [RegisterMap.store_gather] at run
  exact run

end Bank

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
