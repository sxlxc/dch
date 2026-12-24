module

public import DCH.Hull.ChartEpochTicketBank
import Mathlib.Tactic

/-! Sixty-six private registers suffice for the registry and the insertion program together. Their positions may be embedded anywhere in the controller. -/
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


namespace Bank

def core (f : Fin 66 ↪ Fin K) : Fin 39 ↪ Fin K where
  toFun i := f (Fin.castAdd 27 i)
  inj' := fun _ _ h => Fin.ext (congrArg (fun x : Fin 66 => x.val) (f.injective h))

def tree (f : Fin 66 ↪ Fin K) : Fin 24 ↪ Fin K where
  toFun i := f ⟨39+i.val,by omega⟩
  inj' := by
    intro i j h
    have eq := congrArg Fin.val (f.injective h)
    change 39+i.val=39+j.val at eq
    omega

theorem separate (f : Fin 66 ↪ Fin K) (i : Fin 24) (j : Fin 39) :
    tree f i≠core f j := by
  intro h
  have eq := congrArg Fin.val (f.injective h)
  change 39+i.val=j.val at eq
  omega

def wiring (f : Fin 66 ↪ Fin K) : Epoch.Registry.Wiring K where
  header := ⟨f 5,f 63,f 64,f 65⟩
  distinct := ⟨f.injective.ne (by decide),f.injective.ne (by decide),f.injective.ne (by decide),
    f.injective.ne (by decide),f.injective.ne (by decide),f.injective.ne (by decide)⟩
  bank := tree f
  level i := separate f i 5
  live i := f.injective.ne (by intro h;have t := congrArg Fin.val h;change 39+i.val=63 at t;omega)
  points i := f.injective.ne (by intro h;have t := congrArg Fin.val h;change 39+i.val=64 at t;omega)
  arena i := f.injective.ne (by intro h;have t := congrArg Fin.val h;change 39+i.val=65 at t;omega)

def build (f : Fin 66 ↪ Fin K) : Bank (wiring f) where
  saved := core f
  level := rfl
  outside i j := separate f j i
  count i := f.injective.ne (by intro h;have t := congrArg Fin.val h;change i.val=63 at t;omega)
  points i := f.injective.ne (by intro h;have t := congrArg Fin.val h;change i.val=64 at t;omega)
  release i := f.injective.ne (by intro h;have t := congrArg Fin.val h;change i.val=65 at t;omega)

end Bank

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
