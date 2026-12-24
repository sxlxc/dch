module

public import DCH.Hull.ChartEpochTicketHandle
public import DCH.Hull.ChartSlotPublishRecover
import Mathlib.Tactic

/-! Wire the registered insertion into a larger caller. The two arguments and ticket come from public ports. The level register is shared with the header. -/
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


structure Bank (W : Epoch.Registry.Wiring K) where
  saved : Fin 39 ↪ Fin K
  level : saved 5=W.header.level
  outside : ∀j,W.Outside (saved j)
  count : ∀j,saved j≠W.header.live
  points : ∀j,saved j≠W.header.points
  release : ∀j,saved j≠W.header.arena

namespace Bank
variable (Z : Bank W)

def wire (i : Fin 39) : Fin (9+K) :=
  if i=0 then port 1 else if i=1 then port 2 else if i=38 then port 4 else slot (Z.saved i)

def route : Fin 39 ↪ Fin (9+K) where
  toFun := Z.wire
  inj' := by
    intro i j eq
    unfold wire at eq
    split_ifs at eq <;> first
      | solve | subst_vars; rfl
      | solve | exact (slot_ne _ _ eq).elim
      | solve | exact (slot_ne _ _ eq.symm).elim
      | solve | apply Z.saved.injective;simpa [slot] using eq
      | solve | simp [port] at eq

def gather (s : Memory K 6) : Bench := RegisterMap.gather Z.route s
def view (m : Store K 6) : Bench := RegisterMap.gather Z.saved m

theorem private_ (i : Fin 39) (x : i≠0) (y : i≠1) (p : i≠38) :
    Z.route i=slot (Z.saved i) := by simp [route,wire,x,y,p]

theorem retain (held : W.Preserved s t) (own : Rows 6) :
    Retained (Z.view ⟨s.extra,own⟩) (Z.gather t) := by
  have same (i : Fin 39) (x : i≠0) (y : i≠1) (p : i≠38) :
      (Z.gather t).reg i=(Z.view ⟨s.extra,own⟩).reg i := by
    change t.reg (Z.route i)=s.extra (Z.saved i)
    rw [Z.private_ _ x y p]
    exact held _ (Z.outside i) (Z.count i) (Z.points i) (Z.release i)
  refine ⟨?_,same 35 (by decide) (by decide) (by decide),
    same 36 (by decide) (by decide) (by decide),same 37 (by decide) (by decide) (by decide)⟩
  funext i
  fin_cases i
  · exact same 5 (by decide) (by decide) (by decide)
  · exact same 10 (by decide) (by decide) (by decide)
  · exact same 12 (by decide) (by decide) (by decide)
  · exact same 13 (by decide) (by decide) (by decide)
  · exact same 14 (by decide) (by decide) (by decide)
  · exact same 25 (by decide) (by decide) (by decide)

end Bank

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
