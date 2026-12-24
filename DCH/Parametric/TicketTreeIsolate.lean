module

public import DCH.Parametric.TicketTreeStart
import Mathlib.Tactic

/-! The saved root and point are the only externally supplied arguments.
Every register seen by the directory routine is safe for heap framing. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


open Protection

variable {s : Full} {d : Directory} {p : Point} {b : TicketBook}

def Argument (s : Full) (d : Directory) (p : Point) :=
  s.reg 0=root d.tree ∧ s.reg 6=.scalar p.1 ∧ s.reg 13=.scalar p.2

theorem input_loaded (arg : Argument s d p) (b : TicketBook) :
    Input (low (loaded s b.next)).base b d p := by
  obtain ⟨r,x,y⟩ := arg
  constructor
  · change (loaded s b.next).reg 0=_
    simp [loaded,Store.put,ClearRegisters.clean,scratch,r]
  · change (loaded s b.next).reg 6=.scalar p.1 ∧ (loaded s b.next).reg 13=.scalar p.2
    simp [loaded,Store.put,ClearRegisters.clean,scratch,x,y]
  · rfl
  · rfl

theorem regs_loaded (arg : Argument s d p) (n : ℕ)
    {G : Finset ℕ} (safe : Disjoint G d.area) :
    Values G (low (loaded s n)).reg := by
  have rt : Avoid G (s.reg 0) :=
    arg.1.symm ▸ root_safe _ (Finset.disjoint_union_right.mp safe).2
  have x : Avoid G (s.reg 6) := by rw [arg.2.1];simp
  have y : Avoid G (s.reg 13) := by rw [arg.2.2];simp
  intro i
  fin_cases i <;> first
    | exact rt
    | exact x
    | exact y
    | exact nil_avoids _
    | exact scalar_avoids _ _

theorem guard_loaded (arg : Argument s d p) (rep : At (low s).heap d b)
    (links : ∀ i∈d.ids,Avoid ((low s).heap.keys \ d.area) (d.owner i)) :
    Guard ((low s).heap.keys \ d.area) (low (loaded s b.next)) :=
  At.guard (s:=low (loaded s b.next)) rep links (regs_loaded arg _ <|
    Finset.disjoint_left.mpr fun _ h => (Finset.mem_sdiff.mp h).2)

end DCH.Parametric.Outer.Catalog.TicketTree
