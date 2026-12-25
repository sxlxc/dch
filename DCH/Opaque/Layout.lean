module

public import DCH.Opaque.DSL
public import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-! Register and record layout of the opaque-address interpreter. -/
@[expose] public section
noncomputable section
namespace DCH.Opaque
open PointerMachine

abbrev Scratch := Fin 15
abbrev Metadata := Fin 6

/-- The virtual registers have separate value and pointer components.
The nine I/O ports are disjoint from both. Temporaries 0–3 hold the
endpoints of the two lists, 4–8 serve list operations, 9–12 handle
identifiers and counts, and 13–14 stage a word before assignment. -/
inductive Reg (R : Type)
  | val (r : R)
  | tag (r : R)
  | io (i : Fin 9)
  | tmp (i : Scratch)
  deriving DecidableEq, Fintype

/-- In addition to paired data fields, metadata fields 0–3 carry the
two sets of links, 4 the virtual identifier and 5 the reference count. -/
inductive Field (F : Type)
  | val (f : F)
  | tag (f : F)
  | «meta» (i : Metadata)
  deriving DecidableEq, Fintype

abbrev Phys (R F : Type) := Mem (Reg R) (Field F)
abbrev Code (R F : Type) := Block (Reg R) (Field F)

def get (p : Phys R F) (a : ℕ) (f : Field F) : Word :=
  ((p.heap.lookup a).getD (fun _ => .nil)) f

end DCH.Opaque
