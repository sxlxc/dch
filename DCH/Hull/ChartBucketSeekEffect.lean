module

public import DCH.Parametric.NavigationArena
public import DCH.Machine.StableFields
import Mathlib.Tactic

/-! The historical endpoint search only allocates while it records
its return path. Prove this structurally, including the generated
predicate routines, without expanding the finite table of all modes. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek
open PointerMachine RecordFields
open Perturb.Sparse.Physical
open Perturb.Sparse.Physical.Template Workspace Dispatch
open IntervalTree.Sentinels.Symbolic.RecordKeys
open scoped Classical

variable {F R A N V P B : ℕ}

theorem skip (R F : ℕ) : Growing (Routine.skip R F) := by intro _;trivial

theorem assignment (a : Assignment R) (F : ℕ) : Growing (a.routine F) := by
  intro i
  simp only [Assignment.routine]
  split
  · cases a <;> trivial
  · trivial

theorem writes (r : Fin R) (F : ℕ) (xs : List (Assignment R)) :
    Growing (Assignment.sequence r F xs) := by
  induction xs with
  | nil => exact skip _ _
  | cons a xs ih => exact (assignment a F).seq ih _

theorem coefficients_safe (i : Fin N) (F : ℕ) (xs : List (Fin N)) : Growing (coefficients i F xs) := by
  induction xs with
  | nil => exact assignment _ _
  | cons j xs ih => exact ih.seq ((assignment _ _).branch (skip _ _) _) _

theorem candidate_safe (i : Fin N) (F : ℕ) : Growing (candidate i F) :=
  (skip _ _).branch ((writes _ _ _).branch ((skip _ _).branch (writes _ _ _) _) _) _

theorem select_safe (all : List (Fin N)) (F : ℕ) (xs : List (Fin N)) :
    Growing (select all F xs) := by
  induction xs with
  | nil => exact assignment _ _
  | cons j xs ih => exact ih.seq ((coefficients_safe _ _ _).seq (candidate_safe _ _) _) _

theorem signed (all : List (Fin N)) (F : ℕ) : Growing (signCode all F) :=
  (assignment _ _).seq ((select_safe _ _ _).seq
    ((assignment _ _).branch ((assignment _ _).branch (assignment _ _) _) _) _) _

theorem write_scalar (e : PointerMachine.Expr (Fin V)) (dst : Reg N) (C F : ℕ) :
    Growing (ScalarBank.write e dst C F) := (writes _ _ _).seq (assignment _ _) _

theorem populate (t : Table N V) (F : ℕ) (xs : List (Fin N)) : Growing (t.populate F xs) := by
  induction xs with
  | nil => exact skip _ _
  | cons j xs ih => exact ih.seq ((write_scalar _ _ _ _).seq (write_scalar _ _ _ _) _) _

theorem eval (t : Table N V) (F : ℕ) : Growing (t.routine F) :=
  (populate _ _ _).seq ((signed _ _).bank _) _

theorem code_safe (E : Form P) (b : Fin (arity P)→Binding A F) (h : E.file≤B) :
    Growing (code E b h) :=
  ((script_effect true _ _).seq ((eval _ _).bank _) _).map _

theorem collect_safe (g : Fin P→Form P) (binds : Fin (arity P)→Binding A F)
    (space : ∀i,(g i).file≤B) (xs : List (Fin P)) :
    Growing (collect g binds space xs) := by
  induction xs with
  | nil => exact skip _ _
  | cons j xs ih => exact ih.seq ((code_safe _ _ _).seq (assignment _ _) _) _

theorem composite_safe (g : Fin P→Form P) (last : Form P) (b : Fin (arity P)→Binding A F) :
    Growing (composite g last b) := (collect_safe _ _ _ _).seq (code_safe _ _ _) _

theorem search_safe (paths : Fin 6→Binding A F) (src : Fin A→Fin R) (x y : Fin R)
    (routines : Mode→Routine R F) (safe : ∀m,Growing (routines m)) (xs : List Mode) :
    Growing (search paths src x y routines xs) := by
  induction xs with
  | nil => exact skip _ _
  | cons j xs ih => exact (script_effect true _ _).seq ((assignment _ _).seq ((safe j).branch ih _) _) _

theorem compare_safe (tags : Fin 6→Binding A F) (paths : Mode→Fin (arity 8)→Binding A F) :
    Growing (IntervalTree.Sentinels.Symbolic.RecordKeys.Physical.Entry.routine tags paths) :=
  search_safe _ _ _ _ _ (fun _ => (composite_safe _ _ _).map _) _

theorem make_safe (dst : Fin 16) (src : Fin 4→Fin 16) : Growing (MakeRecord.make dst src) := by
  have safe : Growing (MakeRecord.alloc dst) := by
    intro i;simp only [MakeRecord.alloc];split <;> trivial
  exact safe.seq (script_effect true _ _) _

theorem page_safe : Growing PageSeekMachine.program := by
  have cmp : Growing PageKeyMachine.program := (script_effect true _ _).seq
    (((compare_safe _ _).bank _).seq (script_effect true _ _) _) _
  have step : Growing PageSeekMachine.descend := (script_effect true _ _).seq
    (((make_safe _ _).bank 16).seq (script_effect true _ _) _) _
  have body : Growing PageSeekMachine.body := cmp.seq (step.map _) _
  exact ((script_effect true _ _).map _).seq ((body.loop _ _).seq ((script_effect true _ _).map _) _) _

theorem grows : Growing HierarchySeekMachine.program := by
  have push : Growing HierarchySeekMachine.push := (script_effect true _ _).seq
    (((make_safe _ _).bank 16).seq (script_effect true _ _) _) _
  have body : Growing HierarchySeekMachine.body :=
    ((script_effect true _ _).map _).seq (page_safe.seq (push.map _) _) _
  exact ((script_effect true _ _).map _).seq (body.loop _ _) _

theorem allocates : ∀pc,AllocationPhase.allowed true (HierarchySeekMachine.program.code pc) := by
  intro i
  have safe := grows i
  cases h : HierarchySeekMachine.program.code i <;> simp_all [Allowed,AllocationPhase.allowed]

end DCH.Primal.Physical.ChartIndex.Buckets.Seek
