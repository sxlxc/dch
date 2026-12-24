module

public import DCH.Hull.ChartSlotPatch
public import DCH.Machine.InterleavedHeap
public import DCH.Machine.StableFields
import Mathlib.Tactic

/-! Translate an allocation-only nine-field routine to the packed
six-field representation. The source registers are retained.
The two additional registers hold a temporary pointer and the head
of the private release list. No caller row is used for scratch space. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame FingerTree.Code.Flow
open scoped Classical

variable {R : ℕ}

abbrev Code (R : ℕ) := Routine R 9
abbrev Raw (R : ℕ) := PointerMachine.Store R 9
abbrev Host (R : ℕ) := PointerMachine.Store (R+2) 6
abbrev Index (R : ℕ) := Fin (R+2)
abbrev Field := Fin 9
abbrev Pos (P : Code R) := Fin P.labels × Fin 7
abbrev PC (P : Code R) := Fin (Fintype.card (Pos P))
abbrev Inst (P : Code R) := Instruction (Index R) (Fin 6) (PC P)
def pc (P : Code R) (i : Fin P.labels) (j : Fin 7) := Fintype.equivFin (Pos P) (i,j)
def entry (P : Code R) (i : Fin P.labels) := pc P i 0
def reg : Fin R → Index R := Fin.castAdd 2
def tmp : Index R := ⟨R,by omega⟩
def head : Index R := ⟨R+1,by omega⟩

def field (f : Field) : Fin 6 := ⟨if f.val < 4 then f.val else f.val-4,by split <;> omega⟩
def alloc (P : Code R) (i : Fin P.labels) (r : Fin R) (n : Fin P.labels) (j : Fin 7) : Inst P :=
  match j.val with
  | 0 => .alloc (reg r) (pc P i 1)
  | 1 => .write (reg r) 5 head (pc P i 2)
  | 2 => .copy (reg r) head (pc P i 3)
  | 3 => .alloc tmp (pc P i 4)
  | 4 => .write tmp 5 head (pc P i 5)
  | 5 => .copy tmp head (pc P i 6)
  | _ => .write (reg r) 4 tmp (entry P n)

def instr (P : Code R) (i : Fin P.labels) (j : Fin 7) : Inst P :=
  match P.code i with
  | .halt => .halt
  | .clear d n => .clear (reg d) (entry P n)
  | .constant x d n => .constant x (reg d) (entry P n)
  | .copy x d n => .copy (reg x) (reg d) (entry P n)
  | .arithmetic op x y d n => .arithmetic op (reg x) (reg y) (reg d) (entry P n)
  | .equal x y a b => .equal (reg x) (reg y) (entry P a) (entry P b)
  | .less x y a b => .less (reg x) (reg y) (entry P a) (entry P b)
  | .alloc r n => alloc P i r n j
  | .release .. => .halt
  | .read p f d n =>
    if f.val<4 then .read (reg p) (field f) (reg d) (entry P n)
    else if j=0 then .read (reg p) 4 tmp (pc P i 1)
    else .read tmp (field f) (reg d) (entry P n)
  | .write p f x n =>
    if f.val<4 then .write (reg p) (field f) (reg x) (entry P n)
    else if j=0 then .read (reg p) 4 tmp (pc P i 1)
    else .write tmp (field f) (reg x) (entry P n)

def program (P : Code R) : Routine (R+2) 6 :=
  ⟨_,entry P P.first,fun x => let y := (Fintype.equivFin (Pos P)).symm x;instr P y.1 y.2⟩

@[simp] theorem at_pc (P : Code R) (i : Fin P.labels) (j : Fin 7) :
    (program P).code (pc P i j)=instr P i j := by simp [program,pc]

@[simp] theorem apart (r : Fin R) : reg r ≠ tmp := by
  intro eq;have := congrArg Fin.val eq;change r.val=R at this;omega

@[simp] theorem head_ne (r : Fin R) : reg r ≠ head := by
  intro eq;have := congrArg Fin.val eq;change r.val=R+1 at this;omega

theorem reg_inj : Function.Injective (reg (R:=R)) := fun _ _ eq => Fin.ext (congrArg (fun x : Index R => x.val) eq)
abbrev Ports (x : Fin R → Word) (t : Host R) := ∀i,t.reg (reg i)=x i

theorem ports_put {x t} (ok : Ports (R:=R) x t) (r : Fin R) (v : Word) :
    Ports (Function.update x r v) (t.put (reg r) v) := by
  intro j;by_cases eq : j=r
  · simp [Store.put,eq]
  · simp [Store.put,Function.update_of_ne eq,Function.update_of_ne (reg_inj.ne eq),ok j]

abbrev Step (P : Code R) (i j : PC P) (s t : Host R) :=
  (program P).machine.step ((program P).state i s)=some ((program P).state j t)
abbrev Run (P : Code R) (i j : Fin P.labels) (s t : Host R) (n k : ℕ) :=
  Trace (program P).machine ((program P).state (entry P i) s)
    ((program P).state (entry P j) t) n k

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
