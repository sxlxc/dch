module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RepackOutput
import Mathlib.Tactic

/-! Two private registers retain the old neighbors throughout publication. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

variable {D : ℕ → Prop} {q p w : Word}


namespace Repack
variable {R : ℕ} (room : R_core ≤ R)

def save (l r : Loc) (i : Fin 2) : Word := if i = 0 then .ptr l.addr else .ptr r.addr
def work (R : ℕ) (i : Fin 2) : Fin (R+2) := Fin.natAdd R i
def place (i : Fin 16) : Fin (R+2) := Fin.castAdd 2 (peelPorts room i)

def load : Routine (R+2) 10 :=
  .seq (place room 8) (rRead (place room 0) 3 (work R 0))
    (rRead (place room 0) 1 (work R 1))

theorem load_runs (s : Store (R+2) 10) (ptr : s.reg (place room 0) = .ptr i)
    (lk : s.heap.lookup i = some row) (left : row 3 = .ptr l.addr) (right : row 1 = .ptr r.addr) :
    (load room).Runs s (s.base.extend (save l r)) 3 s.size := by
  have ne (j : Fin R) (k : Fin 2) : Fin.castAdd 2 j ≠ work R k := by
    intro e
    have := congrArg Fin.val e
    simp [work] at this
    omega
  have one := rRead_runs s _ 3 (work R 0) ptr lk
  let u := s.put (work R 0) (row 3)
  have zero : u.reg (place room 0) = .ptr i := by
    change Function.update s.reg (work R 0) (row 3) _ = _
    exact (Function.update_of_ne (ne (peelPorts room 0) 0) _ _).trans ptr
  have two := rRead_runs u _ 1 (work R 1) zero lk
  have eq : u.put (work R 1) (row 1) = s.base.extend (save l r) := by
    simp only [u,Store.put,Store.extend,Store.mk.injEq,Store.base,and_true]
    funext j
    refine Fin.addCases (fun v => ?_) (fun v => ?_) j
    · simp [Function.update_of_ne (ne v 0),Function.update_of_ne (ne v 1)]
    · fin_cases v <;> simp [save,work,left,right]
  rw [eq] at two
  exact (Routine.seq_runs (place room 8) one two).mono (by decide) (max_le le_rfl le_rfl)

def ports : Fin 16 ↪ Fin (R+2) :=
  ⟨fun i => if i = 2 then work R 0 else if i = 10 then work R 1 else place room i,by
    intro i j e
    have eq := congrArg Fin.val e
    simp only at eq
    unfold R_core at room
    split_ifs at eq <;> simp [work,place,peelPorts] at eq <;> apply Fin.ext <;> omega⟩

def restore := RegisterMap.program localCode (ports room)

theorem old_regs (y : Store R 10) (l r : Loc) :
    let a := RegisterMap.gather (ports room) (y.extend (save l r))
    a.reg 0 = y.reg (peelPorts room 0) ∧ a.reg 9 = y.reg (peelPorts room 9) ∧
      a.reg 2 = .ptr l.addr ∧ a.reg 10 = .ptr r.addr := by
  simp +decide [RegisterMap.gather,Store.extend,save,ports,work,place]

end Repack

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
