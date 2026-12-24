module
public import DCH.Unified.Merger.TwoPhaseEngine.PhaseOneEngine
public import DCH.Unified.Merger.TwoPhaseEngine.PhaseTwoEngine
public import DCH.Unified.Merger.TwoPhaseEngine.ThreadCleanup
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split)
open PerturbCmp Overlay MergerBands CertRefine ColumnRay
open scoped Classical


namespace EngineBanks

abbrev N := R_win+R_tp+R_tp
abbrev M := R_win+R_tp
abbrev Program := Routine (N+M) 10
abbrev Mem := Store (N+M) 10

/-- The reverse pass reuses the middle phase bank, leaving the opening
and the released patch registers outside its register map. -/
def route : Fin (R_tp+M) ↪ Fin (N+M) where
  toFun i := ⟨if i.val < R_tp then R_win+i.val else M+i.val,by
    have := i.isLt
    unfold N M at *
    split <;> omega⟩
  inj' := by
    intro i j e
    have eq := congrArg Fin.val e
    simp only at eq
    apply Fin.ext
    unfold M at eq
    split_ifs at eq <;> omega

def start (s : SweepState) (regs : Fin R_win → Word) : Mem :=
  Banks.store s.reg (Second.scratch regs) s.heap

variable {v : Opening.Mem} {y z : State} {regs : Fin R_win → Word}

theorem gather :
    RegisterMap.gather route (start (Mixed.state v y z) regs) =
      Refine.packed ⟨y.reg,z.heap⟩ (Second.scratch regs) := by
  apply (Store.mk.injEq ..).mpr
  refine ⟨?_,rfl⟩
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · have eq : route (Fin.castAdd M j) =
        Fin.castAdd M (Fin.castAdd R_tp (Banks.right R_win R_tp j)) := by
      apply Fin.ext
      change (if j.val < R_tp then R_win+j.val else M+j.val) = R_win+j.val
      rw [ite_eq_left j.isLt]
    simp [Function.comp_apply,eq,start,Mixed.state,
      Banks.left_reg,Banks.right_reg]
  have eq : route (Fin.natAdd R_tp j) = Banks.right N M j := by
    apply Fin.ext
    change (if R_tp+j.val < R_tp then R_win+(R_tp+j.val) else M+(R_tp+j.val)) = N+j.val
    rw [ite_eq_right (by omega)]
    unfold M N
    omega
  change (start (Mixed.state v y z) regs).reg (route (Fin.natAdd R_tp j)) =
    (Refine.packed _ _).reg (Banks.right R_tp M j)
  rw [eq]
  simp only [start,Refine.packed,Banks.right_reg]

end EngineBanks

end DCH.Unified.Merger.TwoPhaseEngine
