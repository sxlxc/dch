module
public import DCH.Unified.Merger.TwoPhaseEngine.SecondLoop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


namespace Second
open Fusion CertRefine DCH.Unified.JoinDelete
variable {S T : Finset Point} {D : Finset Shortcut} {tab : CandidateTable T}
    {x : Data} {side : Bool} {τ : Params} {f g h : Heap} {w : Word}
    {blocks : List (HeldSegment S D tab)} {s : State}


open MergerBands
def headReg := Fin.castAdd R_tp (win 1)
def sourceReg := Banks.right R_win R_tp (port 1)

def handoff (p : Machine) : WideCode := .seq headReg
  (RegisterMap.program p (Banks.right R_win R_tp))
  (.seq headReg (rCopy sourceReg headReg) walk)

theorem handoff_runs {p : Machine} {a t : State} {n k peak cap : ℕ}
    {regs : Fin R_win → Word} {out : WideState} (call : p.Runs a t k peak)
    (go : walk.Runs (Banks.store (Function.update regs (win 1) (t.reg (port 1))) t.reg t.heap)
      out n cap) :
    (handoff p).Runs (Banks.store regs a.reg a.heap) out (k+3+n) (max peak cap) := by
  let u := Banks.store regs t.reg t.heap
  have right := Banks.right_runs (a:=regs) call
  have eq : u.put headReg (u.reg sourceReg) =
      Banks.store (Function.update regs (win 1) (t.reg (port 1))) t.reg t.heap := by
    have val : u.reg sourceReg = t.reg (port 1) := Banks.right_reg ..
    rw [val]
    apply congrArg (fun r => Store.mk r t.heap)
    funext i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · by_cases e : j = win 1
      · subst j
        simp [headReg,←show Banks.store regs t.reg t.heap = u from rfl]
      have d : Fin.castAdd R_tp j ≠ headReg := fun h => e (Fin.ext (congrArg (fun i : Fin (R_win+R_tp) => i.val) h))
      simp [Function.update_of_ne d,Banks.left_reg,u,e]
    have d : Fin.natAdd R_win j ≠ headReg := by
      intro h
      have v := congrArg Fin.val h
      change R_win + j.val = (win 1).val at v
      omega
    rw [Function.update_of_ne d]
    simp [u,Banks.store,Store.extend]
  have copy := rCopy_runs u sourceReg headReg
  rw [eq] at copy
  have pair := Routine.seq_runs headReg right (Routine.seq_runs headReg copy go)
  exact pair.mono (by omega) (max_le (le_max_left ..)
    (max_le (call.output_size.trans (le_max_left ..)) (le_max_right ..)))

end Second

end DCH.Unified.Merger.TwoPhaseEngine
