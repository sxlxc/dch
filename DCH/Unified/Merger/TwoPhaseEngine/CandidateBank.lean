module
public import DCH.Unified.Merger.TwoPhaseEngine.SourcePinned
public import DCH.Unified.Merger.TwoPhaseEngine.OrderedPatch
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

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : ReachableScan D r I J K G u b flip p xs f s}


open ColumnRay MergerBands Fusion
namespace Second

def loadPacked (b : Bool) : Machine :=
  .seq (port 27) (packAndFuse (!b)) ((loadCandidates (!b)).toRoutine (port 27))

/-- Preserve the entire candidate bank while window enumeration
advances its own copy of the head pointer to the end. -/
def stageCandidates (b : Bool) := Banks.feed (loadPacked b) walk (port 0) headReg

def scratch (regs : Fin R_win → Word) : Fin (R_win+R_tp) → Word :=
  (Banks.store regs (fun _ => .nil) ∅).reg

theorem scratch_set (regs : Fin R_win → Word) (w : Word) (h : Heap) :
    (Store.put (⟨scratch regs,h⟩ : WideState) headReg w) =
      Banks.store (Function.update regs (win 1) w) (fun _ => .nil) h := by
  apply congrArg (fun r => Store.mk r h)
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · by_cases e : j = win 1
    · subst j
      simp [headReg]
    have ne : Fin.castAdd R_tp j ≠ headReg := fun h =>
      e (Fin.ext (congrArg (fun i : Fin (R_win+R_tp) => i.val) h))
    simp [Function.update_of_ne ne,Banks.left_reg,e,scratch]
  have ne : Fin.natAdd R_win j ≠ headReg := by
    intro eq
    have val := congrArg Fin.val eq
    change R_win + j.val = (win 1).val at val
    omega
  rw [Function.update_of_ne ne]
  simp [scratch,Banks.store,Store.extend]

theorem stage_runs {a t : State} {wide : WideState} {regs : Fin R_win → Word}
    {k peak n cap : ℕ} (load : (packAndFuse (!b)).Runs a t k peak)
    (go : walk.Runs (Banks.store (Function.update regs (win 1) (t.reg (port 1)))
      (fun _ => .nil) t.heap) wide n cap) (eq : wide.heap = t.heap) :
    let input := Banks.store a.reg (scratch regs) a.heap
    let out := Banks.store (candidates (!b) t).reg wide.reg t.heap
    (stageCandidates b).Runs input out (k+19+n) (max peak cap) := by
  have first : (loadPacked b).Runs a (candidates (!b) t) (k+1+15) peak :=
    (Routine.seq_runs (port 27) load (loadCandidates_runs _ _)).mono le_rfl
      (max_le le_rfl load.output_size)
  have next : walk.Runs (Store.put (⟨scratch regs,(candidates (!b) t).heap⟩ : WideState)
      headReg ((candidates (!b) t).reg (port 0))) wide n cap := by
    rw [scratch_set]
    have cur : (candidates (!b) t).reg (port 0) = t.reg (port 1) := by
      simp only [candidates,Store.put,Function.update_of_ne (Fusion.separate _ _),Function.update_self]
    rw [cur];exact go
  have call := Banks.feed_runs _ _ first next
  rw [eq] at call
  exact call.mono (by omega) (max_le (le_max_left ..)
    (max_le (first.output_size.trans (le_max_left ..)) (le_max_right ..)))

end Second

end DCH.Unified.Merger.TwoPhaseEngine
