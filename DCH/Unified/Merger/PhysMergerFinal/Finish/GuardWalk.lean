module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardRegister
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 5796
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
open CutUndo (tap)
variable {M : ℕ}

namespace GuardRegister
open Cursor

theorem hop_addr {v v' w w' : Loc} {east : Bool} (a : Hop h east v w)
    (b : Hop h east v' w') (ptr : v.addr = v'.addr) : w.addr = w'.addr := by
  let t : Store 6 10 := ⟨fun _ => .ptr v.addr,h⟩
  obtain ⟨z,eq,_,p,_⟩ := hopStep_exec (s:=t) rfl a
  obtain ⟨z',eq',_,p',_⟩ := hopStep_exec (s:=t) (congrArg Word.ptr ptr) b
  obtain rfl := Option.some.inj (eq.symm.trans eq')
  exact Word.ptr.inj (p.symm.trans p')

theorem walk_addr {v v' w w' : Loc} {east : Bool} {n : ℕ} (a : Walk h east n v w)
    (b : Walk h east n v' w') (ptr : v.addr = v'.addr) : w.addr = w'.addr := by
  induction a generalizing v' w' with
  | nil => cases b;exact ptr
  | cons step _ ih =>
    cases b with
    | cons step' tail => exact ih tail (hop_addr step step' ptr)

theorem run (job : Work root I J K G u b flip p xs h f src out) :
    ∃ r : Fin 6 → Word, outward.Runs ⟨args job,job.t.heap⟩ ⟨r,job.t.heap⟩ 579 job.t.size ∧
      ∀ {state : CursorMem} (a : Enclosed job state),
        r 1 = .ptr a.left.addr ∧ r 2 = .ptr a.right.addr := by
  obtain ⟨left,right,west,east,_⟩ := front_guard_walks_strict job.post
  have inc : Contains job.ext job.t.heap := fun _ _ lk =>
    (swapSplit job.post.split).read (TieBookWrapper.leftRead lk)
  obtain ⟨⟨r,g⟩,go,mem,_,l,d⟩ :=
    outward_runs (s:=⟨args job,job.t.heap⟩) rfl rfl (west.mono inc) (east.mono inc)
  change g = job.t.heap at mem
  subst g
  refine ⟨r,go,?_⟩
  intro state a
  exact ⟨l.trans (congrArg Word.ptr (walk_addr west a.westWalk rfl)),
    d.trans (congrArg Word.ptr (walk_addr east a.eastWalk rfl))⟩

end GuardRegister
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
