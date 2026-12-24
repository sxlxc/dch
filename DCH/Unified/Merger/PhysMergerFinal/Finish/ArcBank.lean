module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SavedLog
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Capture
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
set_option maxRecDepth 4096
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

def captureSpace (M : ℕ) : Fin 32 ↪ Fin (extraSpace M) :=
  (Banks.right 80 32).trans (logEmbedding M)

def arcBank (M : ℕ) : Fin 32 ↪ Fin (depth (area (A M))) :=
  ((captureSpace M).trans (Banks.right 3 _)).trans
    (Function.Embedding.trans ((Banks.right scratchWidth _).trans (Banks.right 16 _))
      (Banks.right (R_win+R_tp) _))

theorem arcs_clear (i : Fin 32) (j : Fin 3) :
    arcBank M i ≠ carry (extraSpace M) j := by
  intro eq
  have bad := congrArg Fin.val eq
  change R_win+R_tp + (16 + (scratchWidth + (3+(captureSpace M i).val))) =
    R_win+R_tp + (16 + (scratchWidth + j.val)) at bad
  omega

theorem logs_clear (i : Fin 80) (j : Fin 32) :
    tap (cutSpace M) i ≠ arcBank M j := by
  intro eq
  have bad := congrArg Fin.val eq
  change R_win+R_tp + (16 + (scratchWidth + (3+i.val))) =
    R_win+R_tp + (16 + (scratchWidth + (3+(80+j.val)))) at bad
  omega

def arcFeed : Fin 32 → Source TableWidth := fun _ => .copy (Start.editArg 0)

theorem sample {s : TableMem} (sp : Split s.heap h f)
    (ptr : s.reg (Start.editArg 0) = .ptr (u p))
    (job : Work root I J K G u b flip p xs h f src out) :
    ∃ r, Cost.capture.Runs ⟨fun _ => s.reg (Start.editArg 0),s.heap⟩ ⟨r,s.heap⟩ 200 s.size ∧
      Cost.Recorded r job.x job.lo job.a.pivot job.hi := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,live,ov⟩ := post.input
  let entry : Store 32 10 := ⟨fun _ => s.reg (Start.editArg 0),s.heap⟩
  obtain ⟨⟨r,g⟩,go,hp,recorded⟩ := Cost.capture_runs (s:=entry) live ov post.logical post.near sp
    (by rw [post.pivot];exact ptr)
  change g = s.heap at hp
  subst g
  exact ⟨r,go,recorded⟩

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
