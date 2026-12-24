module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServiceBank
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.CaptureMore
import Mathlib.Tactic

/-! Reserve a second owner snapshot in the final service bank for the surviving dividers. -/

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


def Repair.moreNotes (v : Repair.Notes) : Fin 64 → Word :=
  fun i => v (Fin.natAdd 3200 (Fin.castAdd 832 i))

namespace Block
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
open CutUndo (tap)
variable {M : ℕ}


def captionSpace (M : ℕ) : Fin 64 ↪ Fin (extraSpace M) :=
  (((Fin.castAddEmb 3904).trans (Banks.right 128 _)).trans (Banks.right (80+32) _)).trans
    (journalEmbedding M)

def captionBank (M : ℕ) : Fin 64 ↪ Fin (bankDepth M) :=
  ((captionSpace M).trans (Banks.right 3 _)).trans
    (Function.Embedding.trans ((Banks.right scratchWidth _).trans (Banks.right 16 _))
      (Banks.right (R_win+R_tp) _))

theorem captions_clear (i : Fin 64) (j : Fin 3) :
    captionBank M i ≠ carry (extraSpace M) j := by
  intro eq
  have bad := congrArg Fin.val eq
  change R_win+R_tp + (16 + (scratchWidth + (3+(captionSpace M i).val))) =
    R_win+R_tp + (16 + (scratchWidth + j.val)) at bad
  omega

theorem caption_cut (i : Fin 80) (j : Fin 64) :
    tap (cutSpace M) i ≠ captionBank M j := by
  intro eq
  have bad := congrArg Fin.val eq
  change R_win+R_tp + (16 + (scratchWidth + (3+i.val))) =
    R_win+R_tp + (16 + (scratchWidth + (3+((80+32)+(128+j.val))))) at bad
  omega

theorem caption_arc (i : Fin 32) (j : Fin 64) :
    arcBank M i ≠ captionBank M j := by
  intro eq
  have bad := congrArg Fin.val eq
  change R_win+R_tp + (16 + (scratchWidth + (3+(80+i.val)))) =
    R_win+R_tp + (16 + (scratchWidth + (3+((80+32)+(128+j.val))))) at bad
  omega

def captionFeed : Fin 64 → Source TableWidth := fun _ => .copy (Start.editArg 0)

theorem sample_caption {s : TableMem} (sp : Split s.heap h f)
    (ptr : s.reg (Start.editArg 0) = .ptr (u p))
    (job : Work root I J K G u b flip p xs h f src out) :
    ∃ r, Ticket.captureMore.Runs ⟨fun _ => s.reg (Start.editArg 0),s.heap⟩ ⟨r,s.heap⟩ 500 s.size ∧
      Ticket.Captured job r := by
  obtain ⟨_,_,post⟩ := job.post.slab
  let entry : Store 64 10 := ⟨fun _ => s.reg (Start.editArg 0),s.heap⟩
  obtain ⟨⟨r,g⟩,go,hp,recorded⟩ := Ticket.captureMore_runs (m:=entry) (w:=job) sp
    (by rw [post.pivot];exact ptr)
  change g = s.heap at hp
  subst g
  exact ⟨r,go,recorded⟩

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
