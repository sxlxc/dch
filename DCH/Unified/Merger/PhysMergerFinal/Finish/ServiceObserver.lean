module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServiceBank
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardWords
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RememberComplete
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
open CutUndo (tap)
open DisjointCoreWindow (R_win)
set_option maxRecDepth 16384

variable {M : ℕ} {P : Invariant}
  {chords : ∀ {x I K}, P.holds x I K → historical.holds x I K}


namespace SavedPins

def align {d : ℕ} {f g : Fin 3 ↪ Fin d} (e : f = g) (o : Observer P f) : Observer P g :=
  e ▸ o

theorem align_saved {d : ℕ} {f g : Fin 3 ↪ Fin d} (e : f = g) (o : Observer P f)
    (v : Fin d → Word) : (align e o).saved job v = o.saved job v := by
  cases e
  rfl

def observe (chords : ∀ {x I K}, P.holds x I K → historical.holds x I K) (M) :
    Observer P (carry (extraSpace (3072+M))) :=
  align (carry_eq M) (PinUndo.combine (rememberComplete chords M) (oldBank M) (pinBank _) (sep M))

theorem observed {v : Fin (bankDepth (3072+M)) → Word}
    (entry : (observe chords M).saved job v) :
    (rememberGuard chords (3072+M)).saved job v ∧ PinUndo.Saved job (v ∘ pinBank (3072+M)) := by
  unfold observe at entry
  rw [align_saved] at entry
  have same : (v ∘ oldBank M) ∘ tap (cutSpace M) = v ∘ tap (cutSpace (3072+M)) :=
    funext fun i => congrArg v (cuts M i)
  have arcs_ : (v ∘ oldBank M) ∘ arcBank M = v ∘ arcBank (3072+M) :=
    funext fun i => congrArg v (arcs M i)
  refine ⟨⟨⟨?_,?_⟩,?_⟩,entry.2⟩
  · rw [←same]
    exact entry.1.1.1.1
  · rw [←arcs_]
    exact entry.1.1.1.2
  rw [←same]
  exact entry.1.1.2

theorem contacts {v : Fin (bankDepth (3072+M)) → Word}
    (entry : (observe chords M).saved job v) :
    Ticket.Captured job ((v ∘ oldBank M) ∘ captionBank M) := by
  unfold observe at entry
  rw [align_saved] at entry
  exact entry.1.2

end SavedPins
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
