module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServiceObserver
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PortFields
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


open SavedPins

theorem tail_notes {r : Frame (3+N)} (q : Routed r y events div initial final s a elapsed work) :
    Repair.tailNotes (regs q ∘ Repair.serviceSlot) 0 = .ptr job.hi.addr ∧
    Repair.tailNotes (regs q ∘ Repair.serviceSlot) 1 = front job.right := by
  rw [notes_eq]
  exact ⟨q.flag_pivot true,q.afterReg⟩

variable {r : Frame (A M)} (q : Routed r y events div initial final s a elapsed work)

theorem pin_words :
    notes q ∘ Fin.castAdd 1024 = (r.reg ∘ shelf _) ∘ pinBank M := by
  funext i
  have lt : i.val < 3072 := i.isLt
  have bound : (Fin.natAdd (80+32) (Fin.castAdd 1024 i)).val < extraSpace M :=
    (Fin.natAdd (80+32) (Fin.castAdd 1024 i)).isLt.trans_le (Nat.le_add_right ..)
  have n (k : Fin 4096) (ge : 3072 ≤ k.val) : Fin.castAdd 1024 i ≠ k := by
    intro e
    have bad := congrArg Fin.val e
    change i.val = k.val at bad
    omega
  rw [Function.comp_apply,notes,ite_eq_right (n 3072 (by decide)),ite_eq_right (n 3073 (by decide)),
    ite_eq_right (n 3074 (by decide)),journal,dite_eq_left bound]
  let N := extraSpace M
  let j := later (3+N) (Fin.natAdd 3 (pinSpace M i))
  have outside (k : Fin 16) : Ends.lane (scratchWidth+(3+N)) k ≠ spareMap (area (3+N)) j := by
    intro e
    have bad := congrArg Fin.val ((spareMap _).injective e)
    change k.val = 16 + (scratchWidth + (3+(pinSpace M i).val)) at bad
    omega
  refine (RegisterMap.outside _ _ _ (kit_away _ j (later_free _ _))).trans ?_
  refine (RegisterMap.outside _ _ _ outside).trans ?_
  exact RegisterMap.outside _ _ _ (fun l => separate_sweep _ l j)

theorem saved_notes {r : Frame (A (3072+M))}
    (q : Routed r y events div initial final s a elapsed work)
    (entry : (observe chords M).saved job (r.reg ∘ shelf _)) :
    Repair.Stored job (regs q ∘ Repair.serviceSlot) := by
  rw [notes_eq,Repair.Stored,pin_words]
  exact (SavedPins.observed entry).2

theorem contact_words {r : Frame (A (3072+M))}
    (q : Routed r y events div initial final s a elapsed work) :
    Repair.moreNotes (notes q) = (((r.reg ∘ shelf _) ∘ oldBank M) ∘ captionBank M) := by
  funext i
  let k := Fin.natAdd 3200 (Fin.castAdd 832 i)
  have neq (j : Fin 4096) (lt : j.val < 3200) : k ≠ j := by
    intro h;have e := congrArg Fin.val h;change 3200 + i.val = j.val at e;omega
  have bound : (Fin.natAdd (80+32) k).val < extraSpace (3072+M) :=
    (Fin.natAdd (80+32) k).isLt.trans_le (Nat.le_add_right ..)
  change notes q k = _
  rw [notes,ite_eq_right (neq 3072 (by decide)),ite_eq_right (neq 3073 (by decide)),
    ite_eq_right (neq 3074 (by decide)),journal,dite_eq_left bound]
  let N := extraSpace (3072+M)
  let j := later (3+N) (Fin.natAdd 3 (journalEmbedding (3072+M) (Fin.natAdd (80+32) k)))
  have outside (n : Fin 16) : Ends.lane (scratchWidth+(3+N)) n ≠ spareMap (area (3+N)) j := by
    intro e
    have bad := congrArg Fin.val ((spareMap _).injective e)
    change n.val = 16 + (scratchWidth + (3 + ((80+32) + k.val))) at bad
    omega
  refine (RegisterMap.outside _ _ _ (kit_away _ j (later_free _ _))).trans ?_
  refine (RegisterMap.outside _ _ _ outside).trans ?_
  refine (RegisterMap.outside _ _ _ (fun l => separate_sweep _ l j)).trans ?_
  apply congrArg (r.reg ∘ shelf _)
  apply Fin.ext
  let A := R_win+R_tp
  let B := scratchWidth
  change A+(16+(B+(3+((80+32)+(3200+i.val))))) =
    if (captionBank M i).val < offset then (captionBank M i).val else (captionBank M i).val + 3072
  have val : (captionBank M i).val = A+(16+(B+(3+((80+32)+(128+i.val))))) := rfl
  rw [val];unfold offset;dsimp [A,B];split <;> omega

theorem stored_contacts {r : Frame (A (3072+M))}
    (q : Routed r y events div initial final s a elapsed work)
    (entry : (observe chords M).saved job (r.reg ∘ shelf _)) :
    Ticket.Captured job (Repair.moreNotes (regs q ∘ Repair.serviceSlot)) := by
  rw [notes_eq,contact_words]
  exact SavedPins.contacts entry

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
