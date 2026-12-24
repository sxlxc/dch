module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ServicePair
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RememberBoth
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

abbrev bankDepth (M : ℕ) := depth (area (A M))

namespace SavedPins

def offset := (R_win+R_tp)+(16+(scratchWidth+(3+(80+32))))

def oldBank (M : ℕ) : Fin (bankDepth M) ↪ Fin (bankDepth (3072+M)) where
  toFun i := ⟨if i.val < offset then i.val else i.val + 3072,by
    have bound := i.isLt
    unfold bankDepth depth area A extraSpace accessSize at bound ⊢
    split <;> omega⟩
  inj' := by
    intro i j e
    have h := congrArg Fin.val e
    simp only at h
    apply Fin.ext
    split_ifs at h <;> omega

def pinSpace (M : ℕ) : Fin PinUndo.reserve ↪ Fin (extraSpace M) :=
  ((Fin.castAddEmb 1024 (n:=3072)).trans (Banks.right (80+32) _)).trans (journalEmbedding M)

def pinBank (M : ℕ) : Fin PinUndo.reserve ↪ Fin (bankDepth M) :=
  ((pinSpace M).trans (Banks.right 3 _)).trans
    (Function.Embedding.trans ((Banks.right scratchWidth _).trans (Banks.right 16 _))
      (Banks.right (R_win+R_tp) _))

theorem fixed (M) {i : Fin (bankDepth M)} (lt : i.val < offset) : (oldBank M i).val = i.val :=
  ite_eq_left lt

theorem sep (M) (i : Fin (bankDepth M)) (j : Fin PinUndo.reserve) :
    oldBank M i ≠ pinBank (3072+M) j := by
  intro e
  have h := congrArg Fin.val e
  change (if i.val < offset then i.val else i.val+3072) =
    (R_win+R_tp)+(16+(scratchWidth+(3+((80+32)+j.val)))) at h
  have : j.val < 3072 := j.isLt
  unfold offset at h
  split at h <;> omega

theorem carry_eq (M) : (carry (extraSpace M)).trans (oldBank M) = carry (extraSpace (3072+M)) := by
  ext i
  exact fixed M (i:=carry (extraSpace M) i) (by
    change (R_win+R_tp)+(16+(scratchWidth+i.val)) < offset
    unfold offset
    omega)

theorem cuts (M) (i) :
    oldBank M (tap (cutSpace M) i) = tap (cutSpace (3072+M)) i := by
  apply Fin.ext
  exact fixed M (i:=tap (cutSpace M) i) (by
    change (R_win+R_tp)+(16+(scratchWidth+(3+i.val))) < offset
    unfold offset
    omega)

theorem arcs (M) (i) : oldBank M (arcBank M i) = arcBank (3072+M) i := by
  apply Fin.ext
  exact fixed M (i:=arcBank M i) (by
    change (R_win+R_tp)+(16+(scratchWidth+(3+(80+i.val)))) < offset
    unfold offset
    omega)

end SavedPins
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
