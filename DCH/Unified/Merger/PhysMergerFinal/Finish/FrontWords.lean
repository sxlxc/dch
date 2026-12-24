module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FeedScan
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


open Start.Refinement (Whole pick_base)
open Start.Launch (table argReg Words)
open Mixed.Sweep (Wide)

def recallIx (i : Fin Entry.Width) := Fin.castAdd 3
  (Fin.castAdd 1 (Fin.castAdd 6 (Fin.castAdd FrontWire.N i)))

def reportIx (i : Fin Entry.Width) :=
  Fin.castAdd Words (Fin.castAdd R_tp
    (argReg (Fin.castAdd Probe.Count (Fin.castAdd R_tp (Fin.castAdd 1 (recallIx i))))))

def wholeIx (i : Fin Entry.Width) : Fin Whole :=
  Fin.castAdd Probe.Count (Fin.castAdd R_tp (Fin.castAdd R_tp (reportIx i)))

def firstMap (N : ℕ) : Fin Entry.Width ↪ Fin (width (Reserve N)) where
  toFun i := entryMap (depth N) (Fin.castAdd Wide (wholeIx i))
  inj' := by
    intro i j h
    have e := congrArg Fin.val h
    exact Fin.ext e

theorem record_words (first : First a target elapsed τ) (i : Fin Entry.Width) :
    first.r.reg (reportIx i) = job.t.reg i := by
  obtain ⟨_,_,res,_⟩ := first.prepared.result
  change (table first.r).base.base.base.reg (recallIx i) = _
  rw [res.book.recordEq]
  unfold record recallIx
  simp only [Store.extend,Fin.addCases_left]
  change mid.base.reg (Fin.castAdd FrontWire.N i) = _
  rw [a.writes.keep]
  refine (congrFun (congrArg Store.reg job.output) _).trans ?_
  exact Banks.left_reg ..

theorem old_words {r : Finish.State (Reserve N)} (first : First a (middle r) elapsed τ)
    (i : Fin Entry.Width) : r.reg (firstMap N i) = job.t.reg i := by
  have h := congrFun first.ordered.board_eq (wholeIx i)
  change (middle r).reg (Refinement.pick (Fin.castAdd R_tp (wholeIx i))) =
    (Refinement.finish ..).reg (wholeIx i) at h
  rw [pick_base] at h
  refine h.trans (Eq.trans ?_ (record_words first i))
  simp only [Refinement.finish,wholeIx,Banks.store,Store.extend,Fin.addCases_left]

theorem separate_first (N : ℕ) (i : Fin Entry.Width) (j : Fin (R_tp+(R_win+R_tp))) :
    sweepMap N j ≠ firstMap N i := by
  intro e
  have eq := congrArg Fin.val e
  change Whole + R_win + j.val = (wholeIx i).val at eq
  omega

theorem first_spare (N : ℕ) (i : Fin Entry.Width) (j : Fin N) :
    spareMap N j ≠ firstMap N i := by
  intro e
  have eq := congrArg Fin.val e
  change Start.Probe.TableWidth + (WireToBack.WireToBackWidth + (Slots + (R_win + R_tp + j.val))) =
    (wholeIx i).val at eq
  unfold Slots at eq
  omega

theorem after_scan {r : Finish.State (Reserve (16+N))}
    (first : First a (middle r) elapsed τ) (y : DisjointCoreTwoPhase.State)
    (v : Refine.Scratch) (g : Fin 3 → List ℕ) :
    (Ends.updated r y v g).reg ∘ firstMap _ = job.t.reg := by
  funext i
  exact (RegisterMap.outside _ _ _ (fun j => first_spare _ i (Fin.castAdd N j))).trans
    ((RegisterMap.outside _ _ _ (separate_first _ i)).trans (old_words first i))

end DCH.Unified.Merger.PhysMergerFinal.Finish
