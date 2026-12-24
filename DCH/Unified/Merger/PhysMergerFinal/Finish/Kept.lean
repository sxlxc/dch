module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FrontWords
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Detect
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



namespace Block
open Start.Refinement (Whole pick_base)
open Start.Launch (table argReg Words)
open Mixed.Sweep (Wide)
abbrev bankSize := Whole + (R_tp+(R_win+R_tp))

def first (N : ℕ) : Fin Whole ↪ Fin (width (Reserve N)) :=
  (⟨Fin.castAdd Wide,fun _ _ e => Fin.castAdd_inj.mp e⟩ : Fin Whole ↪ Fin Slots).trans
    (entryMap (depth N))

theorem disjoint (N : ℕ) (i : Fin Whole) (j : Fin (R_tp+(R_win+R_tp))) :
    first N i ≠ sweepMap N j := by
  intro e
  have eq := congrArg Fin.val e
  change i.val = Whole + R_win + j.val at eq
  omega

def layout (N : ℕ) := Dock.pair (first N) (sweepMap N) (disjoint N)

def frontBank (i : Fin Whole) : Fin bankSize := Fin.castAdd (R_tp+(R_win+R_tp)) i
def postBank (i : Fin R_tp) : Fin bankSize := Fin.natAdd Whole (Refine.main i)
def old (i : Fin Entry.Width) := frontBank (wholeIx i)

@[simp] theorem left (N : ℕ) (i : Fin Whole) :
    layout N (frontBank i) = first N i := by simp [layout,Dock.pair,frontBank]

@[simp] theorem post (N : ℕ) (i : Fin R_tp) :
    layout N (postBank i) = sweepMap N (Refine.main i) := by
  simp [layout,Dock.pair,postBank]

theorem free (N : ℕ) (i : Fin bankSize) (j : Fin N) : layout N i ≠ spareMap N j := by
  refine Fin.addCases (fun k => ?_) (fun k => ?_) i
  · intro e
    change layout N (frontBank k) = _ at e
    rw [left] at e
    have eq := congrArg Fin.val e
    change k.val = Start.Probe.TableWidth + (WireToBack.WireToBackWidth +
      (Slots + (R_win + R_tp + j.val))) at eq
    unfold Slots at eq
    omega
  simpa [layout,Dock.pair] using separate_sweep N k j

def ix (i : Fin Probe.TableWidth) := frontBank
  (Fin.castAdd Probe.Count (Fin.castAdd R_tp (Fin.castAdd R_tp
    (Fin.castAdd Words (Fin.castAdd R_tp (argReg i))))))

def snapshot (r : Fin bankSize → Word) : Fin Probe.TableWidth → Word := r ∘ ix

structure Saved (job : Work root I J K G u b flip p xs h f src out)
    (y : DisjointCoreTwoPhase.State) (r : Fin bankSize → Word) : Prop where
  words : r ∘ old = job.t.reg
  pivot : ∀ i, r (ix (Tip.coord i)) = oldFields job.a.pivot i
  post : r ∘ postBank = y.reg

theorem read {r : Finish.State (Reserve N)}
    (start : First a (middle r) elapsed τ) (y : DisjointCoreTwoPhase.State)
    (v : Refine.Scratch) : Saved job y ((returnFrom r y v).reg ∘ layout N) := by
  have stable (i : Fin Whole) :
      (returnFrom r y v).reg (layout N (frontBank i)) = r.reg (first N i) := by
    rw [left]
    exact RegisterMap.outside _ _ _ (fun j => (disjoint N i j).symm)
  refine ⟨?_,?_,?_⟩
  · funext i
    exact (stable (wholeIx i)).trans (old_words start i)
  · intro i
    obtain ⟨_,_,res,_⟩ := start.prepared.result
    let j : Fin Whole := Fin.castAdd Probe.Count (Fin.castAdd R_tp (Fin.castAdd R_tp
      (Fin.castAdd Words (Fin.castAdd R_tp (argReg (Tip.coord i))))))
    refine (stable j).trans ?_
    have h := congrFun start.ordered.board_eq j
    change (middle r).reg (Refinement.pick (Fin.castAdd R_tp j)) =
      (Refinement.finish ..).reg j at h
    rw [pick_base] at h
    refine h.trans ?_
    simp only [Refinement.finish,j,Banks.store,Store.extend,Fin.addCases_left]
    change (table start.r).base.base.base.reg (Banks.right (CursorWidth+1) 3 i) = _
    rw [res.book.recordEq,record]
    exact Banks.right_reg ..
  funext i
  simp only [Function.comp_apply,post]
  exact (RegisterMap.inside ..).trans (Banks.left_reg ..)

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
