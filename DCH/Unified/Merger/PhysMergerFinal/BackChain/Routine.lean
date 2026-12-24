module
public import DCH.Unified.Merger.PhysMergerFinal.BackChain.Registers
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackChain
open PointerMachine DisjointCore DisjointCoreBack MergerBands SpineBack
open RenewPrep (PrepWidth WorkWidth prepareRenew)
open TieBookWrapper (Heap)
set_option maxRecDepth 2048

def backHalfRoutine (flip : Bool) : Routine BackChainWidth 10 :=
  .seq ⟨0, by have := room; omega⟩
    (.seq ⟨0, by have := room; omega⟩ (RegisterMap.program (prepareRenew 6 false) (prepPorts false))
      (RegisterMap.program (prepareRenew 7 true) (prepPorts true)))
    (RegisterMap.program (BackPrep.Legacy.loadThenBackRoutine flip) loadPorts)

def backHalfStore (l r : Store WorkWidth 10) (src : Fin BackPrep.BackPrepWidth → Word)
    (dst : Fin R_spine_back → Word) : Store BackChainWidth 10 :=
  Banks.store dst (Banks.store src (Banks.store l.reg r.reg l.heap).reg l.heap).reg l.heap

theorem initial_work (l r : Store WorkWidth 10) (src : Fin BackPrep.BackPrepWidth → Word)
    (dst : Fin R_spine_back → Word) (b : Bool) (i : Fin WorkWidth) :
    (backHalfStore l r src dst).reg (workPorts b i) = (if b then r else l).reg i := by
  cases b
  · change (Banks.store dst _ l.heap).reg
      (Banks.right R_spine_back _ (Banks.right BackPrep.BackPrepWidth _ (Fin.castAdd WorkWidth i))) = _
    rw [Banks.right_reg, Banks.right_reg, Banks.left_reg]
    rfl
  · change (Banks.store dst _ l.heap).reg
      (Banks.right R_spine_back _ (Banks.right BackPrep.BackPrepWidth _ (Banks.right WorkWidth _ i))) = _
    rw [Banks.right_reg, Banks.right_reg, Banks.right_reg]
    rfl

theorem initial_source (l r : Store WorkWidth 10) (src : Fin BackPrep.BackPrepWidth → Word)
    (dst : Fin R_spine_back → Word) (i : Fin BackPrep.BackPrepWidth) :
    (backHalfStore l r src dst).reg (sourcePorts i) = src i := by
  unfold backHalfStore sourcePorts
  change (Banks.store dst _ l.heap).reg (Banks.right R_spine_back _ (Fin.castAdd _ i)) = src i
  rw [Banks.right_reg, Banks.left_reg]

theorem initial_spine (l r : Store WorkWidth 10) (src : Fin BackPrep.BackPrepWidth → Word)
    (dst : Fin R_spine_back → Word) (i : Fin R_spine_back) :
    (backHalfStore l r src dst).reg (spinePorts i) = dst i := Banks.left_reg ..

/-- Embed the producer bank and its slab destination. A slot outside the
embedding keeps its previous word. -/
theorem prep_outside {b : Bool} {s : Store BackChainWidth 10} {t : Store PrepWidth 10}
    {i : Fin BackChainWidth} (work : ∀ j, workPorts b j ≠ i) (slab : ∀ j, slabPorts b j ≠ i) :
    (RegisterMap.store (prepPorts b) s.reg t).reg i = s.reg i := by
  apply RegisterMap.outside
  intro j
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [prep_work]; exact work j
  · change prepPorts b (RenewPrep.outputPort j) ≠ i
    rw [prep_slab]; exact slab j

theorem gather_prep {b : Bool} {s : Store BackChainWidth 10} (a : Fin WorkWidth → Word)
    (work : ∀ i, s.reg (workPorts b i) = a i) (empty : ∀ i, s.reg (slabPorts b i) = .nil) :
    RegisterMap.gather (prepPorts b) s = Banks.store a (fun _ => .nil) s.heap := by
  apply congrArg (fun reg => Store.mk reg s.heap)
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · change s.reg (prepPorts b (Fin.castAdd Slab.Width i)) = _
    rw [prep_work, Fin.addCases_left, work]
  · change s.reg (prepPorts b (RenewPrep.outputPort i)) = _
    rw [prep_slab, Fin.addCases_right, empty]

theorem gather_load {s : Store BackChainWidth 10} (a : Fin BackPrep.BackPrepWidth → Word)
    (b : Fin R_spine_back → Word) (src : ∀ i, s.reg (sourcePorts i) = a i)
    (dst : ∀ i, s.reg (spinePorts i) = b i) :
    RegisterMap.gather loadPorts s = Banks.store a b s.heap := by
  apply congrArg (fun reg => Store.mk reg s.heap)
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · change s.reg (loadPorts (Fin.castAdd R_spine_back i)) = _
    rw [load_source, Fin.addCases_left, src]
  · change s.reg (loadPorts (BackPrep.backPorts i)) = _
    rw [load_back, Fin.addCases_right, dst]

theorem embed_runs {m n : ℕ} (ι : Fin m ↪ Fin n) {P : Routine m 10}
    {s : Store n 10} {u t : Store m 10} {work peak : ℕ}
    (input : RegisterMap.gather ι s = u) (run : P.Runs u t work peak) :
    (RegisterMap.program P ι).Runs s (RegisterMap.store ι s.reg t) work peak := by
  rw [← input] at run
  simpa only [RegisterMap.store_gather] using RegisterMap.runs P ι s.reg run

end DCH.Unified.Merger.PhysMergerFinal.BackChain
