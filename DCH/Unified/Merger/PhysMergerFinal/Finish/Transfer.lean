module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordPlan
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
namespace Block
open BackPrep (Source storeReg)
open RegisterMap (gather store)
open WireToBack (WireToBackWidth)
variable {m n k : ℕ} (l : Fin m ↪ Fin k) (u : Fin n ↪ Fin k)
  (sep : ∀ i j, l i ≠ u j)

theorem union_read (reg : Fin k → Word) :
    reg ∘ Dock.pair l u sep = storeReg (reg ∘ l) (reg ∘ u) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Function.comp_apply,leftPart]
    exact (Banks.left_reg (reg ∘ l) (reg ∘ u) ∅ j).symm
  rw [Function.comp_apply,rightPart]
  exact (Banks.right_reg (reg ∘ l) (reg ∘ u) ∅ j).symm

theorem read_store (old : Fin k → Word) (t : Store n 10) :
    (store u old t).reg ∘ Dock.pair l u sep = storeReg (old ∘ l) t.reg := by
  rw [union_read]
  have retain : (store u old t).reg ∘ l = old ∘ l :=
    funext fun i => RegisterMap.outside u old t.reg (fun j => (sep i j).symm)
  have saved : (store u old t).reg ∘ u = t.reg :=
    funext fun i => RegisterMap.inside ..
  rw [retain,saved]

def copyBuffer (d : Fin m ↪ Fin k) (ld : ∀ i j, l i ≠ d j) (nil : Fin m) :=
  Dock.fill l d ld nil Source.copy

theorem copyBuffer_runs (d : Fin m ↪ Fin k) (ld : ∀ i j, l i ≠ d j) (nil : Fin m)
    (s : Store k 10) (empty : s.reg (l nil) = .nil) :
    (copyBuffer l d ld nil).Runs s (store d s.reg (gather l s)) (Dock.cost nil Source.copy) s.size :=
  Dock.fill_runs l d ld nil Source.copy s empty

def transfer (d : Fin n ↪ Fin k) (ud : ∀ i j, u i ≠ d j)
    (nil : Fin m) (z : Fin n) (args : Fin n → Source m) :=
  Routine.seq (l nil) (Dock.fill l u sep nil args) (copyBuffer u d ud z)

def transferCost (nil : Fin m) (z : Fin n) (args : Fin n → Source m) :=
  Dock.cost nil args + 1 + Dock.cost z Source.copy

theorem transfer_runs (d : Fin n ↪ Fin k) (ud : ∀ i j, u i ≠ d j)
    (nil : Fin m) (z : Fin n) (args : Fin n → Source m) (s : Store k 10)
    (empty : s.reg (l nil) = .nil) (zero : Dock.data args (s.reg ∘ l) z = .nil) :
    ∃ t, (transfer l u sep d ud nil z args).Runs s t (transferCost nil z args) s.size ∧
      (gather d t) = ⟨Dock.data args (s.reg ∘ l),s.heap⟩ := by
  let tmp : Store n 10 := ⟨Dock.data args (s.reg ∘ l),s.heap⟩
  have go := Dock.fill_runs l u sep nil args s empty
  have again := copyBuffer_runs u d ud z (store u s.reg tmp) ((RegisterMap.inside ..).trans zero)
  refine ⟨_,(Routine.seq_runs (l nil) go again).mono le_rfl (max_le le_rfl le_rfl),?_⟩
  rw [RegisterMap.gather_store,RegisterMap.gather_store]

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
