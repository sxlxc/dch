module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinOldInput
import Mathlib.Tactic

/-! Reserve independent detector registers while running an existing front-stage observer. -/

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

open Overlay Historical PhysMergerStep
open CertRefine.Seed (Contains)
open DisjointCoreBack.Hull
open Start.Probe (TableWidth TableMem)
open TwoPhaseEngine.FrontWire (Source Load)
namespace PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

open RegisterMap (words inside outside)
variable {R N L : ℕ} {s : TableMem} {P : Invariant} {save : Fin 3 ↪ Fin N}

def isolate (e : Fin N ↪ Fin R) (p : Routine (TableWidth+N) 10) :=
  RegisterMap.program p (Observer.positions TableWidth e)

theorem isolate_runs (e : Fin N ↪ Fin R) (v : Fin R → Word) {a c : Fin N → Word}
    {p : Routine (TableWidth+N) 10} {n : ℕ}
    (eq : v ∘ e = a) (run : p.Runs (s.extend a) (s.extend c) n s.size) :
    (isolate e p).Runs (s.extend v) (s.extend (words e v c)) n s.size := by
  obtain rfl := eq
  have call := RegisterMap.runs _ (Observer.positions TableWidth e) (s.extend v).reg run
  rw [Observer.merge,Observer.merge] at call
  have same : words e v (v ∘ e) = v := by
    funext j
    by_cases h : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := h
      exact inside ..
    exact outside _ _ _ fun i eq => h ⟨i,eq⟩
  rwa [same] at call

def west : Fin (firstCount+16) ↪ Fin reserve := Fin.castAddEmb (otherCount+16)
def eastBank : Fin (otherCount+16) ↪ Fin reserve := Banks.right (firstCount+16) (otherCount+16)

theorem detached (i j) : west i ≠ eastBank j := by
  intro e
  have eq : i.val = (firstCount+16)+j.val := congrArg Fin.val e
  omega

structure Saved (job : Work root I J K G u b flip p xs h f src out) (reg : Fin reserve → Word) : Prop where
  first : Early job.x b job.a.pivot (reg ∘ west)
  other : Captured job.data b (reg ∘ eastBank) (List.finRange 24) (job.rows.map Prod.snd)

set_option maxRecDepth 16384 in
theorem recalled (bank : Fin N ↪ Fin R) (regs : Fin reserve ↪ Fin R)
    (sep : ∀ i j, bank i ≠ regs j) (v : Fin R → Word) (old new : Fin N → Word)
    (l : Slot firstCount) (r : Slot otherCount) :
    let t := words (west.trans regs) (words bank v old) l
    let y := words (eastBank.trans regs) (words bank t new) r
    t ∘ bank = old ∧ y ∘ bank = new ∧ y ∘ regs ∘ west = l ∧ y ∘ regs ∘ eastBank = r := by
  intro t y
  refine ⟨?_,?_,?_,?_⟩
  · funext i
    exact (outside _ _ _ (fun j => (sep i (west j)).symm)).trans (inside bank v old i)
  · funext i
    exact (outside _ _ _ (fun j => (sep i (eastBank j)).symm)).trans (inside bank t new i)
  · funext i
    change words (eastBank.trans regs) (words bank t new) r (regs (west i)) = l i
    exact (outside (eastBank.trans regs) (words bank t new) r (fun j eq => detached i j (regs.injective eq.symm))).trans
      ((outside bank t new (fun j => sep j (west i))).trans (inside (west.trans regs) (words bank v old) l i))
  funext i
  change words (eastBank.trans regs) (words bank t new) r ((eastBank.trans regs) i) = r i
  exact inside (eastBank.trans regs) (words bank t new) r i

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
