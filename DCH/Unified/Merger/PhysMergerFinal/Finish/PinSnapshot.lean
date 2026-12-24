module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCompose
import Mathlib.Tactic

/-! Compose an existing observer with clean-up snapshots in a disjoint register bank. -/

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

set_option maxRecDepth 16384 in
def combine (old : Observer P save) (bank : Fin N ↪ Fin L) (regs : Fin reserve ↪ Fin L)
    (sep : ∀ i j, bank i ≠ regs j) : Observer P (save.trans bank) where
  time := old.time + 75000
  early {R} f :=
    .seq (Fin.castAdd R (Start.editArg 19))
      (isolate (bank.trans f) (old.early (.refl _)))
      (Observer.prepare (west.trans (regs.trans f)) earlyInput (Start.editArg 19) early)
  read {R} f :=
    .seq (Fin.castAdd R (Start.editArg 19))
      (isolate (bank.trans f) (old.read (.refl _)))
      (Observer.prepare (eastBank.trans (regs.trans f)) lateInput (Start.editArg 19) late)
  saved job r := old.saved job (r ∘ bank) ∧ Saved job (r ∘ regs)
  runs := by
    intro R f root I J K G u b flip p xs h g src out D k s st job ready edit built sp ptr front v
    let e := bank.trans f
    let a := regs.trans f
    obtain ⟨z,new,n,m,one,two,price,keep,recorded⟩ :=
      old.runs (.refl _) ready edit built sp ptr front (v ∘ e)
    obtain ⟨_,l,load,scan,first⟩ := early_of_input job sp ptr
    obtain ⟨_,r,setup,go,other⟩ := late_of_input front
    have events := recalled e a (fun i j eq => sep i j (f.injective eq)) v z new l r
    obtain ⟨before,done,prev,next⟩ := events
    let j := Fin.castAdd R (Start.editArg 19)
    have firstRun := Routine.seq_runs j (isolate_runs e v rfl one)
      (Observer.prepare_runs (west.trans a) (Start.editArg 19) load scan (words e v z))
    let t := words (west.trans a) (words e v z) l
    have secondRun := Routine.seq_runs j (isolate_runs e t before two)
      (Observer.prepare_runs (eastBank.trans a) (Start.editArg 19) setup go (words e t new))
    refine ⟨_,_,_,_,firstRun.mono le_rfl (max_le le_rfl le_rfl),
      secondRun.mono le_rfl (max_le le_rfl le_rfl),by simp only [firstCount,otherCount,wingWidth];omega,?_,?_,?_,?_⟩
    · intro i
      exact (congrFun done (save i)).trans (keep i)
    · change (old.saved job) (_ ∘ e)
      rw [done];exact recorded
    · change Early _ _ _ (_ ∘ a ∘ west)
      rw [prev];exact first
    change Captured _ _ (_ ∘ a ∘ eastBank) _ _
    rw [next];exact other

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
