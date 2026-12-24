module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.BankRoutes
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine DisjointCore DisjointCoreBack DisjointCoreWindow SpineBack MergerBands
open TieBookWrapper (Heap Mem)
variable (p : Plan) (w : Window) (s : ArchivePath.State)
  (west : FreshSites p.west) (east : FreshSites p.east)

open GuardWindow in
private theorem bridgeRoute_spec (d : Fin BridgeWidth → Word) :
    routed bridgeRoute (sourcePorts p w s west east) d = (repairArgs p.start p.jobs).reg := by
  funext i
  refine Fin.addCases (m := QueueWidth) (n := 18) ?_ ?_ i
  · intro j
    simp only [routed,bridgeRoute,Fin.addCases_left,Function.comp_apply,Option.map_some,Option.getD_some,
      repairArgs,Banks.left_reg,queueArgs]
    refine Fin.addCases (m := SearchWidth) (n := 16) ?_ ?_ j
    · intro k
      simp only [queueRoute,Fin.addCases_left,Banks.left_reg,searchArgs]
      refine Fin.addCases (m := 16) (n := Queue.R) ?_ ?_ k
      · intro l
        simp only [searchRoute,Fin.addCases_left,Function.comp_apply,Source.value,Banks.left_reg]
        exact congrFun (sourceQueue p w s west east) l
      · intro l
        simp only [searchRoute,Fin.addCases_right,Source.value,rightReg]
    · intro k
      simp only [queueRoute,Fin.addCases_right,Function.comp_apply,Source.value,rightReg]
      exact congrFun (sourceQueue p w s west east) k
  · intro j
    simp only [routed,bridgeRoute,Fin.addCases_right,Function.comp_apply,Option.map_some,Option.getD_some,
      repairArgs,rightReg,DisjointCoreBack.ownerArgs,jobRoute]
    by_cases e : j = 16
    · subst j
      simp only [ite_true,Source.value]
      exact congrFun (sourceHull p w s west east) (4 : Fin HullWidth)
    · simp [e,Source.value]
private theorem routed_map {m n k : ℕ} (q : Fin k → Option (Source m))
    (f : Fin m → Fin n) (r : Fin n → Word) (d : Fin k → Word) (i : Fin k) :
    routed (fun j => (q j).map (Source.map f)) r d i = routed q (r ∘ f) d i := by
  cases h : q i <;> simp [routed,h]
def storeReg {m n : ℕ} (a : Fin m → Word) (b : Fin n → Word) :=
  (Banks.store a b (∅ : Heap)).reg
/-- Core and renewal registers are caller-owned. Every other destination can
contain arbitrary words before loading. -/
def backBank (regs : Fin R_core → Word) (bridge : Fin BridgeWidth → Word)
    (renew : Fin CutWidth → Word) (sites : Fin 64 → Word) (hull : Fin 32 → Word)
    (window : Fin R_refresh → Word) : Fin R_spine_back → Word :=
  storeReg (m := R_back) (n := R_refresh)
    (storeReg (m := R_core) (n := Total) regs (storeReg (storeReg (storeReg bridge renew) sites) hull)) window
private theorem machineRoute_spec (b : Fin BridgeWidth → Word) (wl er : Fin 32 → Word)
    (h : Fin 32 → Word) :
    let i := Banks.store b (renewArgs p.left p.right) (∅ : Heap)
    let a := Banks.store i.reg (siteBank wl er) (∅ : Heap)
    let m := Banks.store a.reg h (∅ : Heap)
    routed machineRoute (sourcePorts p w s west east) m.reg = p.machine.reg := by
  funext k
  refine Fin.addCases (m := StageWidth) (n := 32) ?_ ?_ k
  · intro l
    simp only [routed,machineRoute,Fin.addCases_left,Banks.left_reg,Plan.machine,Plan.args]
    refine Fin.addCases (m := BridgeWidth+CutWidth) (n := 64) ?_ ?_ l
    · intro m
      simp only [stageRoute,Fin.addCases_left,Banks.left_reg,Plan.initialize]
      refine Fin.addCases (m := BridgeWidth) (n := CutWidth) ?_ ?_ m
      · intro n
        simp only [initRoute,Fin.addCases_left,Banks.left_reg]
        exact congrFun (bridgeRoute_spec p w s west east b) n
      · intro n
        simp only [initRoute,Fin.addCases_right,Option.map_none,Option.getD_none,rightReg]
    · intro m
      simp only [stageRoute,Fin.addCases_right,rightReg]
      change routed (fun j => (siteRoute j).map (Source.map siteSource))
        (sourcePorts p w s west east) (siteBank wl er) m = _
      rw [routed_map,sourceSites,siteRoute_spec]
  · intro l
    simp only [routed,machineRoute,Fin.addCases_right,rightReg,Plan.machine]
    change routed (fun j => (hullRoute j).map (Source.map hullSource))
      (sourcePorts p w s west east) h l = _
    rw [routed_map,sourceHull,hullRoute_spec]
set_option maxRecDepth 2048 in
theorem backRoute_spec (saved : WindowSaved w s) (regs : Fin R_core → Word)
    (b : Fin BridgeWidth → Word) (wl er : Fin 32 → Word) (h : Fin 32 → Word) (v : Fin R_refresh → Word) :
    routed backRoute (sourcePorts p w s west east)
      (backBank regs b (renewArgs p.left p.right) (siteBank wl er) h v) =
      (Banks.store (p.input regs).reg (Selective.fromSaved w s) p.start.heap).reg := by
  funext i
  refine Fin.addCases (m := R_back) (n := R_refresh) ?_ ?_ i
  · intro j
    unfold routed backRoute
    rw [Fin.addCases_left,Banks.left_reg,backBank]
    unfold R_back at j ⊢
    rw [show storeReg _ v (Fin.castAdd R_refresh j) = _ from Banks.left_reg ..]
    unfold Plan.input
    refine Fin.addCases (m := R_core) (n := Total) ?_ ?_ j
    · intro k
      unfold coreRoute
      rw [Fin.addCases_left]
      rw [Option.map_none,Option.getD_none,storeReg,Banks.left_reg,Banks.left_reg]
    · intro k
      unfold coreRoute
      rw [Fin.addCases_right]
      rw [storeReg,rightReg,rightReg]
      exact congrFun (machineRoute_spec p w s west east b wl er h) k
  · intro j
    unfold routed backRoute
    rw [Fin.addCases_right,rightReg,backBank]
    unfold R_back
    rw [show storeReg _ v (Fin.natAdd (R_core+Total) j) = v j from rightReg ..]
    change routed (fun k => (windowRoute k).map (Source.map windowSource))
      (sourcePorts p w s west east) v j = _
    rw [routed_map,sourceWindow,windowRoute_saved w s saved]
end DCH.Unified.Merger.PhysMergerFinal.BackPrep
