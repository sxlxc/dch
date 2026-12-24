module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.LegacyLoad
import Mathlib.Tactic

/-! The original back chain scans the clipped interval with an explicit stop. The selective
publication routine uses independent ports and prices in BackPrep.Load. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep.Legacy
open PointerMachine DCH.Merger DisjointCore DisjointCoreBack DisjointCoreWindow SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name)

theorem loadBackBanks_runs {d : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point}
    {q : Point} {side flip : Bool} {L : List Point} {u u' : Name} {p : Plan}
    {k workFront workTP : ℕ} {f heap : Heap} {w : SpineBack.Window}
    (a : SpineBackInput d r I K side q L J G flip u u' k workFront workTP p f w)
    {west : FreshSites p.west} {east : FreshSites p.east}
    (wl : west.Ready heap) (er : east.Ready (west.link heap))
    (staged : siteLinkHeap west east heap = p.start.heap)
    (regs : Fin R_core → Word) (bridge : Fin BridgeWidth → Word)
    (left right : Fin 32 → Word) (hull : Fin 32 → Word) (refresh : Fin R_refresh → Word)
    {renew : Fin CutWidth → Word} (renewReady : renew = renewArgs p.left p.right) :
    ∃ t, loadBackBanksRoutine.Runs
        (loadInput p w a.saved west east regs renew bridge left right hull refresh heap)
        t loadBackBanksCost heap.keys.card ∧
      RegisterMap.gather backPorts t = a.input regs ∧ t.heap.keys = heap.keys := by
  have run := loadBanks_run wl er (⟨a.hand.after,a.hand.before⟩ : WindowSaved w a.saved)
    regs bridge left right hull refresh renewReady
  refine ⟨_,run,?_,siteLinkHeap_keys ..⟩
  change RegisterMap.gather backPorts
    (Banks.store (sourcePorts p w a.saved west east) (a.input regs).reg (siteLinkHeap west east heap)) =
      a.input regs
  rw [staged]
  change RegisterMap.gather backPorts
    (Banks.store (sourcePorts p w a.saved west east) (a.input regs).reg (a.input regs).heap) = a.input regs
  exact gatherRight ..

#print axioms prepSites_runs
#print axioms prepHull_runs
#print axioms prepWindow_runs
#print axioms loadBackBanks_runs

end DCH.Unified.Merger.PhysMergerFinal.BackPrep.Legacy
