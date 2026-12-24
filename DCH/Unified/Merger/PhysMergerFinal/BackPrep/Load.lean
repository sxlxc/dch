module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.BankSpec
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine DisjointCore DisjointCoreBack DisjointCoreWindow SpineBack MergerBands
open TieBookWrapper (Heap)
open scoped Classical

def sourceNil : Fin BackPrepWidth := siteSource (westPort 7)
def loadGuard : Fin LoadWidth := Fin.castAdd R_spine_back sourceNil

def backPorts := Banks.right BackPrepWidth R_spine_back

/-- First link each archive, then route all banks directly to their Stage 4
registers. The core and both renewal banks are already in place. -/
def loadBackBanksRoutine : Routine LoadWidth 10 :=
  .seq loadGuard ((linkSitesRoutine.bank LocalWidth).bank R_spine_back)
    (routeRoutine sourceNil backRoute)

def loadBackBanksCost := 12 + routeCost sourceNil backRoute

theorem loadBackBanksCost_linear (p : Plan) :
    loadBackBanksCost ≤ loadBackBanksCost * (1+p.west.fresh.length+p.east.fresh.length) :=
  Nat.le_mul_of_pos_right _ (by omega)

def loadThenBackRoutine (flip : Bool) : Routine LoadWidth 10 :=
  .seq loadGuard loadBackBanksRoutine (RegisterMap.program (spineBackRoutine flip) backPorts)

/-- Pack the live producer registers beside the destination bank. -/
def loadStore (ports : Fin BackPrepWidth → Word) (dst : Fin R_spine_back → Word) (heap : Heap) :
    Store LoadWidth 10 := Banks.store ports dst heap

/-- Logical description of the producer ports and the caller's initial destination bank. -/
def loadInput (p : Plan) (w : Window) (s : ArchivePath.State)
    (west : FreshSites p.west) (east : FreshSites p.east) (regs : Fin R_core → Word)
    (renew : Fin CutWidth → Word)
    (b : Fin BridgeWidth → Word) (wl er : Fin 32 → Word) (h : Fin 32 → Word)
    (v : Fin R_refresh → Word) (heap : Heap) : Store LoadWidth 10 :=
  loadStore (sourcePorts p w s west east)
    (backBank regs b renew (siteBank wl er) h v) heap

theorem loadBanks_run {p : Plan} {w : Window} {s : ArchivePath.State}
    {west : FreshSites p.west} {east : FreshSites p.east} {heap : Heap}
    (a : west.Ready heap) (b : east.Ready (west.link heap)) (saved : WindowSaved w s)
    (regs : Fin R_core → Word) (bridge : Fin BridgeWidth → Word)
    (wl er : Fin 32 → Word) (hull : Fin 32 → Word) (refresh : Fin R_refresh → Word)
    {renew : Fin CutWidth → Word} (renewReady : renew = renewArgs p.left p.right) :
    loadBackBanksRoutine.Runs (loadInput p w s west east regs renew bridge wl er hull refresh heap)
      (Banks.store (sourcePorts p w s west east)
        (Banks.store (p.input regs).reg (Selective.fromSaved w s) p.start.heap).reg
        (siteLinkHeap west east heap)) loadBackBanksCost heap.keys.card := by
  subst renew
  let dst := backBank regs bridge (renewArgs p.left p.right) (siteBank wl er) hull refresh
  let src := sourcePorts p w s west east
  let finalHeap := siteLinkHeap west east heap
  have localRun := Routine.bank_runs _ ((Banks.store (hullPorts p.hull p.jobs)
    (Banks.store (windowPorts w s) p.start.reg heap).reg heap).reg) (linkSites_runs a b)
  have first := Routine.bank_runs _ dst localRun
  change ((linkSitesRoutine.bank LocalWidth).bank R_spine_back).Runs
    (Banks.store src dst heap) (Banks.store src dst finalHeap) 11 heap.keys.card at first
  have next := route_runs sourceNil backRoute src dst finalHeap rfl
  change (routeRoutine sourceNil backRoute).Runs (Banks.store src dst finalHeap)
    (Banks.store src (routed backRoute src dst) finalHeap) _ finalHeap.keys.card at next
  dsimp only [src,dst,finalHeap] at next
  rw [backRoute_spec p w s west east saved,siteLinkHeap_keys] at next
  exact (Routine.seq_runs loadGuard first next).mono le_rfl (max_le le_rfl le_rfl)

/-- Any Stage 4 execution on the gathered bank can follow the loader in place. -/
theorem loadThenBack_runs {flip : Bool} {s t : Store LoadWidth 10} {u : Store R_spine_back 10}
    {time peak : ℕ}
    (prep : loadBackBanksRoutine.Runs s t loadBackBanksCost s.size)
    (back : (spineBackRoutine flip).Runs (RegisterMap.gather backPorts t) u time peak) :
    (loadThenBackRoutine flip).Runs s (RegisterMap.store backPorts t.reg u)
      (loadBackBanksCost+1+time) (max s.size peak) := by
  have next := RegisterMap.runs _ backPorts t.reg back
  rw [RegisterMap.store_gather] at next
  exact Routine.seq_runs loadGuard prep next

end DCH.Unified.Merger.PhysMergerFinal.BackPrep
