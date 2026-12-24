module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublishWindow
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
open BackPrep (FreshSites storeReg)
open WireToBack
open BackChain (BackChainWidth Preparation)
def Apart {n : ℕ} (ix : Fin n → Fin BackChainWidth) (a b : Fin n → Word) :=
  ∀ i, (∀ p ∈ wireRoutes, p.1 ≠ ix i) → a i = b i

theorem Apart.same {n} {ix : Fin n → Fin BackChainWidth} {a : Fin n → Word} :
    Apart ix a a := fun _ _ => rfl

theorem Apart.join {m n} {ix : Fin (m+n) → Fin BackChainWidth}
    {a b : Fin m → Word} {c d : Fin n → Word}
    (l : Apart (ix ∘ Fin.castAdd n) a b)
    (r : Apart (ix ∘ Fin.natAdd m) c d) :
    Apart ix (storeReg a c) (storeReg b d) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact fun h => (Banks.left_reg ..).trans ((l j h).trans (Banks.left_reg ..).symm)
  exact fun h => (Banks.right_reg ..).trans ((r j h).trans (Banks.right_reg ..).symm)

theorem Apart.skip {n} {ix : Fin n → Fin BackChainWidth}
    {a : Fin n → Word} {i : Fin n} {w : Word} {k : Fin 24}
    (m : (ix i,k) ∈ wireRoutes) : Apart ix a (Function.update a i w) := by
  intro j outside
  exact (Function.update_of_ne (fun eq => outside _ m (congrArg ix eq.symm)) ..).symm

def reserves : Destinations :=
  ⟨fun _ => .nil,fun _ => .nil,fun _ => .nil,fun _ => .nil,fun _ => .nil⟩

def clearDst (regs : Fin R_core → Word) :=
  BackPrep.backBank regs reserves.bridge BackChain.blankRenew
    (BackPrep.siteBank reserves.west reserves.east) reserves.hull reserves.refresh

theorem dst_eq (regs : Fin R_core → Word) (w : Word) :
    Apart BackChain.spinePorts (clearDst regs)
      (BackPrep.backBank regs (Function.update reserves.bridge ownerHead w)
        BackChain.blankRenew (BackPrep.siteBank reserves.west reserves.east)
        (Function.update reserves.hull walkHead w) reserves.refresh) := by
  unfold clearDst BackPrep.backBank
  apply Apart.join _ Apart.same
  apply Apart.join Apart.same
  apply Apart.join
  · apply Apart.join _ Apart.same
    apply Apart.join _ Apart.same
    apply Apart.skip (k:=1)
    exact List.mem_cons_of_mem _ List.mem_cons_self
  apply Apart.skip (k:=1)
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem segment_eq {z : DisjointCoreBack.Segment} (s : FreshSites z) (d : Bool) :
    Apart (siteSourcePort d) (BackPrep.segmentPorts z s.plain []) s.ports := by
  intro i avoid
  fin_cases i
  · rfl
  · rfl
  · apply False.elim
    apply avoid (siteSourcePort d 2,CrossingWire.siteHeadReg d) _ rfl
    cases d <;> simp [wireRoutes]
  · apply False.elim
    apply avoid (siteSourcePort d 3,CrossingWire.siteTailReg d) _ rfl
    cases d <;> simp [wireRoutes]
  all_goals rfl

def clearSrc (p : Plan) (w : SpineBack.Window) (s : ArchivePath.State)
    (l : FreshSites p.west) (r : FreshSites p.east) :=
  storeReg (storeReg (BackPrep.segmentPorts p.west l.plain [])
    (BackPrep.segmentPorts p.east r.plain []))
    (storeReg (BackPrep.hullPorts p.hull []) (storeReg (BackPrep.windowPorts w s) p.start.reg))

theorem src_eq (p : Plan) (w : SpineBack.Window) (s : ArchivePath.State)
    (l : FreshSites p.west) (r : FreshSites p.east) :
    Apart BackChain.sourcePorts (clearSrc p w s l r) (BackPrep.sourcePorts p w s l r) := by
  unfold clearSrc
  apply Apart.join (b:=BackPrep.sitePorts l r)
    (d:=storeReg (BackPrep.hullPorts p.hull p.jobs) (storeReg (BackPrep.windowPorts w s) p.start.reg))
  · apply Apart.join (b:=l.ports) (d:=r.ports)
    · exact segment_eq l false
    exact segment_eq r true
  apply Apart.join _ Apart.same
  intro i avoid
  fin_cases i <;> try rfl
  exact (avoid (boxSourcePort,1) List.mem_cons_self rfl).elim

def readyReg {m : TieBookWrapper.Mem} (l : Preparation 6 false m)
    (r : Preparation 7 true ⟨m.reg,l.output.heap⟩)
    (args : Fin BackPrep.BackPrepWidth → Word) (regs : Fin R_core → Word) :=
  storeReg (clearDst regs) (storeReg args (storeReg l.work.reg r.work.reg))

theorem ready_eq {p : Plan} (w : SpineBack.Window) (s : ArchivePath.State)
    {m : TieBookWrapper.Mem} (l : Preparation 6 false m)
    (r : Preparation 7 true ⟨m.reg,l.output.heap⟩)
    (west : FreshSites p.west) (east : FreshSites p.east) (regs : Fin R_core → Word) :
    Apart id (readyReg l r (clearSrc p w s west east) regs)
      (backInput (w:=w) (p:=p) l r s west east regs reserves).reg := by
  unfold readyReg
  apply Apart.join (b:=BackPrep.backBank regs (Function.update reserves.bridge ownerHead (boxHead p.jobs))
    BackChain.blankRenew (BackPrep.siteBank reserves.west reserves.east)
      (Function.update reserves.hull walkHead (boxHead p.jobs)) reserves.refresh)
    (d:=storeReg (BackPrep.sourcePorts p w s west east) (storeReg l.work.reg r.work.reg))
  · exact dst_eq regs (boxHead p.jobs)
  apply Apart.join _ Apart.same
  exact src_eq p w s west east

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
