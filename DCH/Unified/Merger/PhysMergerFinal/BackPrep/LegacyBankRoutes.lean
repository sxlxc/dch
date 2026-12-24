module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.LegacyWindow
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.Load
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep.Legacy
open PointerMachine DisjointCore DisjointCoreBack DisjointCoreWindow SpineBack MergerBands
open TieBookWrapper (Heap Mem)

def sourcePorts (p : Plan) (w : Window) (s : ArchivePath.State)
    (west : FreshSites p.west) (east : FreshSites p.east) : Fin BackPrepWidth → Word :=
  (Banks.store (sitePorts west east) (Banks.store (hullPorts p.hull p.jobs)
    (Banks.store (windowPorts w s) p.start.reg ∅).reg ∅).reg ∅).reg

section
variable (p : Plan) (w : Window) (s : ArchivePath.State)
  (west : FreshSites p.west) (east : FreshSites p.east)

@[simp] theorem sourceSites :
    sourcePorts p w s west east ∘ siteSource = sitePorts west east := by
  funext i; exact Banks.left_reg ..

@[simp] theorem sourceHull :
    sourcePorts p w s west east ∘ hullSource = hullPorts p.hull p.jobs := by
  funext i; simp [sourcePorts,hullSource]

@[simp] theorem sourceWindow :
    sourcePorts p w s west east ∘ windowSource = windowPorts w s := by
  funext i; simp [sourcePorts,windowSource]

@[simp] theorem sourceQueue :
    sourcePorts p w s west east ∘ queueSource = p.start.reg := by
  funext i; simp [sourcePorts,queueSource]

end

def backRoute (i : Fin R_spine_back) : Option (Source BackPrepWidth) :=
  Fin.addCases (m := R_back) (n := R_refresh) (motive := fun _ => Option (Source BackPrepWidth))
    coreRoute
    (fun j => (windowRoute j).map (Source.map windowSource)) i

end DCH.Unified.Merger.PhysMergerFinal.BackPrep.Legacy
