module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.SiteBanks
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.Hull
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.Window
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine DisjointCore DisjointCoreBack DisjointCoreWindow SpineBack MergerBands
open TieBookWrapper (Heap Mem)

abbrev QueuePrepWidth := 16
abbrev LocalWidth := HullWidth + (WindowWidth + QueuePrepWidth)
abbrev BackPrepWidth := (8+8) + LocalWidth
abbrev LoadWidth := BackPrepWidth + R_spine_back

def siteSource (i : Fin (8+8)) : Fin BackPrepWidth := Fin.castAdd LocalWidth i
def hullSource (i : Fin HullWidth) : Fin BackPrepWidth :=
  Banks.right (8+8) LocalWidth (Fin.castAdd (WindowWidth+QueuePrepWidth) i)
def windowSource (i : Fin WindowWidth) : Fin BackPrepWidth :=
  Banks.right (8+8) LocalWidth (Banks.right HullWidth _ (Fin.castAdd QueuePrepWidth i))
def queueSource (i : Fin QueuePrepWidth) : Fin BackPrepWidth :=
  Banks.right (8+8) LocalWidth (Banks.right HullWidth _ (Banks.right WindowWidth _ i))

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

open GuardWindow in
def searchRoute (i : Fin SearchWidth) : Source BackPrepWidth :=
  Fin.addCases (m := 16) (n := Queue.R) (.copy ∘ queueSource) (fun _ => .nil) i

def queueRoute (i : Fin QueueWidth) : Source BackPrepWidth :=
  Fin.addCases (m := SearchWidth) (n := 16) searchRoute (.copy ∘ queueSource) i

def jobRoute (i : Fin 18) : Source BackPrepWidth :=
  if i = 16 then .copy (hullSource 4) else .nil

def bridgeRoute (i : Fin BridgeWidth) : Option (Source BackPrepWidth) :=
  Fin.addCases (m := QueueWidth) (n := 18) (some ∘ queueRoute) (some ∘ jobRoute) i

def initRoute (i : Fin (BridgeWidth+CutWidth)) : Option (Source BackPrepWidth) :=
  Fin.addCases (m := BridgeWidth) (n := CutWidth) bridgeRoute (fun _ => none) i

def stageRoute (i : Fin StageWidth) : Option (Source BackPrepWidth) :=
  Fin.addCases (m := BridgeWidth+CutWidth) (n := 64) initRoute
    (fun j => (siteRoute j).map (Source.map siteSource)) i

def machineRoute (i : Fin Total) : Option (Source BackPrepWidth) :=
  Fin.addCases (m := StageWidth) (n := 32) stageRoute
    (fun j => (hullRoute j).map (Source.map hullSource)) i

def coreRoute (i : Fin R_back) : Option (Source BackPrepWidth) :=
  Fin.addCases (m := R_core) (n := Total) (motive := fun _ => Option (Source BackPrepWidth))
    (fun _ => none) machineRoute i

def backRoute (i : Fin R_spine_back) : Option (Source BackPrepWidth) :=
  Fin.addCases (m := R_back) (n := R_refresh) (motive := fun _ => Option (Source BackPrepWidth))
    coreRoute
    (fun j => (windowRoute j).map (Source.map windowSource)) i

end DCH.Unified.Merger.PhysMergerFinal.BackPrep
