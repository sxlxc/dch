module
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack.Archive
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack.Routing
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.WireToBack
open PointerMachine DisjointCore DisjointCoreBack DisjointCoreWindow MergerBands SpineBack
open BackChain (Preparation initialStore BackChainWidth)
open BackPrep (FreshSites)
open CrossingWire (boxIds sideSites)
open TieBookWrapper (Mem)
set_option maxRecDepth 2048

/-- These destination banks can hold arbitrary words before the copies and
the existing BackPrep loader. The persistent core bank is passed separately. -/
structure Destinations where
  bridge : Fin BridgeWidth → Word
  west : Fin 32 → Word
  east : Fin 32 → Word
  hull : Fin 32 → Word
  refresh : Fin R_refresh → Word

def backInput {p : Plan} {w : Window} {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) (saved : ArchivePath.State)
    (west : FreshSites p.west) (east : FreshSites p.east)
    (regs : Fin R_core → Word) (dst : Destinations) : Store BackChainWidth 10 :=
  initialStore l r (BackPrep.sourcePorts p w saved west east) regs
    (Function.update dst.bridge ownerHead (boxHead p.jobs)) dst.west dst.east
    (Function.update dst.hull walkHead (boxHead p.jobs)) dst.refresh

private theorem owner_word (regs : Fin R_core → Word) (br : Fin BridgeWidth → Word)
    (c : Fin CutWidth → Word) (z : Fin 64 → Word) (h : Fin 32 → Word)
    (v : Fin R_refresh → Word) :
    BackPrep.backBank regs br c z h v
      (Fin.castAdd R_refresh (Banks.right R_core Total
        (Fin.castAdd 32 (Fin.castAdd 64 (Fin.castAdd CutWidth ownerHead))))) = br ownerHead :=
  (Banks.left_reg ..).trans ((Banks.right_reg ..).trans
    ((Banks.left_reg ..).trans ((Banks.left_reg ..).trans (Banks.left_reg ..))))

private theorem walk_word (regs : Fin R_core → Word) (br : Fin BridgeWidth → Word)
    (c : Fin CutWidth → Word) (z : Fin 64 → Word) (h : Fin 32 → Word)
    (v : Fin R_refresh → Word) :
    BackPrep.backBank regs br c z h v
      (Fin.castAdd R_refresh (Banks.right R_core Total (Banks.right StageWidth 32 walkHead))) =
      h walkHead :=
  (Banks.left_reg ..).trans ((Banks.right_reg ..).trans (Banks.right_reg ..))

private theorem site_word {p : Plan} (w : Window) (saved : ArchivePath.State)
    (west : FreshSites p.west) (east : FreshSites p.east) (b : Bool) (i : Fin 8) :
    BackPrep.sourcePorts p w saved west east
      (BackPrep.siteSource (if b then BackPrep.eastPort i else BackPrep.westPort i)) =
      (if b then east.ports else west.ports) i := by
  rw [← Function.comp_apply (f := BackPrep.sourcePorts p w saved west east), BackPrep.sourceSites]
  cases b
  · exact Banks.left_reg ..
  · exact Banks.right_reg ..

theorem routedBackInput {p : Plan} {w : Window} {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) (saved : ArchivePath.State)
    (west : FreshSites p.west) (east : FreshSites p.east)
    (regs : Fin R_core → Word) (dst : Destinations)
    {t es d f d' c ps} (wire : CrossingWire.Output t es d f d' c ps)
    (boxes : p.jobs.map Job.box = boxIds ps)
    (westOrder : west.crossing = (sideSites ps false).map SiteData.addr)
    (eastOrder : east.crossing = (sideSites ps true).map SiteData.addr) :
    ∀ pair ∈ wireRoutes, t.reg pair.2 = (backInput (w:=w) l r saved west east regs dst).reg pair.1 := by
  have head : t.reg 1 = boxHead p.jobs := by
    rw [boxHead, boxes]
    exact wire.inventory.boxHead
  have wl := crossingWords wire west false westOrder
  have er := crossingWords wire east true eastOrder
  intro pair mem
  simp only [wireRoutes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine head.trans (Eq.symm ((BackChain.initial_source ..).trans ?_))
    exact congrFun (BackPrep.sourceHull p w saved west east) 4
  · exact head.trans (((BackChain.initial_spine ..).trans
      ((owner_word ..).trans (Function.update_self ..))).symm)
  · exact head.trans (((BackChain.initial_spine ..).trans
      ((walk_word ..).trans (Function.update_self ..))).symm)
  · exact wl.1.trans (((BackChain.initial_source ..).trans (site_word w saved west east false 2)).symm)
  · exact wl.2.trans (((BackChain.initial_source ..).trans (site_word w saved west east false 3)).symm)
  · exact er.1.trans (((BackChain.initial_source ..).trans (site_word w saved west east true 2)).symm)
  · exact er.2.trans (((BackChain.initial_source ..).trans (site_word w saved west east true 3)).symm)

def legacyBackInput {p : Plan} {w : Window} {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) (saved : ArchivePath.State)
    (west : FreshSites p.west) (east : FreshSites p.east)
    (regs : Fin R_core → Word) (dst : Destinations) : Store BackChainWidth 10 :=
  initialStore l r (BackPrep.Legacy.sourcePorts p w saved west east) regs
    (Function.update dst.bridge ownerHead (boxHead p.jobs)) dst.west dst.east
    (Function.update dst.hull walkHead (boxHead p.jobs)) dst.refresh

private theorem legacy_site_word {p : Plan} (w : Window) (saved : ArchivePath.State)
    (west : FreshSites p.west) (east : FreshSites p.east) (b : Bool) (i : Fin 8) :
    BackPrep.Legacy.sourcePorts p w saved west east
      (BackPrep.siteSource (if b then BackPrep.eastPort i else BackPrep.westPort i)) =
      (if b then east.ports else west.ports) i := by
  rw [← Function.comp_apply (f := BackPrep.Legacy.sourcePorts p w saved west east), BackPrep.Legacy.sourceSites]
  cases b
  · exact Banks.left_reg ..
  · exact Banks.right_reg ..

theorem routedLegacyBackInput {p : Plan} {w : Window} {s : Mem} (l : Preparation 6 false s)
    (r : Preparation 7 true ⟨s.reg,l.output.heap⟩) (saved : ArchivePath.State)
    (west : FreshSites p.west) (east : FreshSites p.east)
    (regs : Fin R_core → Word) (dst : Destinations)
    {t es d f d' c ps} (wire : CrossingWire.Output t es d f d' c ps)
    (boxes : p.jobs.map Job.box = boxIds ps)
    (westOrder : west.crossing = (sideSites ps false).map SiteData.addr)
    (eastOrder : east.crossing = (sideSites ps true).map SiteData.addr) :
    ∀ pair ∈ wireRoutes, t.reg pair.2 = (legacyBackInput (w:=w) l r saved west east regs dst).reg pair.1 := by
  have head : t.reg 1 = boxHead p.jobs := by
    rw [boxHead, boxes]
    exact wire.inventory.boxHead
  have wl := crossingWords wire west false westOrder
  have er := crossingWords wire east true eastOrder
  intro pair mem
  simp only [wireRoutes, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine head.trans (Eq.symm ((BackChain.initial_source ..).trans ?_))
    exact congrFun (BackPrep.Legacy.sourceHull p w saved west east) 4
  · exact head.trans (((BackChain.initial_spine ..).trans
      ((owner_word ..).trans (Function.update_self ..))).symm)
  · exact head.trans (((BackChain.initial_spine ..).trans
      ((walk_word ..).trans (Function.update_self ..))).symm)
  · exact wl.1.trans (((BackChain.initial_source ..).trans (legacy_site_word w saved west east false 2)).symm)
  · exact wl.2.trans (((BackChain.initial_source ..).trans (legacy_site_word w saved west east false 3)).symm)
  · exact er.1.trans (((BackChain.initial_source ..).trans (legacy_site_word w saved west east true 2)).symm)
  · exact er.2.trans (((BackChain.initial_source ..).trans (legacy_site_word w saved west east true 3)).symm)

end DCH.Unified.Merger.PhysMergerFinal.WireToBack
