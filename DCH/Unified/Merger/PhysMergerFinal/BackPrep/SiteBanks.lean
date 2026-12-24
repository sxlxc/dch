module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.Sites

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine DisjointCore DisjointCoreBack MergerBands
open TieBookWrapper (Heap)

def siteBank (a b : Fin 32 → Word) := (Banks.store a b (∅ : Heap)).reg

def sitePorts {l r : Segment} (west : FreshSites l) (east : FreshSites r) : Fin (8+8) → Word :=
  (Banks.store west.ports east.ports (∅ : Heap)).reg

def siteLinkHeap {l r : Segment} (west : FreshSites l) (east : FreshSites r) (h : Heap) :=
  east.link (west.link h)

@[simp] theorem siteLinkHeap_keys {l r : Segment} (west : FreshSites l) (east : FreshSites r) (h : Heap) :
    (siteLinkHeap west east h).keys = h.keys := by simp [siteLinkHeap]

abbrev SitePrepWidth := (8+8)+(32+32)

def westPort (i : Fin 8) : Fin (8+8) := Fin.castAdd 8 i
def eastPort (i : Fin 8) : Fin (8+8) := Banks.right 8 8 i

def siteRoute (i : Fin (32+32)) : Option (Source (8+8)) :=
  Fin.addCases (m := 32) (n := 32)
    (fun j => (segmentRoute j).map (Source.map westPort))
    (fun j => (segmentRoute j).map (Source.map eastPort)) i

theorem siteRoute_spec {l r : Segment} (west : FreshSites l) (east : FreshSites r)
    (a b : Fin 32 → Word) :
    routed siteRoute (sitePorts west east) (siteBank a b) = siteArgs l r := by
  have wl : sitePorts west east ∘ westPort = west.ports := by
    funext j; exact Banks.left_reg ..
  have er : sitePorts west east ∘ eastPort = east.ports := by
    funext j; exact Banks.right_reg ..
  funext i
  refine Fin.addCases (m := 32) (n := 32) ?_ ?_ i
  · intro j
    rw [siteArgs,Banks.left_reg,←segmentRoute_spec west a]
    cases h : segmentRoute j <;> simp [routed,siteRoute,h,wl,siteBank]
  · intro j
    rw [siteArgs,rightReg,←segmentRoute_spec east b]
    cases h : segmentRoute j <;>
      simp only [routed,siteRoute,Fin.addCases_right,h,Option.map_none,Option.map_some,
        Option.getD_none,Option.getD_some,Source.value_map,er,siteBank,rightReg]

def linkSitesRoutine : Routine (8+8) 10 :=
  Banks.join (linkArchive.toRoutine 7) (linkArchive.toRoutine 7) 7

theorem linkSites_runs {l r : Segment} {west : FreshSites l} {east : FreshSites r} {h : Heap}
    (a : west.Ready h) (b : east.Ready (west.link h)) :
    linkSitesRoutine.Runs ⟨sitePorts west east,h⟩ ⟨sitePorts west east,siteLinkHeap west east h⟩
      11 h.keys.card := by
  have first := linkArchive_runs l a.plain a.crossing
  have next := linkArchive_runs r b.plain b.crossing
  change (linkArchive.toRoutine 7).Runs _ _ 5 (west.link h).keys.card at next
  rw [FreshSites.keys] at next
  exact (Banks.runs 7 first next).mono le_rfl (max_le le_rfl le_rfl)

def prepSitesRoutine : Routine SitePrepWidth 10 :=
  .seq (Fin.castAdd (32+32) (westPort 7)) (linkSitesRoutine.bank (32+32))
    (routeRoutine (westPort 7) siteRoute)

def prepSitesCost := 12 + routeCost (westPort 7) siteRoute

theorem prepSitesCost_linear (l r : Segment) :
    prepSitesCost ≤ prepSitesCost * (1+l.fresh.length+r.fresh.length) :=
  Nat.le_mul_of_pos_right _ (by omega)

theorem prepSites_runs {l r : Segment} {west : FreshSites l} {east : FreshSites r} {h : Heap}
    (a : west.Ready h) (b : east.Ready (west.link h)) (dl dr : Fin 32 → Word) :
    prepSitesRoutine.Runs (Banks.store (sitePorts west east) (siteBank dl dr) h)
      (Banks.store (sitePorts west east) (siteArgs l r) (siteLinkHeap west east h))
      prepSitesCost h.keys.card ∧ (siteLinkHeap west east h).keys = h.keys := by
  have first := Routine.bank_runs _ (siteBank dl dr) (linkSites_runs a b)
  have next := route_runs (westPort 7) siteRoute (sitePorts west east) (siteBank dl dr)
    (siteLinkHeap west east h) rfl
  rw [siteRoute_spec,siteLinkHeap_keys] at next
  exact ⟨(Routine.seq_runs _ first next).mono le_rfl (max_le le_rfl le_rfl),siteLinkHeap_keys ..⟩

end DCH.Unified.Merger.PhysMergerFinal.BackPrep
