module
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack.Ports
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.WireToBack
open PointerMachine HeapFrame DCH.Unified.JoinDelete DisjointCore DisjointCoreBack
open DisjointCoreWindow.ArchivePath (Walk)
open CrossingWire (sideSites sideSites_ids sideSites_top siteHeadReg siteTailReg Tape)
open BackPrep (FreshSites)
open TieBookWrapper (Heap Row rightRead)
open scoped Classical

private theorem tape_walk {h g : Heap} {j : Fin 10} {rows : List (ℕ × Row)}
    (tape : Tape h j rows) (read : ∀ {i r}, h.lookup i = some r → g.lookup i = some r) :
    Walk g j (rows.map Prod.fst) := by
  induction rows with
  | nil => trivial
  | cons row rows ih =>
    exact ⟨⟨_,read tape.1,Function.update_self ..⟩,ih tape.2⟩

theorem crossingWalk {t es d f d' c ps} (wire : CrossingWire.Output t es d f d' c ps) (b : Bool) :
    Walk t.heap 1 ((sideSites ps b).map SiteData.addr) := by
  rw [sideSites_ids]
  exact tape_walk (wire.inventory.siteRows b) wire.inventory.split.read

theorem crossingWords {t es d f d' c ps z} (wire : CrossingWire.Output t es d f d' c ps)
    (sites : FreshSites z) (b : Bool) (order : sites.crossing = (sideSites ps b).map SiteData.addr) :
    t.reg (siteHeadReg b) = sites.ports 2 ∧ t.reg (siteTailReg b) = sites.ports 3 := by
  constructor
  · change t.reg (siteHeadReg b) = front sites.crossing
    rw [order,sideSites_ids]
    exact (wire.siteHead b).trans (sideSites_top ps b)
  · change t.reg (siteTailReg b) = optPtr sites.crossing.getLast?
    rw [order,sideSites_ids]
    exact wire.inventory.siteTail b

/-- Use the plain chain and the null-terminated chain produced on this side
by the wire pass. Transport either walk through later preparation with
`ArchivePath.Walk.move` when its next field is preserved. -/
theorem freshSites_of_crossingWire {t es d f d' c ps z}
    (wire : CrossingWire.Output t es d f d' c ps) (b : Bool) (plain : List ℕ)
    (order : plain ++ (sideSites ps b).map SiteData.addr = z.fresh.map SiteData.addr)
    (unique : plain.Nodup) (plainWalk : Walk f 1 plain) :
    ∃ sites : FreshSites z, sites.plain = plain ∧
      sites.crossing = (sideSites ps b).map SiteData.addr ∧ sites.Ready t.heap ∧
      t.reg (siteHeadReg b) = sites.ports 2 ∧ t.reg (siteTailReg b) = sites.ports 3 := by
  have nd : ((sideSites ps b).map SiteData.addr).Nodup := by
    rw [sideSites_ids]
    exact CrossingWire.side_nodup wire.inventory.unique b
  have apart : ∀ i ∈ plain, ∀ j ∈ (sideSites ps b).map SiteData.addr, i ≠ j := by
    intro i mi j mj eq
    subst j
    rw [sideSites_ids] at mj
    exact wire.inventory.split.sep i ((wire.inventory.siteRows b).read mj)
      (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (plainWalk.member mi)))))
  have plainLive : Walk t.heap 1 plain := by
    apply plainWalk.move
    intro i _ r lk
    have events := rightRead wire.eventFrame.sep lk
    have rest := rightRead wire.inventory.disjoint events
    exact ⟨r,wire.inventory.split.eq ▸ rightRead wire.inventory.split.sep rest,rfl⟩
  let sites : FreshSites z := ⟨plain,_,order,List.nodup_append.mpr ⟨unique,nd,apart⟩⟩
  exact ⟨sites,rfl,rfl,⟨plainLive,crossingWalk wire b⟩,crossingWords wire sites b rfl⟩

end DCH.Unified.Merger.PhysMergerFinal.WireToBack
