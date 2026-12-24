module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseOutside
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRepinRead
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRinse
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
namespace Fuse
open DisjointCoreCreate Chord
variable {x dst : Data} {root : ℕ} {h g base k : Heap}
  {u c : Cut} {d b : Bool} {l r : Loc} {pre vs tail us : List Loc}
  {cs gone : List Cut} {t : TieBookWrapper.Mem}


open TieBookWrapper (Row)
open AdjacentRun
variable {i : ℕ} {v : Loc} {extra : List ℕ} {row : Row}

variable {j : Fin 10} {job : Job}

theorem AdjacentRun.Processed.unmodified (p : Processed x h root d us dst g t gone)
    (fr : FixedField root (x.cuts d) us i j) :
    Unmodified h g i j := by
  rcases p.trace with ⟨_,_,_,rfl⟩|⟨cs,k,m,strip,install⟩
  · exact .of_eq rfl
  apply (Stripped.preserve strip fr).trans
  rcases install.born with ⟨_,_,rfl⟩|⟨l,mid,r,c,_,eq,_,model,_,_⟩
  · exact .of_eq rfl
  apply model.preserve
  refine ⟨?_,fr.2.1,?_⟩
  · rw [cleared_cuts,own]
    intro hit
    obtain ⟨_,mu,mi⟩ := List.mem_flatMap.mp hit
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mu
    exact fr.1 (List.mem_flatMap.mpr ⟨_,strip.removed.order.subset
      (List.mem_append_right _ mz),mi⟩)
  rw [cleared_addresses]
  intro hit
  apply fr.2.2
  rw [eq,List.map_append,List.map_cons]
  exact List.mem_append_left _ (.tail _ hit)

theorem AdjacentRun.Processed.column (p : Processed x (rinse h us) root d us dst g t gone)
    (fr : FixedField root (x.cuts d) us i j) (cache : i ∈ us.map Loc.cache → j ≠ 8) :
    Unmodified h (repinned job us g) i j := by
  have r : Unmodified h (rinse h us) i j := by
    by_cases hit : i ∈ us.map Loc.cache
    · intro _ read
      obtain ⟨_,lk,near,_⟩ := rinse_read (vs:=us) read
      exact ⟨_,lk,near j (cache hit)⟩
    exact .of_eq (rinse_keep hit)
  apply (r.trans (p.unmodified fr)).trans
  by_cases hit : i ∈ (anchors us).map Loc.cache
  · intro _ read
    obtain ⟨_,lk,near,_⟩ := putPins_read (job:=job) (vs:=anchors us) read
    exact ⟨_,lk,near j (cache (List.map_subset _ anchors_subset hit))⟩
  exact .of_eq (putPins_off hit)

theorem Unmodified.lookup {w : Row} (same : Unmodified h g i j)
    (old : h.lookup i = some row) (new_ : g.lookup i = some w) :
    w j = row j := by
  obtain ⟨_,lk,eq⟩ := same _ old
  cases Option.some.inj (lk.symm.trans new_)
  exact eq

theorem column_eq (old : h.lookup i = some row)
    (same : ∀ j, Unmodified h g i j) : g.lookup i = some row := by
  obtain ⟨w,lk,_⟩ := same 0 _ old
  have eq : w = row := funext fun j => (same j).lookup old lk
  exact eq ▸ lk

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
