module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexedCommit
public import DCH.Unified.Merger.SpineBack.WipeHull
import Mathlib.Tactic

/-! Table verification uses only non-vacant low fields and rows outside the cache array. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open TieBookWrapper (Heap Row Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

def Restored (x : Data) (placed sewn : Heap) :=
  ∃ target, Mask placed target (schedule x) ∧ IndexedHull.ReadsAt x target sewn ∧
    ∀ i, i ∉ x.all.map Loc.cache → i ∉ x.all.map Loc.addr → target.lookup i = sewn.lookup i

variable {x : Data} {placed sewn h : Heap} {z : Hull.Window} {v : TieBookWrapper.Data}
  {ps : List Point} {core : Heap} {tab : IncidentTable} {w : SpineBack.Window}
  {I : Inputs} {G : Finset Point} {root : ℕ}

theorem Restored.at_commit (incoming : Restored x placed (z.heap v ps core)) :
    IndexedHull.ReadsAt x placed core := by
  obtain ⟨_,mask,prior,_⟩ := incoming
  intro n k word lk test off
  obtain ⟨r,rd,val⟩ := lk
  obtain ⟨row,read,eq⟩ := mask.rows _ _ rd
  have same : row k = r k := by
    rcases eq k with e|⟨ge,nil,_⟩
    · exact e
    rcases test with low|⟨_,ne⟩
    · omega
    exact (ne (val.symm.trans nil)).elim
  have hold := prior ⟨_,read,same.trans val⟩ test off
  exact IndexedHull.before_sew _ (z.edges v ps) (IndexedHull.before_poke hold (by omega)) test

theorem Restored.of_incoming (a : Incoming x tab w I G root placed sewn) :
    Restored x placed sewn := by
  refine ⟨_,a.normalized.toMask,IndexedHull.Reads.atLoc (IndexedHull.before_wipe _ _),?_⟩
  intro i off _
  exact Wipe.off (fun m => off (List.map_subset _ (dirtySub a.normalized.lanes a.normalized.paths) m))

theorem Restored.transfer (a : Restored x placed h) (read : IndexedHull.Reads h sewn)
    (off : ∀ i, i ∉ x.all.map Loc.cache → h.lookup i = sewn.lookup i) :
    Restored x placed sewn := by
  obtain ⟨target,m,saved,clear⟩ := a
  exact ⟨target,m,fun lk tag ok => read (saved lk tag ok) tag,
    fun i n free => (clear i n free).trans (off i n)⟩

end DCH.Unified.Merger.PhysMergerFinal.Finish
