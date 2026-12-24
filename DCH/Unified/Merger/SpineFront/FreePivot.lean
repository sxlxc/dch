module
public import DCH.Unified.Merger.SpineFront.LaneAccess
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open FingerTree24Mut (Step)
open ArchivePath TaggedLane

def freePivot : Step 140 10 := .seqList [
  .read 125 2 2,.read 125 5 3,.read 125 6 4,.free 4,.free 3,.free 2,.free 125]

structure PivotCells (a : Anchors) (u : IncidentRec) (g : Heap) : Prop where
  loc : ∃ row, g.lookup a.pivot.addr = some row ∧ row 2 = .ptr a.pivot.cache ∧
    row 5 = .ptr a.pivot.node ∧ row 6 = .ptr u.addr
  cache : a.pivot.cache ∈ g
  node : a.pivot.node ∈ g
  incident : u.addr ∈ g
  distinct : a.pivot.cache ≠ a.pivot.node ∧ a.pivot.addr ≠ a.pivot.node ∧
    a.pivot.addr ≠ a.pivot.cache
  apart : a.pivot.node ≠ u.addr ∧ a.pivot.cache ≠ u.addr ∧ a.pivot.addr ≠ u.addr

open CutList Extract
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f owned ext : Heap} {s : ArchivePath.State}
  {x : Data} {a : Anchors} {lo hi : Loc} {rows : List (Bool × SiteData)} {l r : List ℕ}
  (post : PostSlab root I J K G u b flip p xs h f s owned ext x a lo hi rows l r)

variable {dst base g : Heap} {tab : IncidentTable} {gone : Finset Cut}
  (live : ViewGraph x root base g tab) (ov : SpineOverlay x g h)
  (drop : DroppedCut root x b gone ext dst)

include post live ov drop in
theorem PostSlab.pivot_cells : PivotCells a (tab a.pivot) dst := by
  have lane := anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp)
  have mp := inAll lane
  have fresh {i} (m : i ∈ laneIds x) : i ≠ (tab a.pivot).addr :=
    fun e => live.placed.fresh _ (List.mem_toFinset.mpr mp) (e ▸ lane_base live m)
  have nd := live.graph.unique
  simp only [Data.ids,List.nodup_cons,List.nodup_append] at nd
  have sep := nd.2.1.1.2.2
  exact ⟨post.fields live ov drop lane,post.lane_live live ov drop (cache_key mp),
    post.lane_live live ov drop (node_key mp),post.incident_live live ov drop mp,
    ⟨sep _ (List.mem_append_right _ (List.mem_map_of_mem mp)) _ (List.mem_map_of_mem mp),
     sep _ (List.mem_append_left _ (List.mem_map_of_mem mp)) _ (List.mem_map_of_mem mp),
     (live.graph.separate mp mp).1⟩,
    fresh (node_key mp),fresh (cache_key mp),fresh (loc_key mp)⟩

theorem freePivot_runs {m : Machine} {idx : IncidentRec} (cells : PivotCells a idx g)
    (sp : Split m.heap g f) (ptr : m.reg 125 = .ptr a.pivot.addr) :
    ∃ t, (freePivot.toRoutine 0).Runs m t 14 m.size ∧ Split t.heap (stripped a idx g) f ∧
      t.size + 4 = m.size ∧ ∀ i : Fin 140, i.val < 2 ∨ 4 < i.val → t.reg i = m.reg i := by
  obtain ⟨⟨_,lk,cache,node,inc⟩,mc,mn,mi,⟨cn,ln,lc⟩,ni,ci,li⟩ := cells
  have mem {i} (n : i ∈ g) : i ∈ m.heap := by rw [sp.eq];exact Finmap.mem_union.mpr (.inl n)
  have ml := Finmap.mem_of_lookup_eq_some lk
  let v := ((m.put 2 (.ptr a.pivot.cache)).put 3 (.ptr a.pivot.node)).put 4 (.ptr idx.addr)
  let t : Machine := ⟨v.reg,stripped a idx m.heap⟩
  have ev : freePivot.exec m = some t := by
    simp +decide [freePivot,Step.seqList,Step.exec,Store.put,ptr,sp.read lk,cache,node,inc,
      t,v,stripped,Anchors.rest,mem mc,mem mn,mem mi,mem ml,cn,ln,lc,ni,ci,li]
  have one := sp.erase mi
  have two := one.erase (Finmap.mem_erase.mpr ⟨ni,mn⟩)
  have three := two.erase (Finmap.mem_erase.mpr ⟨cn,Finmap.mem_erase.mpr ⟨ci,mc⟩⟩)
  have four := three.erase (Finmap.mem_erase.mpr ⟨lc,Finmap.mem_erase.mpr
    ⟨ln,Finmap.mem_erase.mpr ⟨li,ml⟩⟩⟩)
  refine ⟨t,(Step.sound _ 0 ev).1.mono (by decide) le_rfl,four,?_,?_⟩
  · have n := Finset.card_erase_add_one (Finmap.mem_keys.mpr (mem mi))
    have q := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨ni,Finmap.mem_keys.mpr (mem mn)⟩)
    have w := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨cn,Finset.mem_erase.mpr
      ⟨ci,Finmap.mem_keys.mpr (mem mc)⟩⟩)
    have z := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨lc,Finset.mem_erase.mpr
      ⟨ln,Finset.mem_erase.mpr ⟨li,Finmap.mem_keys.mpr (mem ml)⟩⟩⟩)
    simp only [t,Store.size,stripped,Anchors.rest,Finmap.keys_erase]
    omega
  intro j hj
  simp [t,v,Store.put,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]

end DCH.Unified.Merger.SpineFront
