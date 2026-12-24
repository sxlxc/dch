module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecPatchTable
import Mathlib.Tactic

/-! All surviving locator records retain the same incident cell, and each new locator points to a distinct empty cell. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open DisjointCoreFront SpineFront CutList
variable {b flip : Bool} {a : Anchors} {J : Inputs} {G : Finset Point}
  {lo hi : Loc} {pkt : List Point} {y : Data} {τ : Params}

open ArchivePath TaggedLane


open DCH.JoinDelete.Physical (Directory)
open SymbolicApply
variable {D : Directory}

open Extract
variable {p : Point} {k : ℕ}

variable {idx : IncidentRec} {base outer extra patch z : Heap} {tab : IncidentTable}
  {s t : Full} {e : Option Endpoints}


variable {table : IncidentTable}

theorem indexed_transfer {u : IncidentRec} (old : IndexedLoc h v u)
    (read : ∀ i row, h.lookup i = some row → g.lookup i = some row)
    (keep : z.lookup u.addr = g.lookup u.addr) (stable : StableFields g z) : IndexedLoc z v u := by
  obtain ⟨⟨_,lk,a,b⟩,rec_⟩ := old
  obtain ⟨_,rd,c,d⟩ := stable _ _ (read _ _ lk)
  exact ⟨⟨_,rd,c.trans a,d.trans b⟩,keep.trans (read _ _ rec_)⟩

variable (w : Linked root I J K G u b p pkt h g f s t x y a lo hi tab patch vs e)
include w

theorem Linked.indexed (pt : PatchTable patch vs table) (mv : v ∈ y.lane d) :
    IndexedLoc (laneHeap a (tab a.pivot) h patch lo hi e) v (mix vs tab table v) := by
  have join := w.join
  have fresh {v : Loc} (m : v ∈ vs) :
      IndexedLoc (laneHeap a (tab a.pivot) h patch lo hi e) v (table v) := by
    have idx := pt.idx _ m
    have mi := Finmap.mem_of_lookup_eq_some idx.record
    apply indexed_transfer idx (fun _ _ lk => TieBookWrapper.leftRead lk) _ stable_link
    apply join.ends.away (join.new_away mi join.left) (join.new_away mi join.right)
    intro z n
    have sep := (List.nodup_append.mp pt.nd).2.2
    have hit := List.mem_map_of_mem (f:=fun v => (table v).addr) m
    exact ⟨(sep _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map_of_mem n))) _ hit).symm,
      (sep _ (List.mem_append_right _ (List.mem_map_of_mem n)) _ hit).symm⟩
  rcases w.parts mv with ⟨m,ne⟩|⟨_,m⟩
  · have mz := inAll m
    rw [mix,ite_eq_right (w.apart mz)]
    obtain ⟨_,_,live,ov⟩ := w.graph
    obtain ⟨_,_,_,_,_,_,post⟩ := w.inside.slab
    have mp := inAll (anchor_lane post.near (show a.pivot ∈ [lo,a.pivot,hi] by simp))
    have inc (u) (mu : u ∈ x.all) {i} (mi : i ∈ laneIds x) : (tab u).addr ≠ i :=
      fun e => live.placed.fresh _ (List.mem_toFinset.mpr mu) (e.symm ▸ lane_base live.view mi)
    have same (i) (loc : i ≠ a.pivot.addr) (cache : i ≠ a.pivot.cache)
        (node : i ≠ a.pivot.node) (rec_ : i ≠ (tab a.pivot).addr) :
        (stripped a (tab a.pivot) h).lookup i = h.lookup i := by
      rw [stripped,Anchors.rest,Finmap.lookup_erase_ne loc,Finmap.lookup_erase_ne cache,
        Finmap.lookup_erase_ne node,Finmap.lookup_erase_ne rec_]
    obtain ⟨⟨_,rd,key,cut⟩,record⟩ := post.indexed live.view ov mz
    have cut := cut.resolve_right (fun a => plain_tag live ov mz a.2.2.2)
    obtain ⟨addr,diff⟩ := live.graph.separate mz mp
    have lane := (post.keep _ (List.mem_append_left _ (loc_key mz))).symm
    have stable := (post.exterior.incident _ (index_off live.view mz)).symm
    have old : IndexedLoc (stripped a (tab a.pivot) h) v (tab v) :=
      ⟨⟨_,(same _ (diff ne).1 addr (node_apart live.graph mz mp).1 (inc _ mp (loc_key mz)).symm).trans
        (lane.trans rd),key,cut⟩,
        (same _ (inc _ mz (loc_key mp)) (inc _ mz (cache_key mp)) (inc _ mz (node_key mp))
          (mt (live.placed.inj _ (List.mem_toFinset.mpr mz) _ (List.mem_toFinset.mpr mp)) ne)).trans
            (stable.trans record)⟩
    have off (z) (n : z ∈ remaining x a.pivot) : DisjointCoreWindow.Avoids (tab v).addr (pins z) :=
      ⟨inc _ mz (loc_key (mem_remaining.mp n).1),inc _ mz (node_key (mem_remaining.mp n).1)⟩
    apply indexed_transfer old _ _ stable_link
    · exact fun _ _ lk => (Finmap.lookup_union_right
        (fun hit => join.dis _ hit (Finmap.mem_of_lookup_eq_some lk))).trans lk
    exact join.ends.away (off _ join.left) (off _ join.right)
      (fun _ n => join.old_away (Finmap.mem_of_lookup_eq_some old.record) n)
  rw [mix,ite_eq_left m]
  exact fresh m

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
