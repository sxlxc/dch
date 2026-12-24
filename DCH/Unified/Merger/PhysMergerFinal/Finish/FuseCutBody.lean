module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseCutPort
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecCutLayers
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

open GraphRows
variable {tab : IncidentTable} {placedHeap : Heap} {job : Job} {j : Fin 10}

theorem link_fields {xs : List ℕ} (fw : ArchivePath.Walk h 2 xs)
    (bw : ArchivePath.Walk h 7 xs.reverse) (hi : i < xs.length)
    (read : h.lookup xs[i] = some row) :
    row 2 = DisjointCore.next xs i ∧ row 7 = DisjointCore.prev xs i := by
  have split := List.take_append_drop i xs
  rw [List.drop_eq_getElem_cons hi] at split
  rw [←split] at fw bw
  rw [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at bw
  obtain ⟨_,lk₁,next⟩ := fw.head
  obtain ⟨_,lk₂,prev⟩ := bw.head
  cases Option.some.inj (lk₁.symm.trans read)
  cases Option.some.inj (lk₂.symm.trans read)
  exact ⟨by simpa only [DisjointCore.next,DisjointCore.front,List.head?_drop] using next,
    by simpa only [DisjointCore.prev,DisjointCore.front,List.head?_reverse] using prev⟩

theorem Links.fields (a : Links h root b cs) (hi : i < cs.length)
    (read : h.lookup cs[i].addr = some row) :
    row 2 = DisjointCore.next (cs.map Cut.addr) i ∧
      row 7 = DisjointCore.prev (cs.map Cut.addr) i := by
  apply link_fields a.forward a.backward (by simpa)
  rw [List.getElem_map]
  exact read

theorem cutRead (nd : (x.ids root).Nodup) (mc : c ∈ x.cuts b) (mi : i ∈ c.ids)
    (sub : us.map Loc.cache ⊆ x.all.map Loc.cache) (lk : g.lookup i = some row) :
    (GraphRows.body x (repinned job us g)).lookup i = some (GraphRows.rewind x i row) := by
  have off : i ∉ (anchors us).map Loc.cache := fun n =>
    cut_not_cache nd mc mi (sub (List.map_subset _ anchors_subset n))
  have rd : (repinned job us g).lookup i = some row := (putPins_off off).trans lk
  rw [GraphRows.body,mapped_read _ (cut_body mc mi) rd,GraphRows.stripped,
    ite_eq_right (cut_not_addr nd mc mi)]

theorem cutRestored (nd : (x.ids root).Nodup) (mc : c ∈ x.cuts b)
    (lk : g.lookup c.addr = some row) (bank : CutBank x g)
    (zero : row 0 = .ptr c.left.cache) (one : row 1 = .ptr c.right.cache) :
    GraphRows.rewind x c.addr row = cutRow c (row 7) (row 2) := by
  obtain ⟨_,rd,fields⟩ := bank b c mc
  cases Option.some.inj (rd.symm.trans lk)
  funext j
  have off (j : Fin 10) : GraphRows.port x c.addr j ↔ j = 8 ∨ j = 9 := cut_port nd mc
  fin_cases j <;> simp [GraphRows.rewind,off,cutRow,zero,one]
  · exact fields 3 (by decide) (by decide)
  · exact fields 4 (by decide) (by decide)
  · exact fields 5 (by decide) (by decide)
  exact fields 6 (by decide) (by decide)

theorem AdjacentRun.Processed.layers
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h)
    (sub : us ⊆ x.lane d) (b : Bool) :
    Codec.CutLayers (GraphRows.body dst (repinned job us g)) (dst.cuts b) := by
  have inc : us.map Loc.cache ⊆ dst.all.map Loc.cache := by
    rw [a.all,List.map_map]
    exact List.map_subset Loc.cache (subAll sub)
  have bank := p.bank live.graph.unique sub (original_bank live ov)
  intro i hi
  have mc := List.getElem_mem hi
  obtain ⟨_,_,_,⟨l,r⟩,row,rd,zero,one,_⟩ := p.state.guards b _ mc
  have at_ := (p.links b).fields hi rd
  have read {j : ℕ} {q : Row} (m : j ∈ ((dst.cuts b)[i]).ids) (lk : g.lookup j = some q) :=
    cutRead (job:=job) p.state.unique mc m inc lk
  refine ⟨?_,?_,?_⟩
  · rw [read (by simp [Cut.ids]) l,rewind_point]
  · rw [read (by simp [Cut.ids]) r,rewind_point]
  rw [read List.mem_cons_self rd,cutRestored p.state.unique mc rd bank zero one,at_.1,at_.2]

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
