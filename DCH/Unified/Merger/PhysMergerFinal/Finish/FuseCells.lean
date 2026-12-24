module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseNodes
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseIndex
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

open Block.Body (read_cache)
open DisjointCoreCreate.Relabel (loc)

theorem AdjacentRun.Processed.location
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h)
    (sub : us ⊆ x.lane d) (free : dst.Unanchored) (mv : v ∈ x.all)
    {w₀ w₁ w₂ w₃ : Word} (old : base.lookup v.addr = some (locRow v w₀ w₁ w₂ w₃))
    {q : Row} (rd : g.lookup v.addr = some q) (mark : q 7 = optPtr (loc a.tags v).shortcut) :
    (GraphRows.body dst (repinned job us g)).lookup v.addr =
      some (locRow (loc a.tags v) w₀ w₁ w₂ w₃) := by
  have nd := live.graph.unique
  have out : v.addr ∉ us.map Loc.cache := by
    intro n
    obtain ⟨u,mu,e⟩ := List.mem_map.mp n
    exact (live.graph.separate mv (subAll sub mu)).1 e.symm
  have present : (repinned job us g).lookup v.addr = some q :=
    (putPins_off (fun n => out (List.map_subset _ anchors_subset n))).trans rd
  obtain ⟨r,lk,eq⟩ := Codec.prior_read live ov
    (live.placed.loc v (List.mem_toFinset.mpr mv) _ old)
  rw [rewind_off (address_off (List.nodup_cons.mp nd).2 mv)] at eq
  subst r
  have nr : v.addr ≠ root := fun e => (List.nodup_cons.mp nd).1 (e ▸ locBody (addrLoc mv))
  have near (j : Fin 10) (neq : j ≠ 7) : q j = pinned (locRow v w₀ w₁ w₂ w₃) (tab v) j :=
    (p.column ⟨awayCuts nd (addrLoc mv),fun e => (nr e).elim,fun _ => neq⟩
      (fun n => (out n).elim)).lookup lk present
  have inD := a.mem_all mv
  have key : v.addr ∈ dst.bodyIds := locBody (addrLoc (v:=loc a.tags v) inD)
  have key' : v.addr ∈ dst.all.map Loc.addr := List.mem_map_of_mem (f:=Loc.addr) (a:=loc a.tags v) inD
  have off : v.addr ∉ Extract.area dst := address_off (v:=loc a.tags v) (List.nodup_cons.mp p.state.unique).2 inD
  rw [GraphRows.body,mapped_read _ key present,GraphRows.stripped,ite_eq_left key',rewind_off off]
  apply congrArg some
  funext j
  by_cases six : j = 6
  · subst j
    rw [Function.update_self]
    simp [locRow,free _ inD,optPtr]
  rw [Function.update_of_ne six]
  by_cases seven : j = 7
  · subst j;simp [locRow,mark]
  rw [near j seven,pinned,Function.update_of_ne six]
  fin_cases j <;> simp [locRow] <;> first | rfl | contradiction

theorem AdjacentRun.Processed.cells
    (p : Processed x (rinse h us) root d us dst g t gone) (a : Relabeled x dst)
    (live : LiveGraph x root base placedHeap tab) (ov : SpineOverlay x placedHeap h)
    (sub : us ⊆ x.lane d) (free : dst.Unanchored)
    (raw : Raw dst root (a.table tab) (repinned job us g)) (b) (i) (hi : i < (dst.lane b).length) :
    let v := (dst.lane b)[i]
    let ids := (dst.lane b).map Loc.addr
    v.side = b ∧ (v.base = none ↔ v.virtual = true) ∧
      (GraphRows.body dst (repinned job us g)).lookup v.cache = some (cacheRow v) ∧
      ∃ s t, dst.hullLinks v s t ∧
        (GraphRows.body dst (repinned job us g)).lookup v.addr =
          some (locRow v (prev ids i) (DisjointCore.next ids i) s t) := by
  have lt : i < (x.lane b).length := by simpa [a.lane] using hi
  have map : (dst.lane b)[i] = loc a.tags (x.lane b)[i] := by simp [a.lane]
  have ids : (dst.lane b).map Loc.addr = (x.lane b).map Loc.addr := by
    rw [a.lane,List.map_map];rfl
  obtain ⟨side,virt,⟨q,rd,_,_,_,_,_,_,mark⟩,_⟩ := (p.state.lanes b).cells i hi
  obtain ⟨_,_,_,s,t,links,old⟩ := (live.graph.lanes b).cells i lt
  refine ⟨side,virt,read_cache raw free (mem_all (List.getElem_mem hi)),s,t,?_,?_⟩
  · dsimp only [Data.hullLinks] at *
    rw [a.hull_addresses,map]
    exact links
  rw [map] at rd mark ⊢
  rw [ids]
  exact p.location a live ov sub free (mem_all (List.getElem_mem lt)) old rd mark

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
