module
public import DCH.Unified.Merger.DisjointCoreWindow.ProbeBank
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

open DCH.JoinDelete.Physical (Directory)
open Scrubbing

variable {D : Directory} {r cost : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f : Heap} {s v t : Store R_win 10}
  {pkt : Word} {x : Data} {a : Anchors} {lo hi : Loc} {zs : List SiteData}
open TaggedLane SymbolicApply

theorem queued_cache
    (out : CleanSplice D r I K u cost b p xs J G flip pkt h f x a lo hi v)
    (q : Queued x r b flip a lo hi v t f zs)
    {z : Loc} (m : z ∈ x.all) (ne : z ≠ a.pivot) :
    t.heap.lookup z.cache = some (cached z) := by
  obtain ⟨_,_,y,w,saved,tab,st,_,joined,_⟩ := out.state
  obtain ⟨_,_,_,_,ready,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,log,idx,det,_⟩ := st.history
  have sub : [lo,a.pivot,hi] ⊆ x.all := fun _ e => inAll (anchor_lane ready.near e)
  have mp := sub (by simp : a.pivot ∈ [lo,a.pivot,hi])
  have mz := cache_key m
  have tag := tag_lane live log mz
  have lk : w.lookup z.cache = some (cached z) :=
    (det.same _ (lane_away live.graph _ mz).1 (lane_away live.graph _ mz).2).trans
      ((idx.other _ tag).trans ((log.lane live mz).trans
        (live.placed.cache _ (List.mem_toFinset.mpr m))))
  have diff : z.cache ≠ (tab a.pivot).addr := by
    intro e;rw [e,tag_incident live log mp] at tag;contradiction
  have off (d) (md : d ∈ [lo,a.pivot,hi]) : Avoids z.cache (pins d) :=
    ⟨(live.graph.separate (sub md) m).1.symm,(node_apart live.graph m (sub md)).2⟩
  have cache := ((live.graph.separate m mp).2 ne).2
  have loc := (live.graph.separate mp m).1.symm
  have node := (node_apart live.graph m mp).2
  apply q.preserve _ (.inr (by intro i;change Word.ptr z.addr ≠ Word.scalar i;simp))
  cases flip
  · have att : Attached D b xs lo hi (stripped a (tab a.pivot) w) (saved ∪ f)
        (mainBank y) (mainBank v) := joined.result
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,part,_,ends,sp⟩ := att.layout
    have eq : (stripped a (tab a.pivot) w).lookup z.cache = some (cached z) := by
      rw [stripped,Anchors.rest,Finmap.lookup_erase_ne loc,Finmap.lookup_erase_ne cache,
        Finmap.lookup_erase_ne node,Finmap.lookup_erase_ne diff,lk]
    exact sp.read ((attached_away ends (off lo (by simp)) (off hi (by simp))
      (fun hit => part.sep _ hit (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some eq))))).trans eq)
  obtain ⟨_,_,_,sp,_⟩ := joined.result
  apply sp.read
  rw [lowerRows,Finmap.lookup_insert_of_ne _ node,Finmap.lookup_insert_of_ne _ cache,lk]

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
