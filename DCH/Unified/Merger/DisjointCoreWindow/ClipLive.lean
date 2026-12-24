module
public import DCH.Unified.Merger.DisjointCoreWindow.ClipSafety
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
open TaggedLane
variable {core g saved : Heap} {gone : Finset Cut} {d : Bool} {z : Loc}

theorem incident_off {k h g a tab dead} (live : LiveGraph x r h g a)
    (log : ReleaseLog x g a ∅ k tab dead) (m : z ∈ x.all) :
    (tab z).addr ∉ (x.cuts b).flatMap Cut.ids := by
  intro hit
  obtain ⟨c,mc,n⟩ := List.mem_flatMap.mp hit
  apply log.fresh live z m
  rw [← Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
  exact .tail _ (List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,Cut.both mc,n⟩)))

theorem Clipped.keep {i : ℕ} {row : Row} (clip : Clipped r x b gone s t core g)
    (sp : Split s.heap core f) (part : Split t.heap g f) (off : i ≠ r)
    (away : i ∉ (x.cuts b).flatMap Cut.ids) (rd : s.heap.lookup i = some row) :
    t.heap.lookup i = some row := by
  by_cases m : i ∈ core
  · obtain ⟨_,lk⟩ := Finmap.mem_iff.mp m
    exact part.read ((clip.away _ off away).trans (lk.trans ((sp.read lk).symm.trans rd)))
  rw [sp.eq,Finmap.lookup_union_right m] at rd
  rw [part.eq,Finmap.lookup_union_right (fun e => part.sep _ e (Finmap.mem_of_lookup_eq_some rd)),rd]

theorem Clipped.lane {k : Heap} {i : ℕ} {row : Row} (clip : Clipped r x b gone s t core g)
    (sp : Split s.heap core f) (part : Split t.heap g f) (graph : Graph x r k)
    (mem : i ∈ laneIds x) (rd : s.heap.lookup i = some row) : t.heap.lookup i = some row := by
  refine clip.keep sp part (lane_away graph _ mem).1 ?_ rd
  have sub : x.cuts b ⊆ x.cuts false ++ x.cuts true := by
    cases b
    · exact List.subset_append_left ..
    exact List.subset_append_right ..
  have nd := (List.nodup_append.mp (List.nodup_cons.mp graph.unique).2).1
  exact fun hit => (List.nodup_append.mp nd).2.2 _ mem _ (by
    obtain ⟨c,mc,n⟩ := List.mem_flatMap.mp hit;exact List.mem_flatMap.mpr ⟨_,sub mc,n⟩) rfl

theorem Clipped.old_live (out : CleanSplice D r I K u cost b p xs J G false pkt h f x a lo hi v)
    (q : Queued x r b false a lo hi v s f zs) (clip : Clipped r x b gone s t core g)
    (sp : Split s.heap core (saved ∪ f)) (part : Split t.heap g (saved ∪ f))
    (mz : z ∈ x.all) (ne : z ≠ a.pivot) : Live t.heap z := by
  obtain ⟨w,_,y,k,aux,tab,st,_,joined,_⟩ := out.state
  obtain ⟨_,_,_,_,prep,_⟩ := st.stage.history
  obtain ⟨_,_,_,_,_,_,_,live,log,_⟩ := st.history
  have mp := inAll (anchor_lane prep.near (by simp : a.pivot ∈ [lo,a.pivot,hi]))
  obtain ⟨_,⟨locRow_,loc,inc,cut⟩,rec_⟩ := (old_rows st).2.2 z mz
  have att : Attached D b xs lo hi (stripped a (tab a.pivot) k) (aux ∪ f)
      (mainBank y) (mainBank v) := joined.result
  obtain ⟨_,_,_,_,patch,e,_,_,_,_,_,split,_,_,built⟩ := att.layout
  have tag := tag_incident live log mz
  have src := tag_lane live log (loc_key mz)
  have off : z.addr ≠ (tab a.pivot).addr := by
    intro eq;rw [eq,tag_incident live log mp] at src;contradiction
  have lk : (stripped a (tab a.pivot) k).lookup z.addr = some locRow_ := by
    rw [stripped,Anchors.rest,Finmap.lookup_erase_ne ((live.graph.separate mz mp).2 ne).1,
      Finmap.lookup_erase_ne (live.graph.separate mz mp).1,Finmap.lookup_erase_ne
      (node_apart live.graph mz mp).1,Finmap.lookup_erase_ne off,loc]
  have miss : z.addr ∉ patch := fun m =>
    split.sep _ m (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some lk)))
  obtain ⟨_,rd,six,seven⟩ := stable_link (a:=pins lo) (b:=pins hi) (e:=e)
    _ _ ((Finmap.lookup_union_right miss).trans lk)
  have new_ := q.preserve (built.read rd) (.inr (by simp [six,inc]))
  obtain ⟨_,ex,keep⟩ := joined.outside prep.near
  have sep := tag_index_off live log (tag.trans_ne (by simp))
  have idx := (keep _ (Finmap.mem_of_lookup_eq_some rec_) sep.1
    (.inr (tag_incident_inj live log mz mp ne))).trans rec_
  have row := q.preserve (ex.read idx) (.inr (by
    intro n
    change optPtr ((scrubIncident w (tab z)).hitSites 0) ≠ Word.scalar n
    cases (scrubIncident w (tab z)).hitSites 0 <;> simp [optPtr]))
  refine ⟨⟨_,clip.lane sp part live.graph (cache_key mz) (queued_cache out q mz ne),rfl⟩,
    scrubIncident w (tab z),⟨_,clip.lane sp part live.graph (loc_key mz) new_,
      six.trans inc,seven.trans cut⟩,clip.keep sp part (fun eq => sep.2 (.inl eq)) ?_ row⟩
  exact incident_off live log mz

end CutList
end DCH.Unified.Merger.DisjointCoreWindow
