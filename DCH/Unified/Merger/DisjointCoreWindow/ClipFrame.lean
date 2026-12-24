module
public import DCH.Unified.Merger.DisjointCoreWindow.CenterClip
public import DCH.Unified.Merger.DisjointCoreWindow.CursorBatch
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

open SymbolicApply Scrubbing
variable {s t : Store R_win 10} {x : Data} {r : ℕ} {a : Anchors} {lo hi : Loc}
  {core h f : Heap} {alive b : Bool} {B : Inputs} {params : Params} {view : SpliceView}
  {U : Finset Point} {c : Cut}
open WindowQueue

variable {g : Heap} {gone : Finset Cut} {zs : List SiteData}

theorem Clipped.site (clip : Clipped r x b gone s t core g) (graph : Graph x r h)
    {i : ℕ} (m : i ∈ x.both.flatMap SiteData.ids) : g.lookup i = core.lookup i := by
  obtain ⟨root,nd⟩ := List.nodup_cons.mp graph.unique
  apply clip.away
  · exact fun e => root (List.mem_append_right _ (e ▸ m))
  intro hit
  have sub : x.cuts b ⊆ x.cuts false ++ x.cuts true := by
    cases b
    · exact List.subset_append_left ..
    exact List.subset_append_right ..
  obtain ⟨c,mc,n⟩ := List.mem_flatMap.mp hit
  exact (List.nodup_append.mp nd).2.2 _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨_,sub mc,n⟩)) _ m rfl

theorem Clipped.archives (clip : Clipped r x b gone s t core g) (graph : Graph x r h)
    (paths : Chains core (exteriorIds s x)) : Chains g (exteriorIds s x) := by
  have same (d) (i) (m : i ∈ exteriorIds s x d) : g.lookup i = core.lookup i := by
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    have sub : z ∈ x.archive d := (List.mem_filter.mp mz).1
    have mem : z ∈ x.both := by cases d <;> simp [Data.both,sub]
    exact clip.site graph (List.mem_flatMap.mpr ⟨z,mem,by simp [SiteData.ids]⟩)
  exact ⟨fun d => ⟨(paths.path d).1.move (fun i m _ rd => ⟨_,(same d i m).trans rd,rfl⟩),
    (paths.path d).2.move (fun i m _ rd => ⟨_,(same d i (List.mem_reverse.mp m)).trans rd,rfl⟩)⟩,
    paths.unique⟩

theorem Clipped.queue (clip : Clipped r x b gone s t core g) (graph : Graph x r h)
    (rows : Rows core zs) (perm : zs.Perm (queueSites x s)) : Rows g zs := by
  apply Cursor.moveRows rows
  intro i m
  apply clip.site graph
  have mem := (perm.flatMap_right Cursor.keys).mem_iff.mp m
  rw [queueSites,List.flatMap_map] at mem
  exact (Cursor.subkeys x.both).subset (List.filter_sublist.flatMap Cursor.keys |>.subset mem)

theorem Clipped.tagged {j : PointerBridgeSearch.Links} {lane : List Loc}
    (clip : Clipped r x b gone s t core g)
    (a₀ : Ready r x a lo hi s core) (part : Split s.heap core f) (final : Split t.heap g f)
    (header : ∃ row, core.lookup r = some row ∧ ∀ n, row 0 ≠ .scalar n)
    (path : TaggedLane.Tagged s.heap lane j) : TaggedLane.Tagged t.heap lane j := by
  refine ⟨path.toLayout,fun i lt => ?_⟩
  have read {i : ℕ} {row : Row} {n : ℝ} (rd : s.heap.lookup i = some row)
      (val : row 0 = .scalar n) (ptr : row 7 ≠ .nil) : t.heap.lookup i = some row := by
    by_cases m : i ∈ core
    · obtain ⟨w,lk⟩ := Finmap.mem_iff.mp m
      obtain rfl := Option.some.inj (rd.symm.trans (part.read lk))
      apply final.read
      refine (clip.away i ?_ ?_).trans lk
      · rintro rfl
        obtain ⟨_,e,d⟩ := header
        cases e.symm.trans lk
        exact d n val
      intro hit
      rw [← cleaned_ids x s b] at hit
      obtain ⟨c,mc,n⟩ := List.mem_flatMap.mp hit
      obtain ⟨p,q,e⟩ := (a₀.both b).payload _ mc
      obtain ⟨l,u⟩ := (a₀.both b).points _ mc
      simp only [Cut.ids,List.mem_cons,List.not_mem_nil,or_false] at n
      rcases n with rfl|rfl|rfl
      · cases e.symm.trans lk
        change Word.ptr c.left.cache = Word.scalar _ at val
        contradiction
      · cases l.symm.trans lk;exact ptr rfl
      cases u.symm.trans lk;exact ptr rfl
    rw [part.eq,Finmap.lookup_union_right m] at rd
    rw [final.eq,Finmap.lookup_union_right (fun e => final.sep _ e (Finmap.mem_of_lookup_eq_some rd)),rd]
  exact read (path.nodeRow i lt) rfl (by rw [TaggedBridgeSearch.taggedRow,Function.update_self];simp)

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
