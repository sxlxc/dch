module
public import DCH.Unified.Merger.DisjointCoreWindow.SideFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace SideQueue

open CutList Scrubbing

variable {x : Data} {h g f old : Heap} {s t : Store R_win 10} {zs : List SiteData} {r : ℕ}
  {b flip : Bool} {a : Anchors} {gone : Finset Cut}

theorem headers (perm : zs.Perm (queueSites x s)) (i : ℕ) :
    i ∈ zs.map SiteData.addr ↔ i ∈ x.both.map SiteData.addr ∧ selected s i := by
  rw [(perm.map _).mem_iff,queue_addresses]
  simp only [extracted,List.mem_map,List.mem_filter,decide_eq_true_eq]
  constructor
  · rintro ⟨z,⟨m,sel⟩,rfl⟩;exact ⟨⟨_,m,rfl⟩,sel⟩
  rintro ⟨⟨z,m,rfl⟩,sel⟩;exact ⟨z,⟨m,sel⟩,rfl⟩

theorem Rewired.archives (log : Rewired h g zs) (perm : zs.Perm (queueSites x s))
    (before : Chains h (exteriorIds s x)) : Chains g (exteriorIds s x) := by
  have eq (d i) (m : i ∈ exteriorIds s x d) : g.lookup i = h.lookup i := by
    apply log.away
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    exact fun hit => of_decide_eq_true (List.mem_filter.mp mz).2 ((headers perm _).mp hit).2
  refine ⟨fun d => ⟨(before.path d).1.move ?_,(before.path d).2.move ?_⟩,before.unique⟩
  · exact fun i m _ rd => ⟨_,(eq _ _ m).trans rd,rfl⟩
  exact fun i m _ rd => ⟨_,(eq _ _ (List.mem_reverse.mp m)).trans rd,rfl⟩

theorem Rewired.decks (log : Rewired h g zs) (perm : zs.Perm (queueSites x s))
    (graph : Graph x r old) (idx : Indices x b flip a r gone s h) (d : Bool) :
    Deck g r d ((retainedCuts x b gone d).map (scrubCut s)) := by
  have sites (i) (m : i ∈ zs.map SiteData.addr) : i ∈ x.both.flatMap SiteData.ids := by
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp ((headers perm _).mp m).1
    exact List.mem_flatMap.mpr ⟨u,mu,by simp [SiteData.ids]⟩
  obtain ⟨root,nd⟩ := List.nodup_cons.mp graph.unique
  apply (idx.decks d).move
  · intro i m
    obtain ⟨_,mu,n⟩ := List.mem_flatMap.mp m
    obtain ⟨c,mc,rfl⟩ := List.mem_map.mp mu
    exact log.away _ fun hit => (List.nodup_append.mp nd).2.2 _
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c,Cut.both (retained_mem.mp mc).1,n⟩)) _ (sites _ hit) rfl
  obtain ⟨_,lk,hd⟩ := (idx.decks d).header
  exact ⟨_,(log.away r (fun e => root (List.mem_append_right _ (sites _ e)))).trans lk,hd⟩

theorem Rewired.indices (log : Rewired h g zs) (perm : zs.Perm (queueSites x s))
    (graph : Graph x r old) (idx : Indices x b flip a r gone s h)
    (part : Split s.heap h f) (final : Split t.heap g f) :
    Indices x b flip a r gone {s with heap := t.heap} g := by
  obtain ⟨tab,inc⟩ := idx.incidents
  refine ⟨log.decks (s:=s) perm graph idx,idx.cuts,tab,?_⟩
  intro d z m ne
  obtain ⟨u,eq,rd,origin,hits⟩ := inc d z m ne
  refine ⟨u,eq,log.preserve part final rd (.inr ?_),origin,hits⟩
  intro n
  change optPtr (u.hitSites 0) ≠ Word.scalar n
  cases u.hitSites 0 <;> simp [optPtr]

end SideQueue
end DCH.Unified.Merger.DisjointCoreWindow
