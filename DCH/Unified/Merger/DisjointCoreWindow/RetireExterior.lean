module
public import DCH.Unified.Merger.DisjointCoreWindow.RetirePreserve
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open CutList SideQueue ArchivePath Scrubbing

variable {s t v : Store R_win 10} {x data : Data} {g h k old f : Heap} {zs : List SiteData}
  {r : ℕ} {b flip : Bool} {I J : Inputs} {K G : Finset Point} {p : Point} {xs : List Point}
  {u u' : Name} {a : Anchors} {lo hi : Loc}

theorem cut_subset (e : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v s)
    (d : Bool) : (data.cuts d).flatMap Cut.ids ⊆ (x.cuts false ++ x.cuts true).flatMap Cut.ids := by
  obtain ⟨gone,eq⟩ : ∃ gone, data.cuts d = (retainedCuts x b gone d).map (scrubCut v) := by
    cases flip
    · change ReplacementSides _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ at e
      obtain ⟨_,_,_,_,_,_,_,_,lanes,_⟩ := e.result
      exact ⟨_,lanes.cuts_eq d⟩
    obtain ⟨_,dem⟩ : u' = u ∧ DemotionSides r I J K G b p xs u f x data a lo hi zs v s := e
    obtain ⟨_,_,_,_,_,_,lanes,_⟩ := dem.result
    exact ⟨_,lanes.cuts_eq d⟩
  rw [eq]
  intro i m
  obtain ⟨_,mc,hit⟩ := List.mem_flatMap.mp m
  obtain ⟨c,n,rfl⟩ := List.mem_map.mp mc
  exact List.mem_flatMap.mpr ⟨c,Cut.both (retained_mem.mp n).1,hit⟩

theorem Reclaimed.decks (log : Reclaimed s t g k (side zs b) b)
    (e : EditSides r I J K G b flip p xs u u' f x data a lo hi zs v s)
    (graph : Graph x r old) (route : Routed x v s h g zs)
    (decks : ∀ d, Deck g r d (data.cuts d)) (d : Bool) : Deck k r d (data.cuts d) := by
  have sub : (side zs b).flatMap SiteData.ids ⊆ x.both.flatMap SiteData.ids :=
    List.Subset.trans (queue_sub route) (List.filter_sublist.flatMap SiteData.ids).subset
  obtain ⟨root,nd⟩ := List.nodup_cons.mp graph.unique
  apply (decks d).move
  · intro i m
    exact log.localKeep i fun n => (List.nodup_append.mp nd).2.2 _
      (List.mem_append_right _ (cut_subset e d m)) _ (sub n) rfl
  obtain ⟨_,rd,field⟩ := (decks d).header
  exact ⟨_,(log.localKeep _ fun m => root (List.mem_append_right _ (sub m))).trans rd,field⟩

theorem side_twice (zs : List SiteData) (d j : Bool) :
    side (side zs d) j = if j = d then side zs d else [] := by
  induction zs with
  | nil => simp [side]
  | cons z zs ih =>
    by_cases e : z.polarity = d
    · rw [side_cons,ite_eq_left e,side_cons,ih]
      have pol : (reset z).polarity = d := e
      by_cases same : j = d
      · simp only [same,pol,ite_true];rfl
      simp [pol,same,Ne.symm same]
    rw [side_cons,ite_eq_right e,ih]

theorem Reclaimed.activate (log : Reclaimed s t g k (side zs b) b)
    (route : Routed x v s h g zs) :
    ∃ y, (SideQueue.activate (!b)).Runs t y 33 t.size ∧ y.heap = t.heap ∧
      Active t y (side zs (!b)) (!b) := by
  apply activate_runs
  intro d
  rw [side_twice]
  by_cases same : d = !b
  · rw [ite_eq_left same,same,log.regs _ (by cases b <;> decide),route.heads]
  rw [ite_eq_right same,show d = b by cases d <;> cases b <;> first | rfl | contradiction]
  exact log.clear

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
