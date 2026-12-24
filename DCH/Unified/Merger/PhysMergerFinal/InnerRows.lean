module
public import DCH.Unified.Merger.PhysMergerFinal.InnerEdge
import Mathlib.Tactic

/-! The worklist and cursor writes leave the descriptor rows in place.
The two outer references of an equality refer to the old edited lane. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work r I J K G u b flip p xs h f s out} (a : Enclosed w t) {z : SiteData}

open CutList

theorem Work.line_sources (w : Work r I J K G u b flip p xs h f s out)
    (mem : z ∈ stream false w.hist) {l : Line} (hit : l ∈ z.lo.line ∨ l ∈ z.hi.line) :
    l.a ∈ w.x.all ∧ l.b ∈ w.x.all := by
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  obtain ⟨_,batch⟩ := order.opened
  obtain ⟨_,old,_,_,_,_,ch,_⟩ := batch.source mem
  obtain ⟨orig,m,rfl⟩ := List.mem_map.mp old
  have src := (e.live orig ((collect e.rows).symm.subset (List.mem_append_left _ m))).2
  rw [ch.bounds.1,ch.bounds.2] at hit
  rcases hit with lo|hi
  · obtain ⟨ma,mb,_⟩ := src.lo.2.2 _ lo
    exact ⟨ma,mb⟩
  obtain ⟨ma,mb,_⟩ := src.hi.2.2 _ hi
  exact ⟨ma,mb⟩

theorem Work.outer_edge (w : Work r I J K G u b flip p xs h f s out) :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side (!b)).toFinset
      let V := ((painted τ I K).side b).toFinset
      let H := w.x.family τ b
      ∀ z ∈ stream false w.hist, ∀ (high : Bool) (e : EdgeEquality S V H),
        let d := if high then z.hi else z.lo
        d.matches τ high (.equality e) →
        ∃ line ∈ d.line, line.a ∈ w.x.lane b ∧ line.b ∈ w.x.lane b ∧
          Adjacent (upperVertices V) (line.a.eval τ) (line.b.eval τ) ∧
          e.point ∈ segment ℝ (line.a.eval τ) (line.b.eval τ) := by
  filter_upwards [w.ordered] with τ ready
  obtain ⟨input,_⟩ := ready
  intro S V H z mem high e d match_
  obtain ⟨_,_,line,m,adj,pt⟩ := match_
  have hit : line ∈ z.lo.line ∨ line ∈ z.hi.line := by
    unfold d at m
    split at m <;> tauto
  obtain ⟨ma,mb⟩ := w.line_sources mem hit
  have lane (v : Loc) (old : v ∈ w.x.all) (at_ : v.eval τ ∈ upperVertices V) :
      v ∈ w.x.lane b := by
    have other : v ∉ w.x.lane (!b) := by
      rw [←w.post.model.other]
      intro bad
      have chain : ChainAt (w.data.lane (!b)) τ S := input.chains _
      have here : v.eval τ ∈ S := by
        rw [←chain.full,List.mem_toFinset]
        exact List.mem_map_of_mem bad
      exact Finset.disjoint_left.mp input.fr.oldDis here (upperVertices_subset _ at_)
    cases b <;> simp only [Data.all,List.mem_append,Bool.not_false,Bool.not_true] at old other <;> tauto
  exact ⟨line,m,lane _ ma adj.1,lane _ mb adj.2.1,adj,pt⟩

include a

theorem Enclosed.bound_rows (mem : z ∈ stream false w.hist) :
    ∃ east west,
      t.heap.lookup z.lo.addr = some (boundRow z.lo east) ∧
      t.heap.lookup z.hi.addr = some (boundRow z.hi west) := by
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  obtain ⟨_,batch⟩ := order.opened
  obtain ⟨_,_,_,_,_,_,_,placed⟩ := batch.source mem
  obtain ⟨_,_,rd,_⟩ := placed.rows
  have full : z ∈ w.sites := (collect w.hist).symm.subset (List.mem_append_left _ mem)
  have log := a.writes.stamped
  rw [w.heap] at log
  have sep := (List.nodup_append.mp ((split_all _).nodup_iff.mp w.unique)).2.2
  have keep (i) (mi : i ∈ contentKeys z) : t.heap.lookup i = w.v.heap.lookup i := by
    have off : i ∉ w.addresses := by
      intro collision
      obtain ⟨u,mu,eq⟩ := List.mem_map.mp collision
      exact sep _ (List.mem_flatMap.mpr ⟨u,mu,List.mem_cons_self⟩) _
        (List.mem_flatMap.mpr ⟨z,full,mi⟩) eq
    rw [log.away _ off]
    have in_y : i ∈ w.y.heap := by
      rw [w.frame.eq,Finmap.mem_union]
      left
      rw [←Finmap.mem_keys,w.keys,List.mem_toFinset]
      exact (split_all _).mem_iff.mpr
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,full,mi⟩))
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp in_y
    exact ((swapSplit w.patch).read lk).trans (lk.symm.trans
      (order.order.away _ (by rw [←order.ids];exact off)))
  rw [keep z.lo.addr (by simp [contentKeys]),keep z.hi.addr (by simp [contentKeys])]
  exact ⟨_,_,rd.lo,rd.hi⟩

end DCH.Unified.Merger.PhysMergerFinal.Start
