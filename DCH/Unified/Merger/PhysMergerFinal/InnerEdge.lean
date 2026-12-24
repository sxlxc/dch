module
public import DCH.Unified.Merger.PhysMergerFinal.Reuse
import Mathlib.Tactic

/-! Recover the stationary edge of an archived crossing. The low
descriptor stores the right vertex and the high descriptor stores
the left vertex. The neighboring locator is one pointer away. -/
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

private theorem adjacent_locs {lane : List Loc} {τ : Params} {S : Finset Point}
    {p q : Point} (chain : ChainAt lane τ S) (adj : Adjacent (upperVertices S) p q) :
    ∃ l r : Loc, (∃ pre post, lane = pre ++ l :: r :: post) ∧
      l.eval τ = p ∧ r.eval τ = q := by
  obtain ⟨i,hi,rfl⟩ := chain.all (upperVertices_subset _ adj.1)
  obtain ⟨j,hj,rfl⟩ := chain.all (upperVertices_subset _ adj.2.1)
  have lt : i < j := by
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact lt
    · exact (lt_irrefl _ adj.2.2.1).elim
    exact (adj.2.2.1.asymm (chain.lt hj hi gt)).elim
  have eq : j = i+1 := by
    by_contra ne
    have next := chain.edge (i:=i) (by omega)
    exact (chain.lt (i:=i+1) (by omega) hj (by omega)).not_ge
      (adj.2.2.2 _ next.2.1 next.2.2.1)
  subst j
  refine ⟨lane[i],lane[i+1],⟨lane.take i,lane.drop (i+2),?_⟩,rfl,rfl⟩
  rw [←List.drop_eq_getElem_cons hj,←List.drop_eq_getElem_cons hi,List.take_append_drop]

private theorem loc_unique {lane : List Loc} {τ : Params} {S : Finset Point}
    {a b : Loc} (chain : ChainAt lane τ S) (ma : a ∈ lane) (mb : b ∈ lane)
    (same : a.eval τ = b.eval τ) : a = b := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp ma
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp mb
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((chain.lt hi hj lt).ne (congrArg Prod.fst same)).elim
  · rfl
  exact ((chain.lt hj hi gt).ne (congrArg Prod.fst same.symm)).elim

theorem Work.bound_sources (w : Work r I J K G u b flip p xs h f s out)
    (mem : z ∈ stream false w.hist) :
    z.lo.vertex ∈ w.x.all ∧ z.hi.vertex ∈ w.x.all := by
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  obtain ⟨_,batch⟩ := order.opened
  obtain ⟨_,old,_,_,_,_,ch,_⟩ := batch.source mem
  obtain ⟨orig,m,rfl⟩ := List.mem_map.mp old
  have src := (e.live orig ((collect e.rows).symm.subset (List.mem_append_left _ m))).2
  rw [ch.bounds.1,ch.bounds.2]
  exact ⟨src.lo.1,src.hi.1⟩

include a

theorem Enclosed.includes_ext : CertRefine.Seed.Contains w.ext t.heap := by
  obtain ⟨_,_,sp,part,_⟩ := a.frame
  intro i row rd
  apply (swapSplit sp).read
  apply (swapSplit part).read
  rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)]
  exact rd

theorem Enclosed.inner_edge :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side (!b)).toFinset
      let V := ((painted τ I K).side b).toFinset
      let H := w.x.family τ b
      ∀ z ∈ stream false w.hist, ∀ (high : Bool) (e : EdgeEquality S V H),
        let d := if high then z.hi else z.lo
        d.matches τ high (.equality e) →
        ∃ l r : Loc, (∃ pre post, w.data.lane (!b) = pre ++ l :: r :: post) ∧
          d.vertex = (if high then l else r) ∧ l.eval τ = e.l ∧ r.eval τ = e.r ∧
          Access.Cache t.heap l ∧ Access.Cache t.heap r ∧
          (∃ row, t.heap.lookup l.addr = some row ∧ row 1 = .ptr r.addr ∧ row 2 = .ptr l.cache) ∧
          (∃ row, t.heap.lookup r.addr = some row ∧ row 3 = .ptr l.addr ∧ row 2 = .ptr r.cache) := by
  filter_upwards [w.ordered] with τ ready
  obtain ⟨input,_⟩ := ready
  intro S V H z mem high e d match_
  have at_ : d.vertex.eval τ = (if high then e.l else e.r) := match_.2.1
  have here : d.vertex.eval τ ∈ S := by
    rw [at_]
    split
    · exact upperVertices_subset _ e.edge.1
    exact upperVertices_subset _ e.edge.2.1
  have old : d.vertex ∈ w.x.all := by
    obtain ⟨lo,hi⟩ := w.bound_sources mem
    unfold d
    split <;> assumption
  have lane : d.vertex ∈ w.data.lane (!b) := by
    rw [w.post.model.other]
    have other : d.vertex ∉ w.x.lane b := by
      intro bad
      have hit := List.mem_map_of_mem (f:=Loc.eval τ) bad
      rw [show (w.x.lane b).map (Loc.eval τ) = _ from (input.cert.directions b).source] at hit
      exact Finset.disjoint_left.mp input.fr.oldDis here (List.mem_toFinset.mpr hit)
    cases b <;> simp only [Data.all,List.mem_append,Bool.not_false,Bool.not_true] at old ⊢ <;> tauto
  have chain : ChainAt (w.data.lane (!b)) τ S := input.chains _
  obtain ⟨l,r,⟨pre,post,seq⟩,left,right⟩ := adjacent_locs chain e.edge
  have ml : l ∈ w.data.lane (!b) := by simp [seq]
  have mr : r ∈ w.data.lane (!b) := by simp [seq]
  have fixed : d.vertex = if high then l else r := by
    apply loc_unique chain lane
    · split <;> assumption
    simp [at_,apply_ite (Loc.eval τ),left,right]
  have pin := front_pinned w.post a.includes_ext (!b)
  have cache := front_cache w.post a.includes_ext (!b)
  obtain ⟨lo,rd,next,pay,_⟩ := pin.links _ _ _ seq
  have other : w.data.lane (!b) = (pre ++ [l]) ++ r :: post := by simpa using seq
  obtain ⟨hi,rd',_,pay',prev,_⟩ := pin.links _ _ _ other
  refine ⟨l,r,⟨pre,post,seq⟩,fixed,left,right,cache _ ml,cache _ mr,
    ⟨lo,rd,next,pay⟩,hi,rd',?_,pay'⟩
  simpa [Direct.last,DCH.Unified.JoinDelete.optPtr] using prev

end DCH.Unified.Merger.PhysMergerFinal.Start
