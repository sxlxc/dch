module
public import DCH.Unified.Merger.PhysMergerStep.Opposite
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerStep
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp DisjointCoreWindow
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical DisjointCoreTwoPhase Filter
open DisjointCoreWindow.History (Guarded)

open Set Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {tab : CandidateTable V} {bands : List (SiteBand S V H)}

variable {e f : EdgeEquality S V H} {i j : EdgeEquality V S L}

structure ReverseSpan (view : SpliceView) (i j : EdgeEquality V S L) : Prop where
  width : i.point.1 < j.point.1
  pivot : i.r = view.old ∨ j.l = view.old
  empty : ∀ z ∈ upperVertices V, z.1 ∉ Icc i.point.1 j.point.1
  bare : ∀ c : SiteEnd V S L, c.point.1 ∉ Ioo i.point.1 j.point.1

theorem reverse_span (w : Guarded τ S V T H L ss us view l r own)
    (visible : view.old ∈ upperVertices (S ∪ V : Finset Point))
    (hit : SiteBand.reversed (.equality e) (.equality f) ∈ w.faces.part.live.bands)
    (west : i.point = e.point) (east : j.point = f.point) : ReverseSpan view i j := by
  obtain ⟨sound,lo,width,hi⟩ := w.faces.part.live.tiling.restrictions _ hit
  have bounds : w.faces.p.point.1 ≤ i.point.1 ∧ j.point.1 ≤ w.faces.q.point.1 := by
    rw [west,east];exact ⟨lo,hi⟩
  have strict : i.point.1 < j.point.1 := by rw [west,east];exact width
  have neg (x) (hx : x ∈ Ioo i.point.1 j.point.1) :
      roof (UpperChain (discretize V H)) x < roof (UpperChain S) x := by
    rw [west,east] at hx
    exact sound.2.2 x hx
  have wing := Sites.choice_wings w.faces.part w.facts.west w.facts.east w.faces.first w.faces.last
  have within (x) (hx : x ∈ Ioo i.point.1 j.point.1) : x ∈ Icc l.1 r.1 := by
    have off := mt (wing x ⟨bounds.1.trans_lt hx.1,hx.2.trans_le bounds.2⟩) (neg _ hx).not_ge
    exact ⟨le_of_not_gt fun h => off (.inl ⟨l,w.facts.west,h⟩),
      le_of_not_gt fun h => off (.inr ⟨r,w.facts.east,h⟩)⟩
  have left := w.facts.valid.old_left_link w.facts.west
  have right := w.facts.valid.old_right_link w.facts.east
  have l₀ : l.1 < i.point.1 := by
    refine lt_of_le_of_ne (le_of_not_gt fun bad => ?_) (i.no_vertex left.1)
    obtain ⟨x,hx,hy⟩ := exists_between (lt_min strict bad)
    exact (lt_min_iff.mp hy).2.not_ge (within x ⟨hx,(lt_min_iff.mp hy).1⟩).1
  have r₀ : j.point.1 < r.1 := by
    refine lt_of_le_of_ne (le_of_not_gt fun bad => ?_) (j.no_vertex right.2.1).symm
    obtain ⟨x,hx,hy⟩ := exists_between (max_lt strict bad)
    exact (max_lt_iff.mp hx).2.not_ge (within x ⟨(max_lt_iff.mp hx).1,hy⟩).2
  have away : view.old.1 ∉ Ioo i.point.1 j.point.1 :=
    fun h => (neg _ h).asymm (pivot_above w visible)
  have empty (z) (mz : z ∈ upperVertices V) (pos : z.1 ∈ Icc i.point.1 j.point.1) : False := by
    have eq : z.1 = view.old.1 := le_antisymm
      (le_of_not_gt fun h => (pos.2.trans_lt r₀).not_ge
        (w.facts.valid.right_target_covers w.facts.east mz h))
      (le_of_not_gt fun h => (l₀.trans_le pos.1).not_ge
        (w.facts.valid.left_target_covers w.facts.west mz h))
    apply away
    rw [←eq]
    exact ⟨lt_of_le_of_ne pos.1 (i.no_vertex mz).symm,lt_of_le_of_ne pos.2 (j.no_vertex mz)⟩
  refine ⟨strict,?_,empty,?_⟩
  · rcases lt_or_ge i.point.1 view.old.1 with h|h
    · exact .inl (Prod.mk.inj (event_edge_unique upperVertex_x_injective i.edge left
        .finite i.column ⟨l₀,h⟩)).2
    exact .inr (Prod.mk.inj (event_edge_unique upperVertex_x_injective j.edge right
      .finite j.column ⟨h.trans_lt strict,r₀⟩)).1
  intro c pos
  cases c with
  | selected c => exact empty c.origin c.rays.vertex (Ioo_subset_Icc_self pos)
  | equality c =>
    obtain ⟨z,hz⟩ := w.pair.strip.flip.toGeometry.cross west.symm east.symm c
      (Ioo_subset_Icc_self pos)
    have old := (closure_iff_roof.mp (endpoint_mem (.equality z))).2
    change z.point.2 ≤ roof (UpperChain (discretize V H)) z.point.1 at old
    have high := z.height.symm.le.trans old
    rw [hz] at high
    exact (neg _ pos).not_ge high

theorem ReverseSpan.singleton (span : ReverseSpan view i j)
    (cells : HeldSites tab (.equality i) (.equality j)) :
    ∃ c : HeldCell tab (.equality i) (.equality j), stored cells = [⟨_,_,c⟩] := by
  cases cells with
  | done => exact (lt_irrefl _ span.width).elim
  | @step _ b _ hd tl =>
    cases tl with
    | done => exact ⟨hd,rfl⟩
    | step next rest =>
      exact (span.bare b ⟨hd.order.1,next.order.1.trans_le rest.order⟩).elim

end DCH.Unified.Merger.PhysMergerStep
