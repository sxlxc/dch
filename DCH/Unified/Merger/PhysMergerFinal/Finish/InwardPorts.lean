module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Second
public import DCH.Unified.Merger.TwoPhaseEngine.RecoveredMargin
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
namespace Boundary
open Overlay Historical Exchange Set
open DCH.Merger.Physical.PaperReplace.EqualityIndex
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {z : SiteData} {c : Columns} {tab : CandidateTable V}
  {w : History.Guarded τ S V T H L ss us view l r own}

abbrev west (w : History.Guarded τ S V T H L ss us view l r own) :=
  inward view false w.faces.p.point

abbrev east (w : History.Guarded τ S V T H L ss us view l r own) :=
  inward view true w.faces.q.point

theorem west_eq : west w = true ↔ l.1 < w.faces.p.point.1 := by
  simp [west,inward,w.facts.west]

theorem east_eq : east w = true ↔ w.faces.q.point.1 < r.1 := by
  simp [east,inward,w.facts.east]

theorem on_left (e : EdgeEquality V S L) (key : e.point = w.faces.p.point)
    (hit : west w = true) : e.l = l ∧ e.r = view.old := by
  apply Prod.mk.inj
  by_contra ne
  rcases DCH.Merger.edges_ordered upperVertex_x_injective e.edge
      (w.facts.valid.old_left_link w.facts.west) ne with left|right
  · exact (west_eq.mp hit).not_ge ((congrArg Prod.fst key.symm).le.trans (e.column.2.le.trans left))
  exact w.faces.left.not_ge (right.trans (e.column.1.le.trans_eq (congrArg Prod.fst key)))

theorem on_right (e : EdgeEquality V S L) (key : e.point = w.faces.q.point)
    (hit : east w = true) : e.l = view.old ∧ e.r = r := by
  apply Prod.mk.inj
  by_contra ne
  rcases DCH.Merger.edges_ordered upperVertex_x_injective e.edge
      (w.facts.valid.old_right_link w.facts.east) ne with left|right
  · exact w.faces.right.not_ge ((congrArg Prod.fst key.symm).le.trans (e.column.2.le.trans left))
  exact (east_eq.mp hit).not_ge (right.trans (e.column.1.le.trans_eq (congrArg Prod.fst key)))

theorem in_opposite {bs : List (SiteBand S V H)} {op : Opposite (K:=L) tab bs}
    {m : HeldSegment S L tab} (found : m ∈ op.blocks) :
    stored m.cells ⊆ outside op := by
  induction op with
  | done => contradiction
  | forward _ _ _ ih => exact ih found
  | reverse _ _ _ _ _ _ _ _ ih =>
    rcases List.mem_cons.mp found with rfl|tail
    · exact fun _ m => List.mem_append.mpr (.inl m)
    exact fun _ m => List.mem_append.mpr (.inr (ih tail m))

theorem partner {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β}
    (rows : List.Forall₂ R as bs) {x : α} (found : x ∈ as) : ∃ y ∈ bs, R x y := by
  induction rows with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp found with rfl|m
    · exact ⟨_,List.mem_cons_self,h⟩
    obtain ⟨y,mem,ok⟩ := ih m
    exact ⟨y,.tail _ mem,ok⟩

theorem corresponds {t u : SiteEnd V S L}
    {m : HeldSegment S L (storedRows (UpperChain V) rfl)}
    (occ : m ∈ w.pair.back.blocks) {cell : HeldCell (storedRows (UpperChain V) rfl) t u}
    (row : (⟨t,u,cell⟩ : Exchange.Record _ _ _) ∈ stored m.cells) :
    ∃ z ∈ us, z.lo.matches τ false t ∧ z.hi.matches τ true u := by
  have pos := in_opposite occ row
  obtain ⟨z,mz,h⟩ := partner w.pair.opposite pos
  exact ⟨_,mz,h.low,h.high⟩

end Boundary

end DCH.Unified.Merger.PhysMergerFinal.Finish
