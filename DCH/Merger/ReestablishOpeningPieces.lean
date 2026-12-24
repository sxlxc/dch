module

public import DCH.Merger.ReestablishAnchorWing
import Mathlib.Tactic

/-! Recover the residual archive belonging to an opened boundary splitter.
Disjoint old selections identify its exact selected endpoint. The cached
credit agrees even for separate views of the same candidate interval. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex OracleArray
open scoped Classical
variable {S V : Finset Point} {G K : Finset Shortcut} {tab : CandidateTable V}
local notation "C" => PointCertificate V S K
local notation "E" => EdgeEquality V S K
local notation "End" => SiteEnd V S K
local notation "D" => discretize S K

theorem Opposite.record_index {bs : List (SiteBand S V G)} (s : Opposite (K:=K) tab bs) : s.ends=GuardIndex.ends s.selections s.crossings := by
  ext a
  cases a with
  | selected c =>
    constructor
    · intro h
      apply sel_end
      exact Finset.mem_biUnion.mpr ⟨_,h,by simp [SiteEnd.names]⟩
    · intro h
      obtain ⟨a,m,names⟩ := Finset.mem_biUnion.mp (selected_mem h)
      cases a with
      | selected q => have eq : c=q := by simpa [SiteEnd.names] using names
                      exact eq ▸ m
      | equality q => simp [SiteEnd.names] at names
  | equality e =>
    constructor
    · intro h
      apply eq_end
      exact Finset.mem_biUnion.mpr ⟨_,h,Finset.mem_singleton_self _⟩
    · intro h
      have incl : e∈s.crossings := by simpa [GuardIndex.ends] using h
      obtain ⟨a,m,names⟩ := Finset.mem_biUnion.mp incl
      cases a with
      | selected => exact (Finset.notMem_empty _ names).elim
      | equality f => exact (Finset.mem_singleton.mp names) ▸ m

theorem Archived.opening_identity {p q : C} (e : E) (d : Bool) (a : Historical.OpenAt d tab e p) (b : Historical.OpenAt d tab e q)
    {Q : Finset C} (pm : p∈Q) (qm : q∈Q) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval) : p=q := by
  cases d
  · change Archived tab (.selected p) (.equality e) at a
    change Archived tab (.selected q) (.equality e) at b
    rcases le_total p.origin.1 q.origin.1 with le|ge
    · have m := a.no_selection (by simpa [SiteEnd.names]) apart q qm ⟨le,b.valid.2.1.1.le⟩
      exact (show q=p by simpa [SiteEnd.names] using m).symm
    · have m := b.no_selection (by simpa [SiteEnd.names]) apart p pm ⟨ge,a.valid.2.1.1.le⟩
      simpa [SiteEnd.names] using m
  · change Archived tab (.equality e) (.selected p) at a
    change Archived tab (.equality e) (.selected q) at b
    rcases le_total p.origin.1 q.origin.1 with le|ge
    · have m := b.no_selection (by simpa [SiteEnd.names]) apart p pm ⟨a.valid.2.1.1.le,le⟩
      simpa [SiteEnd.names] using m
    · have m := a.no_selection (by simpa [SiteEnd.names]) apart q qm ⟨b.valid.2.1.1.le,ge⟩
      exact (show q=p by simpa [SiteEnd.names] using m).symm

theorem Archived.same_row_size {p q : End} (a b : Archived tab p q) : a.saved.rows.size=b.saved.rows.size := by
  simpa using congrArg List.length (a.valid.1.points.trans b.valid.1.points.symm)

theorem Archived.same_rows {p q : End} (a b : Archived tab p q) : a.saved.rows=b.saved.rows := by
  have first := (Historical.first_columns a.frame a.valid.1 a.valid.2.1.1.le).symm.trans
    (Historical.first_columns b.frame b.valid.1 b.valid.2.1.1.le)
  exact (CandidateTable.slice_at a.frame _ _ rfl rfl).symm.trans
    (CandidateTable.slice_at b.frame _ _ first (a.same_row_size b))

def HeldSites.LastOpen {e f : E} {p : C} (s : HeldSites tab (.equality e) (.equality f))
    (head : HeldSites tab (.equality e) (.selected p)) (opening : Archived tab (.selected p) (.equality f)) : Prop :=
  ∃ arc : Archived tab (.selected p) (.equality f),
    s=head.append (.step (.payload arc) (.done _)) ∧ arc.saved.rows=opening.saved.rows

def HeldSites.FirstOpen {e f : E} {p : C} (s : HeldSites tab (.equality e) (.equality f))
    (tail : HeldSites tab (.selected p) (.equality f)) (opening : Archived tab (.equality e) (.selected p)) : Prop :=
  ∃ arc : Archived tab (.equality e) (.selected p),
    s=.step (.payload arc) tail ∧ arc.saved.rows=opening.saved.rows

theorem HeldSites.before_open {e f : E} (s : HeldSites tab (.equality e) (.equality f)) (p : C) (opening : Archived tab (.selected p) (.equality f))
    {Q : Finset C} {X : Finset E} (stored : s.ends⊆GuardIndex.ends Q X) (sm : p∈Q) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (model : RoofSite V S D K e.point.1 f.point.1) (neg : ∀ x∈Ioo e.point.1 f.point.1, roof (UpperChain V) x<roof (UpperChain D) x)
    {z : Point} (vertex : z∈upperVertices V) (inBand : z.1∈Ioo e.point.1 f.point.1) :
    ∃ head : HeldSites tab (.equality e) (.selected p), s.LastOpen head opening ∧ head.ends⊆s.ends ∧ s.energy=head.energy+opening.cell.energy ∧ s.origins=head.origins := by
  obtain ⟨m,head,cell,repr,mm,sub,cost,names⟩ := s.peel_last (inBand.1.trans inBand.2)
  cases cell with | payload arc =>
  cases m with
  | equality g =>
    have same : e.point.1=g.point.1 := head.order.antisymm (le_of_not_gt (fun lt =>
      (neg _ ⟨lt,arc.valid.2.1.1⟩).ne (g.height.symm.trans (model.frontier_height g.facing ⟨lt.le,arc.valid.2.1.1.le⟩))))
    exact (equalities_empty g f arc.valid vertex ⟨same ▸ inBand.1.le,inBand.2.le⟩).elim
  | selected c =>
    have same : c=p := Archived.opening_identity f false arc opening (selected_mem (stored mm)) sm apart
    subst c
    have bank : arc.cell.energy=opening.cell.energy := by change sliceCredit arc.saved.rows=sliceCredit opening.saved.rows; simp only [sliceCredit,Slice.credit,arc.same_row_size opening]
    refine ⟨head,⟨arc,repr,arc.same_rows opening⟩,sub,cost.trans (congrArg (head.energy+·) bank),?_⟩
    have width : e.point.1<p.origin.1 := lt_of_le_of_ne head.order (fun he => e.no_vertex p.rays.vertex he.symm)
    rw [names,Finset.union_eq_left.mpr (head.terminal_origins width).2]
    simp [endOrigins,SiteEnd.names]

theorem HeldSites.after_open {e f : E} (s : HeldSites tab (.equality e) (.equality f)) (p : C) (opening : Archived tab (.equality e) (.selected p))
    {Q : Finset C} {X : Finset E} (stored : s.ends⊆GuardIndex.ends Q X) (sm : p∈Q) (apart : (Q : Set C).PairwiseDisjoint PointCertificate.interval)
    (model : RoofSite V S D K e.point.1 f.point.1) (neg : ∀ x∈Ioo e.point.1 f.point.1, roof (UpperChain V) x<roof (UpperChain D) x)
    {z : Point} (vertex : z∈upperVertices V) (inBand : z.1∈Ioo e.point.1 f.point.1) :
    ∃ tail : HeldSites tab (.selected p) (.equality f), s.FirstOpen tail opening ∧ tail.ends⊆s.ends ∧ s.energy=opening.cell.energy+tail.energy ∧ s.origins=tail.origins := by
  obtain ⟨m,cell,tail,repr,mm,sub,cost,names⟩ := s.peel_first (inBand.1.trans inBand.2)
  cases cell with | payload arc =>
  cases m with
  | equality g =>
    have same : g.point.1=f.point.1 := tail.order.antisymm (le_of_not_gt (fun lt =>
      (neg _ ⟨arc.valid.2.1.1,lt⟩).ne (g.height.symm.trans (model.frontier_height g.facing ⟨arc.valid.2.1.1.le,lt.le⟩))))
    exact (equalities_empty e g arc.valid vertex ⟨inBand.1.le,same ▸ inBand.2.le⟩).elim
  | selected c =>
    have same : c=p := Archived.opening_identity e true arc opening (selected_mem (stored mm)) sm apart
    subst c
    have bank : arc.cell.energy=opening.cell.energy := by change sliceCredit arc.saved.rows=sliceCredit opening.saved.rows; simp only [sliceCredit,Slice.credit,arc.same_row_size opening]
    refine ⟨tail,⟨arc,repr,arc.same_rows opening⟩,sub,cost.trans (congrArg (·+tail.energy) bank),?_⟩
    have width : p.origin.1<f.point.1 := lt_of_le_of_ne tail.order (fun he => f.no_vertex p.rays.vertex he)
    rw [names]
    simp only [endOrigins,SiteEnd.names,List.map_nil,List.toFinset_nil,Finset.empty_union]
    exact Finset.union_eq_right.mpr (tail.terminal_origins width).1

end DCH.Merger
