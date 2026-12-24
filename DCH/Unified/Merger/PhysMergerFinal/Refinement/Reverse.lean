module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Equality
import Mathlib.Tactic

/-! Both equalities of any old reverse fragment lie in the same edge. Removal of its pivot destroys both contacts. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

variable {S T V : Finset Point} {L H : Finset Shortcut}
  {i j : EdgeEquality V S L} {e d : EdgeEquality S V H} {view : SpliceView}
open Set
theorem oneEdge (gp : GeneralPosition (S ∪ V : Finset Point))
    (old : PhysMergerStep.ReverseSpan view i j) :
    i.l = j.l ∧ i.r = j.r := by
  have left : j.l.1 < i.point.1 := lt_of_not_ge fun le =>
    old.empty _ j.edge.1 ⟨le,j.column.1.le⟩
  have right : j.point.1 < i.r.1 := lt_of_not_ge fun le =>
    old.empty _ i.edge.2.1 ⟨i.column.2.le,le⟩
  have uniq {a b : Point} (u : a ∈ upperVertices V) (v : b ∈ upperVertices V)
      (eq : a.1 = b.1) : a = b :=
    gp.columns (Finset.mem_union_right _ (upperVertices_subset _ u))
      (Finset.mem_union_right _ (upperVertices_subset _ v)) eq
  have low : i.l = j.l := by
    apply uniq i.edge.1 j.edge.1
    rcases lt_trichotomy i.l.1 j.l.1 with h | h | h
    · exact ((left.trans i.column.2).not_ge (i.edge.2.2.2 _ j.edge.1 h)).elim
    · exact h
    exact ((i.column.1.trans (old.width.trans j.column.2)).not_ge
      (j.edge.2.2.2 _ i.edge.1 h)).elim
  refine ⟨low,uniq i.edge.2.1 j.edge.2.1 (le_antisymm ?_ ?_)⟩
  · exact i.edge.2.2.2 _ j.edge.2.1 (by rw [low]; exact j.edge.2.2.1)
  exact j.edge.2.2.2 _ i.edge.2.1 (j.column.1.trans right)

theorem loses (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (triples : NoThreeCollinear (V ∪ T : Finset Point))
    (shrink : upperClosure T ⊆ upperClosure V) (edit : view.Valid V T)
    (west : i.point = e.point) (hit : i.r = view.old ∨ i.l = view.old)
    (u : Updated T (discretize T H) H (.equality e)) :
    u.reverseEnd = .cut e.point.1 := by
  cases u with
  | lost => rfl
  | equality _ z eq =>
    have mem := Historical.endpoint_mem (SiteEnd.equality z)
    rw [discretize_exact] at mem
    have stay : i.point ∈ upperClosure T := by
      rw [west,←eq]
      exact (mem_clippedRegion.mp mem).1
    have old : i.point ∉ V := west.symm ▸ Fixed.internal (e:=e) gp dis
    have kept := Fixed.retain triples shrink i.edge i.along old stay
    exfalso
    apply CutList.removed_absent edit
    rcases hit with h|h
    · exact h ▸ upperVertices_subset _ kept.2.1
    exact h ▸ upperVertices_subset _ kept.1

theorem reverse_gone (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (triples : NoThreeCollinear (V ∪ T : Finset Point))
    (shrink : upperClosure T ⊆ upperClosure V) (edit : view.Valid V T)
    (span : PhysMergerStep.ReverseSpan view i j)
    (west : i.point = e.point) (east : j.point = d.point)
    (u : Updated T (discretize T H) H (.equality e))
    (v : Updated T (discretize T H) H (.equality d)) :
    u.reverseEnd = .cut e.point.1 ∧ v.reverseEnd = .cut d.point.1 := by
  obtain ⟨l,r⟩ := oneEdge gp span
  exact ⟨loses gp dis triples shrink edit west (by rw [l]; exact span.pivot) u,
    loses gp dis triples shrink edit east (by rw [←r]; exact span.pivot) v⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
