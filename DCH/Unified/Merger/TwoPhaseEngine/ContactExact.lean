module
public import DCH.Unified.Merger.TwoPhaseEngine.ContactPivot
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Contact
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open ColumnRay SymbolicApply FingerTree24Mut PerturbCmp Overlay DCH.Unified.JoinDelete
open TieBookWrapper (Heap)
open scoped Classical

variable {s t u : State} {f : Heap} {q : Exact.Query} {east pick : Bool} {τ : Params}

open Set
variable {S T U : Finset Point} {H : Finset Shortcut}
  {lo hi : ℝ} {e : EdgeEquality S T H} {a b c d : Point}

theorem Through.ordered {x : ℝ} (hit : Through east S x a b) :
    Adjacent (upperVertices S) (Wing.left east a b) (Wing.right east a b) ∧
      x ∈ Ioo (Wing.left east a b).1 (Wing.right east a b).1 := by
  refine ⟨hit.1,?_⟩
  cases east <;> simp [axis,Wing.left,Wing.right,Through] at hit ⊢ <;> grind

theorem Through.source (hit : Through east S e.point.1 a b) :
    Wing.left east a b = e.l ∧ Wing.right east a b = e.r := by
  exact Prod.mk.inj (event_edge_unique upperVertex_x_injective hit.ordered.1 e.edge .finite
    (x:=e.point.1) hit.ordered.2 e.column)

theorem Through.meet (hit : Through east U e.point.1 c d)
    (roof : RoofSite S T U H lo hi) (range : e.point.1 ∈ Icc lo hi) :
    e.point ∈ segment ℝ (Wing.left east c d) (Wing.right east c d) := by
  obtain ⟨edge,p,q⟩ := hit.ordered
  exact openSegment_subset_segment ℝ _ _ (mem_openSegment_of_edgeHeight p q
    ((roof.frontier_height e.facing range).trans (edge_roof edge ⟨p.le,q.le⟩)))

theorem denominator (opp : Opposite S T U) (adj : Adjacent (upperVertices U) c d)
    (onLine : e.point ∈ segment ℝ c d) : (homMeet e.l e.r c d).2.2 ≠ 0 := by
  intro den
  simp only [homMeet,homCross,homLine] at den
  have eq : edgeSlope e.l e.r = edgeSlope c d := by
    unfold edgeSlope
    rw [div_eq_div_iff (sub_pos.mpr e.edge.2.2.1).ne' (sub_pos.mpr adj.2.2.1).ne']
    linarith
  have line : OnLine (joinLine e.l e.r) c := by
    have first := e.height.trans (edge_roof e.edge ⟨e.column.1.le,e.column.2.le⟩)
    have second : e.point.2 = edgeHeight c d e.point.1 := by
      have col := Exact.onLine onLine
      unfold orientReal at col
      unfold edgeHeight edgeSlope
      field_simp [(sub_pos.mpr adj.2.2.1).ne']
      linarith
    unfold OnLine joinLine dual
    unfold edgeHeight at first second
    rw [←eq] at second
    linarith
  have l := upperVertices_subset _ e.edge.1
  have r := upperVertices_subset _ e.edge.2.1
  have v := opp.2.2 adj.1
  rcases opp.1.triples _ _ (Finset.mem_union_left _ l) _ (Finset.mem_union_left _ r) _
    (Finset.mem_union_right _ v) (onLine_join_left ..) (onLine_join_right e.edge.2.2.1.ne) line
    with h|h|h
  · exact e.edge.2.2.1.ne (congrArg Prod.fst h)
  · exact Finset.disjoint_left.mp opp.2.1 l (h ▸ v)
  exact Finset.disjoint_left.mp opp.2.1 r (h ▸ v)

end DCH.Unified.Merger.TwoPhaseEngine.Contact
