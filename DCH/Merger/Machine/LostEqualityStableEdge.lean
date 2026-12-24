module

public import DCH.Merger.Machine.LostEqualityInterior
public import DCH.Merger.ReestablishEditedPotential

/-! The exterior facing edge remains adjacent after replacement.
A new point could break adjacency only strictly between the two edit
anchors. This includes edges whose endpoint is an anchor. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.EqualityIndex
open PointerMachine FingerTree.Code SourceSplice SharedHandle BridgeCode Publish Historical
open LostEquality GuardIndex
open scoped Classical

variable {S V T : Finset Point} {G : Finset Shortcut} {v : SpliceView} {l r : Point}

theorem retained_vertex (edit : v.Valid V T) {z : Point} (m : z∈upperVertices V) (other : z≠v.old) :
    z∈upperVertices T := by
  have old := (edit.before.vertices _).mpr m
  apply (edit.after.vertices _).mp
  simp only [SpliceView.newList,SpliceView.oldList,List.mem_append,List.mem_singleton,other] at old ⊢
  tauto

theorem outside_edge (edit : v.Valid V T) (lo : v.leftEnd=some l) (hi : v.rightEnd=some r)
    {a b : Point} {x : ℝ} (edge : Adjacent (upperVertices V) a b)
    (span : x∈Set.Ioo a.1 b.1) (out : x<l.1 ∨ r.1<x) : Adjacent (upperVertices T) a b := by
  have limits : b.1≤l.1 ∨ r.1≤a.1 := by
    rcases out with left|right
    · exact .inl (edge.2.2.2 _ (edit.old_left_link lo).1 (span.1.trans left))
    · right
      by_contra! lt
      exact (right.trans span.2).not_ge (edge.2.2.2 _ (edit.old_right_link hi).2.1 lt)
  have first := (edit.old_left_link lo).2.2.1
  have last := (edit.old_right_link hi).2.2.1
  have width := edge.2.2.1
  have otherA : a≠v.old := by intro eq;subst a;rcases limits with h|h <;> linarith
  have otherB : b≠v.old := by intro eq;subst b;rcases limits with h|h <;> linarith
  refine ⟨retained_vertex edit edge.1 otherA,retained_vertex edit edge.2.1 otherB,width,?_⟩
  intro z mz lt
  by_cases old : z∈V
  · exact edge.2.2.2 z ((edit.before.vertices _).mp ((edit.before.inputs _).mpr old)) lt
  have fresh := List.mem_toFinset.mp (Historical.SpliceView.Valid.new_inputs edit (Finset.mem_sdiff.mpr ⟨upperVertices_subset _ mz,old⟩))
  have inside := edit.fresh_column _ fresh
  rcases limits with h|h
  · exact h.trans (inside.1 _ lo).le
  · exact ((lt.trans (inside.2 _ hi)).not_ge h).elim

def previousEdge (edit : v.Valid V T) (e : EdgeEquality S T G) (off : v.Outside e.point.1) :
    EdgeEquality S V G :=
  ⟨e.point,e.l,e.r,e.edge,e.along,e.column,((edit.outside_clipped G off).2.2.mpr e.facing)⟩

theorem outside_facing (edit : v.Valid V T) (lo : v.leftEnd=some l) (hi : v.rightEnd=some r)
    (shrunk : upperClosure T⊆upperClosure V) (faces : Point→EndRow)
    (old : ∀e : EdgeEquality S V G,Facing e (faces e.point).pair)
    (e : EdgeEquality S T G) (out : e.point.1<l.1 ∨ r.1<e.point.1) :
    Facing e (faces e.point).pair := by
  have off : v.Outside e.point.1 := out.imp (fun h => ⟨l,lo,h⟩) (fun h => ⟨r,hi,h⟩)
  let prev := previousEdge edit e off
  have before : Facing prev (faces e.point).pair := old prev
  cases eq : (faces e.point).pair with
  | none =>
    rw [eq] at before
    exact fun m => before (span_before shrunk m)
  | some ab =>
    rw [eq] at before
    exact ⟨outside_edge edit lo hi before.1 before.2 out,before.2⟩

end DCH.Merger.Physical.PaperReplace.EqualityIndex
