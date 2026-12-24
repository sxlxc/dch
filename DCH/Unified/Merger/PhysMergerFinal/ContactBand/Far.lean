module
public import DCH.Unified.Merger.PhysMergerFinal.ContactBand.Stationary
import Mathlib.Tactic

/-! An unchanged old crossing carries a supporting line for the former
outer hull. Any surviving edge through that point must lie on this line. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical
open Set OracleArray TreeSplitter Contact

variable {S V T U : Finset Point} {H K : Finset Shortcut} {back : Bool}
  {a b : InitialEnd S T U H} {e : EdgeEquality S T H} {F : List (SiteBand S T H)}


variable {p q l r : Point} {i j : SiteEnd S V H} {τ : Params}

private theorem chord_height {v : Point} (lt : p.1 < q.1) (eq : v ∈ segment ℝ p q) :
    v.2 = edgeHeight p q v.1 := by
  have line := Exact.onLine eq
  unfold orientReal at line
  unfold edgeHeight edgeSlope
  field_simp [(sub_pos.mpr lt).ne']
  linarith

theorem outer_interior (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (edge : Adjacent (upperVertices T) p q) (on : e.point ∈ segment ℝ p q) :
    e.point.1 ∈ Ioo p.1 q.1 := by
  have miss : e.point ∉ T := fun m =>
    no_partner_boundary (S:=T) (T:=S) (by rw [Finset.union_comm];exact gp) m
      (Finset.disjoint_left.mp dis.symm m) e.front
  have col := Exterior.segment_column edge.2.2.1.le on
  have height := chord_height edge.2.2.1 on
  refine ⟨col.1.lt_of_ne (fun eq => ?_),col.2.lt_of_ne (fun eq => ?_)⟩
  · have same : e.point = p := Prod.ext eq.symm (by rw [height,←eq];simp [edgeHeight])
    exact miss (same.symm ▸ upperVertices_subset _ edge.1)
  have same : e.point = q := Prod.ext eq (by
    rw [height,eq];exact (Edge.on_right (e:=⟨p,q⟩) (.inl edge.2.2.1)).2.symm)
  exact miss (same.symm ▸ upperVertices_subset _ edge.2.1)

private theorem same_line {z : Point} (left : p.2 ≤ edgeHeight l r p.1)
    (right : q.2 ≤ edgeHeight l r q.1) (span : z.1 ∈ Ioo p.1 q.1)
    (one : z.2 = edgeHeight p q z.1) (two : z.2 = edgeHeight l r z.1) :
    ∀ x, edgeHeight p q x = edgeHeight l r x := by
  have hq := (Edge.on_right (e:=⟨p,q⟩) (.inl (span.1.trans span.2))).2
  have same : edgeSlope p q = edgeSlope l r := by
    rcases lt_trichotomy (edgeSlope p q) (edgeSlope l r) with lt|eq|gt
    · have bad := mul_pos (sub_pos.mpr lt) (sub_pos.mpr span.1)
      unfold edgeHeight at left one two
      linarith
    · exact eq
    have bad := mul_pos (sub_pos.mpr gt) (sub_pos.mpr span.2)
    dsimp only at hq
    unfold edgeHeight at hq right one two
    linarith
  intro x
  unfold edgeHeight at one two ⊢
  rw [same] at one ⊢
  linarith

theorem old_support (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (sub : upperClosure T ⊆ upperClosure V) (edge : Adjacent (upperVertices T) p q)
    (on : e.point ∈ segment ℝ p q) {d : BoundRec} {high : Bool}
    (bound : d.matches τ high i) (far : e.point.1 = i.point.1) :
    ∀ x ∈ Icc p.1 q.1, ∀ v ∈ upperClosure V, v.1 = x → v.2 ≤ roof (UpperChain T) x := by
  cases i with
  | selected c => exact (e.no_vertex c.rays.vertex far.symm).elim
  | equality old =>
    obtain ⟨_,_,line,_,support,along⟩ := bound
    have same : e.point = old.point := Prod.ext far
      (e.height.trans ((congrArg (roof (UpperChain S)) far).trans old.height.symm))
    rw [←same] at along
    have agree := same_line (upperEdge_support support _ (sub edge.1.1))
      (upperEdge_support support _ (sub edge.2.1.1)) (outer_interior gp dis edge on)
      (chord_height edge.2.2.1 on) (chord_height support.2.2.1 along)
    intro x hx v mem col
    rw [edge_roof edge hx,agree,←col]
    exact upperEdge_support support _ mem

end DCH.Unified.Merger.PhysMergerFinal.Start.ContactBand
