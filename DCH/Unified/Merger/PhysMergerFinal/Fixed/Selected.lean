module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Switch
import Mathlib.Tactic

/-! For a moved exit, two Boolean orientations on consecutive replacement
rows recover the exact new contact. Either direction uses the same
forward traversal and its own test. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

namespace Fixed
open DisjointCoreCreate.Anchors
variable {S V T : Finset Point} {H : Finset Shortcut}
  {τ : Params} {high : Bool} {line : Line}
  {c : PointCertificate S V H} {q : PointCertificate S T H}
  {v : SpliceView} {l r p : Point}


variable {a b : Loc}

def test (high : Bool) (line : Line) (a b : Loc) :=
  DisjointCoreTwoPhase.Scan.side line a = !high ∧
  DisjointCoreTwoPhase.Scan.side line b = high

theorem test_iff (lt : (line.a.eval τ).1 < (line.b.eval τ).1)
    (sa : CorrectSign τ line a) (sb : CorrectSign τ line b) :
    test high line a b ↔ Switch high (line.a.eval τ) (line.b.eval τ) (a.eval τ) (b.eval τ) := by
  cases high <;> simp [test,Switch,←Bool.not_eq_true,side_iff lt sa,side_iff lt sb]

theorem on_ray (edge : Adjacent (upperVertices S) (line.a.eval τ) (line.b.eval τ))
    (org : (endpoint high line.a line.b).eval τ = q.origin) :
    (facing q high).2 = edgeHeight (line.a.eval τ) (line.b.eval τ) (facing q high).1 ∧
    q.origin.2 = edgeHeight (line.a.eval τ) (line.b.eval τ) q.origin.1 ∧
    (if high then (facing q high).1 < q.origin.1 else q.origin.1 < (facing q high).1) := by
  refine ⟨(exit_height edge org).trans (by unfold facing lineYAt edgeHeight edgeSlope;ring),?_⟩
  cases high
  · change line.b.eval τ = q.origin at org
    rw [org] at edge ⊢
    refine ⟨?_,?_⟩
    · unfold edgeHeight edgeSlope
      field_simp [(sub_pos.mpr edge.2.2.1).ne']
      ring
    simp [facing,PointCertificate.right,VertexRays.rightPoint,q.rays.left_of_adjacent edge,q.rightPos]
  change line.a.eval τ = q.origin at org
  rw [org] at edge ⊢
  simp [edgeHeight,facing,PointCertificate.left,VertexRays.leftPoint,q.rays.right_of_adjacent edge,q.leftPos]

theorem ray_switch (gp : GeneralPosition (S ∪ T : Finset Point)) (dis : Disjoint S T)
    (edge : Adjacent (upperVertices S) (line.a.eval τ) (line.b.eval τ))
    (org : (endpoint high line.a line.b).eval τ = q.origin)
    (raw : Adjacent (upperVertices T) (a.eval τ) (b.eval τ))
    (span : (facing q high).1 ∈ Set.Ico (a.eval τ).1 (b.eval τ).1)
    (meet : (facing q high).2 = edgeHeight (a.eval τ) (b.eval τ) (facing q high).1) :
    Switch high (line.a.eval τ) (line.b.eval τ) (a.eval τ) (b.eval τ) := by
  obtain ⟨hit,origin,dir⟩ := on_ray edge org
  have open_ : q.origin ∈ interior (upperClosure T) :=
    interior_mono (fun _ m => (mem_clippedRegion.mp m).1) q.inside
  obtain ⟨⟨⟨u,mu,lo⟩,y,my,hi⟩,up⟩ := interior_iff_roof.mp open_
  have top := upperEdge_support raw (q.origin.1,roof (UpperChain T) q.origin.1)
    (closure_iff_roof.mpr ⟨⟨⟨u,mu,lo.le⟩,y,my,hi.le⟩,le_rfl⟩)
  have mid : (a.eval τ).1 < (facing q high).1 := by
    refine lt_of_le_of_ne span.1 (fun eq => ?_)
    apply avoids gp dis edge (upperVertices_subset _ raw.1)
    rw [←eq] at meet hit
    rw [←hit,meet];simp [edgeHeight]
  exact switch_of_crossing raw.2.2.1 hit meet ⟨mid,span.2⟩
    (origin.symm.trans_lt (up.trans_le top)) dir

theorem contact (lt : (line.a.eval τ).1 < (line.b.eval τ).1)
    (lt' : (a.eval τ).1 < (b.eval τ).1)
    (meet : p.2 = edgeHeight (a.eval τ) (b.eval τ) p.1)
    (ok : Switch high (line.a.eval τ) (line.b.eval τ) (a.eval τ) (b.eval τ)) :
    DisjointCoreTwoPhase.Scan.Contact τ p a (some b) line := by
  refine ⟨by rw [heightSign lt',meet,sub_self,mul_zero],?_⟩
  rw [heightSign lt,heightSign lt]
  intro eq
  have same := mul_left_cancel₀ (sub_pos.mpr lt).ne' eq
  cases high
  · exact (sub_pos.mpr ok.1).not_ge (same.symm ▸ sub_nonpos.mpr ok.2)
  exact (sub_pos.mpr ok.2).not_ge (same ▸ sub_nonpos.mpr ok.1)

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
