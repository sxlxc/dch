module
public import DCH.Unified.Merger.TwoPhaseEngine.RayFace
public import DCH.Unified.Merger.TwoPhaseEngine.CutBracket
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Wing
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open TieBookWrapper (Heap)
open PerturbCmp ColumnRay CertRefine Direct DisjointCoreTwoPhase.Scan
open scoped Classical

variable {S T : Finset Point} {G : Finset Shortcut} {c : PointCertificate S T G}
  {x : Data} {f : Heap} {sd back : Bool} {τ : Params} {j : ColumnRay.Shot}
  {v u : Loc} {pre us : List Loc}

open Overlay

variable {a b z : Point}

theorem strictly_below (edge : Adjacent (ClippedChain T G) a b)
    (inside : z ∈ interior (clippedRegion (upperClosure T) G)) :
    z.2 < edgeHeight a b z.1 := by
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp inside)
  have higher : (z.1,z.2+ε/2) ∈ clippedRegion (upperClosure T) G := by
    apply ball
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
    simp [abs_of_pos pos,pos]
  rw [ClippedChain,←discretize_exact] at edge
  rw [←discretize_exact] at higher
  exact lt_of_lt_of_le (by linarith : z.2 < z.2+ε/2)
    (upperEdge_support (S:=discretize T G) edge _ higher)

theorem face_frontier (edge : Adjacent (ClippedChain T G) a b) {w : ℝ}
    (mw : w ∈ Set.Icc (0:ℝ) 1) :
    segmentAt a b w ∈ frontier (clippedRegion (upperClosure T) G) := by
  refine ⟨subset_closure (convex_clippedRegion (convex_upperClosure T) G edge.1.1 edge.2.1.1
    (sub_nonneg.mpr mw.2) mw.1 (by ring : 1-w+w=1)),fun inside => ?_⟩
  apply (strictly_below edge inside).ne
  simp only [segmentAt,edgeHeight,edgeSlope]
  field_simp [(sub_pos.mpr edge.2.2.1).ne']
  ring

theorem face_above (setup : Setup x sd τ f c j back)
    (edge : Adjacent (ClippedChain T G) a b) (loc : c.origin.1 ∈ Set.Icc a.1 b.1) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, (segmentAt a b t).1 = c.origin.1 ∧
      0 < orientReal (j.line.a.eval τ) (j.line.b.eval τ) (segmentAt a b t) := by
  let t := (c.origin.1-a.1)/(b.1-a.1)
  have den := sub_pos.mpr edge.2.2.1
  have col : segmentAt a b t = (c.origin.1,edgeHeight a b c.origin.1) := by
    simp only [segmentAt,edgeHeight,edgeSlope,t,Prod.mk.injEq]
    constructor <;> field_simp [den.ne'] <;> ring
  refine ⟨t,⟨div_nonneg (sub_nonneg.mpr loc.1) den.le,
    (div_le_one den).mpr (by linarith [loc.2])⟩,by rw [col],?_⟩
  rw [col]
  have pos := mul_pos (sub_pos.mpr setup.edge.2.2.1) (sub_pos.mpr (strictly_below edge c.inside))
  rw [←setup.origin] at pos ⊢
  cases back <;> simp only [DisjointCoreCreate.Anchors.endpoint,orientReal,Bool.false_eq_true,
    ite_false,ite_true] at pos ⊢ <;> nlinarith

end DCH.Unified.Merger.TwoPhaseEngine.Wing
