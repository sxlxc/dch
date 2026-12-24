module
public import DCH.Merger.Hits
public import DCH.Unified.Merger.DisjointCore.Rows
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.HitCapacity
open Set
open scoped Classical

def innerSet : Finset Point := {(-1,-12),(1,-4),(4,-1),(6,-3)}
def roof : Finset Point := {(0,0),(8,0)}
def region := clippedRegion (upperClosure roof) ∅

theorem rectangle : region = Icc (0:ℝ) 8 ×ˢ Iic (0:ℝ) := by
  ext p
  simp only [region,mem_clippedRegion,Finset.notMem_empty,IsEmpty.forall_iff,implies_true,
    and_true,mem_prod,mem_Icc,mem_Iic]
  constructor
  · intro h
    have top := dual_le_on_upperClosure (S:=roof) (c:=0) (t:=0)
      (by simp [roof,dual]) p h
    exact ⟨⟨VertexRays.closure_x_ge (S:=roof) (by norm_num [roof]) h,
      VertexRays.closure_x_le (S:=roof) (by norm_num [roof]) h⟩,by simpa [dual] using top⟩
  rintro ⟨⟨l,r⟩,h⟩
  refine ⟨0,h,?_⟩
  apply (convex_convexHull ℝ (↑roof : Set Point)).segment_subset
    (subset_convexHull ℝ _ (show ((0,0) : Point) ∈ (↑roof : Set Point) by simp [roof]))
    (subset_convexHull ℝ _ (show ((8,0) : Point) ∈ (↑roof : Set Point) by simp [roof]))
  exact ⟨1-p.1/8,p.1/8,by linarith,by linarith,by ring,
    Prod.ext (by change (1-p.1/8)*0+p.1/8*8 = p.1;ring)
      (by change (1-p.1/8)*0+p.1/8*0 = 0;ring)⟩

def edge : SupportedEdge region where
  a := (0,0)
  b := (8,0)
  slope := 0
  intercept := 0
  ordered := by norm_num
  leftMem := by norm_num [rectangle]
  rightMem := by norm_num [rectangle]
  leftEq := by norm_num
  rightEq := by norm_num
  supports := by rw [rectangle];intro p hp;simpa using (show p.2 ≤ 0 from hp.2)

theorem inside : interior region = Ioo (0:ℝ) 8 ×ˢ Iio (0:ℝ) := by
  rw [rectangle,interior_prod_eq,interior_Icc,interior_Iic]

theorem boundary : frontier region = region \ interior region := by
  rw [frontier,IsClosed.closure_eq (by rw [rectangle];exact isClosed_Icc.prod isClosed_Iic)]

def firstRays : VertexRays innerSet (1,-4) where
  toRight := some 1
  toLeft := some 4
  vertex := by
    apply upperVertex_of_two_supports (subset_upperClosure _ (by simp [innerSet]))
      (show (1:ℝ) ≠ 4 by norm_num) <;> norm_num [innerSet,dual]
  rightEdge := by
    exact ⟨⟨(4,-1),by simp [innerSet],by norm_num,by norm_num [edgeSlope]⟩,
      by norm_num [Envelope.activity,innerSet,dual]⟩
  leftEdge := by
    exact ⟨⟨(-1,-12),by simp [innerSet],by norm_num,by norm_num [edgeSlope]⟩,
      by norm_num [Envelope.activity,innerSet,dual]⟩

def secondRays : VertexRays innerSet (4,-1) where
  toRight := some (-1)
  toLeft := some 1
  vertex := by
    apply upperVertex_of_two_supports (subset_upperClosure _ (by simp [innerSet]))
      (show (-1:ℝ) ≠ 1 by norm_num) <;> norm_num [innerSet,dual]
  rightEdge := by
    exact ⟨⟨(6,-3),by simp [innerSet],by norm_num,by norm_num [edgeSlope]⟩,
      by norm_num [Envelope.activity,innerSet,dual]⟩
  leftEdge := by
    exact ⟨⟨(1,-4),by simp [innerSet],by norm_num,by norm_num [edgeSlope]⟩,
      by norm_num [Envelope.activity,innerSet,dual]⟩

def first : PointCertificate innerSet roof ∅ where
  origin := (1,-4)
  rays := firstRays
  leftTime := 1
  rightTime := 1
  leftPos := one_pos
  rightPos := one_pos
  inside := by change _ ∈ interior region;norm_num [inside]
  leftExit := by change _ ∈ frontier region
                 rw [boundary,inside,rectangle];norm_num [VertexRays.leftPoint,firstRays]
  rightExit := by change _ ∈ frontier region
                  rw [boundary,inside,rectangle];norm_num [VertexRays.rightPoint,firstRays]

def second : PointCertificate innerSet roof ∅ where
  origin := (4,-1)
  rays := secondRays
  leftTime := 1
  rightTime := 1
  leftPos := one_pos
  rightPos := one_pos
  inside := by change _ ∈ interior region;norm_num [inside]
  leftExit := by change _ ∈ frontier region
                 rw [boundary,inside,rectangle];norm_num [VertexRays.leftPoint,secondRays]
  rightExit := by change _ ∈ frontier region
                  rw [boundary,inside,rectangle];norm_num [VertexRays.rightPoint,secondRays]

theorem horizontal (x : ℝ) (l : 0 ≤ x) (r : x ≤ 8) : (x,0) ∈ segment ℝ edge.a edge.b := by
  have a := (edge.graph_mem (convex_clippedRegion (convex_upperClosure roof) ∅)
    (x:=x) ⟨l,r⟩).1
  simpa [edge] using a

end DCH.Unified.Merger.DisjointCoreFront.HitCapacity
