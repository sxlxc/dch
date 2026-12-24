module
public import DCH.Unified.Merger.DisjointCoreFront.HitCapacity
public import DCH.Merger.InitialDirectional
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront.HitCapacity
open DCH.Merger Overlay DisjointCore
open scoped Classical

theorem source_full : (UpperChain innerSet).toFinset = innerSet := by
  ext p
  rw [List.mem_toFinset,mem_upperChain]
  refine ⟨fun h => upperVertices_subset _ h,?_⟩
  simp only [innerSet,Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl|rfl|rfl)
  · apply upperVertex_of_two_supports (subset_upperClosure _ (by simp))
      (show (5:ℝ) ≠ 6 by norm_num) <;> norm_num [dual]
  · exact firstRays.vertex
  · exact secondRays.vertex
  apply upperVertex_of_two_supports (subset_upperClosure _ (by simp))
    (show (-2:ℝ) ≠ -3 by norm_num) <;> norm_num [dual]

theorem roof_full : (UpperChain roof).toFinset = roof := by
  ext p
  rw [List.mem_toFinset,mem_upperChain]
  refine ⟨fun h => upperVertices_subset _ h,?_⟩
  simp only [roof,Finset.mem_insert,Finset.mem_singleton]
  rintro (rfl|rfl)
  · apply upperVertex_of_two_supports (subset_upperClosure _ (by simp))
      (show (1:ℝ) ≠ 2 by norm_num) <;> norm_num [dual]
  apply upperVertex_of_two_supports (subset_upperClosure _ (by simp))
    (show (-1:ℝ) ≠ -2 by norm_num) <;> norm_num [dual]

def lastRays : VertexRays innerSet (6,-3) where
  toRight := none
  toLeft := some (-1)
  vertex := mem_upperChain.mp (List.mem_toFinset.mp (by rw [source_full];simp [innerSet]))
  rightEdge := by norm_num [innerSet]
  leftEdge := by
    exact ⟨⟨(4,-1),by simp [innerSet],by norm_num,by norm_num [edgeSlope]⟩,
      by norm_num [Envelope.activity,innerSet,dual]⟩

def lastCert : PointCertificate innerSet roof ∅ where
  origin := (6,-3)
  rays := lastRays
  leftTime := 3
  rightTime := 2
  leftPos := by norm_num
  rightPos := by norm_num
  inside := by change _ ∈ interior region;norm_num [inside]
  leftExit := by change _ ∈ frontier region
                 rw [boundary,inside,rectangle];norm_num [VertexRays.leftPoint,lastRays]
  rightExit := by change _ ∈ frontier region
                  rw [boundary,inside,rectangle];norm_num [VertexRays.rightPoint,lastRays]

theorem maximal_three : PointCertificate.Maximal {first,second,lastCert} := by
  constructor
  · have apart : Disjoint first.interval second.interval := by
      apply Set.disjoint_left.mpr
      intro z hz hw
      have l := hz.2
      have r := hw.1
      change z ≤ 1+1 at l
      change 4-1 ≤ z at r
      linarith
    have far : Disjoint first.interval lastCert.interval := by
      apply Set.disjoint_left.mpr
      intro z hz hw
      exact (show ¬ (1:ℝ)+1 ≥ 6 by norm_num) (le_trans hw.1 hz.2)
    have tail : Disjoint second.interval lastCert.interval := by
      apply Set.disjoint_left.mpr
      intro z hz hw
      exact (show ¬ (4:ℝ)+1 ≥ 6 by norm_num) (le_trans hw.1 hz.2)
    intro c hc d hd ne
    simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at hc hd
    rcases hc with rfl|rfl|rfl <;> rcases hd with rfl|rfl|rfl <;>
      first | contradiction | exact apart | exact apart.symm | exact far | exact far.symm |
        exact tail | exact tail.symm
  intro c
  have m : c.origin ∈ innerSet := upperVertices_subset _ c.rays.vertex
  have dom : c.origin ∈ interior region := c.inside
  have pos : 0 < c.origin.1 := by rw [inside] at dom;exact dom.1.1
  simp only [innerSet,Finset.mem_insert,Finset.mem_singleton] at m
  rcases m with e|e|e|e
  · norm_num [e] at pos
  · exact ⟨first,by simp,c.origin.1,c.origin_mem,by rw [e];exact first.origin_mem⟩
  · exact ⟨second,by simp,c.origin.1,c.origin_mem,by rw [e];exact second.origin_mem⟩
  exact ⟨lastCert,by simp,c.origin.1,c.origin_mem,by rw [e];exact lastCert.origin_mem⟩

def sample := ({first,second,lastCert} : Finset (PointCertificate innerSet roof ∅))

theorem sample_card : sample.card = 3 := by
  have ne (a b : PointCertificate innerSet roof ∅) (h : a.origin.1 ≠ b.origin.1) : a ≠ b :=
    fun e => h (by rw [e])
  have ab := ne first second (by norm_num [first,second])
  have ac := ne first lastCert (by norm_num [first,lastCert])
  have bc := ne second lastCert (by norm_num [second,lastCert])
  simp [sample,ab,ac,bc]

theorem sample_hits :
    (sample.filter fun c => c.left ∈ segment ℝ edge.a edge.b).card +
    (sample.filter fun c => c.right ∈ segment ℝ edge.a edge.b).card = 4 := by
  have a : first.right ∈ segment ℝ edge.a edge.b := by
    change ((1+1,-4+1*4) : Point) ∈ _
    norm_num
    exact horizontal 2 (by norm_num) (by norm_num)
  have b : second.right ∈ segment ℝ edge.a edge.b := by
    change ((4+1,-1+1*1) : Point) ∈ _
    norm_num
    exact horizontal 5 (by norm_num) (by norm_num)
  have c : second.left ∈ segment ℝ edge.a edge.b := by
    change ((4-1,-1-1*(-1)) : Point) ∈ _
    norm_num
    exact horizontal 3 (by norm_num) (by norm_num)
  have d : lastCert.left ∈ segment ℝ edge.a edge.b := by
    change ((6,-3+3) : Point) ∈ _
    norm_num
    exact horizontal 6 (by norm_num) (by norm_num)
  have two {u v : PointCertificate innerSet roof ∅} {P : PointCertificate innerSet roof ∅ → Prop}
      (hu : u ∈ sample) (hv : v ∈ sample) (ne : u.origin.1 ≠ v.origin.1)
      (pu : P u) (pv : P v) : 2 ≤ (sample.filter P).card := by
    exact Finset.one_lt_card.mpr ⟨u,Finset.mem_filter.mpr ⟨hu,pu⟩,v,
      Finset.mem_filter.mpr ⟨hv,pv⟩,fun e => ne (by rw [e])⟩
  exact le_antisymm (atMostFourRayHits edge sample maximal_three.1)
    (Nat.add_le_add (two (by simp [sample]) (by simp [sample])
      (by norm_num [second,lastCert]) c d) (two (by simp [sample]) (by simp [sample])
      (by norm_num [first,second]) a b))

end DCH.Unified.Merger.DisjointCoreFront.HitCapacity
