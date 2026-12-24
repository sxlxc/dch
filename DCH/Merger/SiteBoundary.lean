module

public import DCH.Merger.RefineInterior
public import DCH.Merger.Multiplicity
import Mathlib.Tactic

/-! The boundary cases of an aligned construction site. At an ordinary
transverse equality the splitter contains no record for the equality,
which lies strictly inside one inner edge. Its facing color is empty. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

variable {S T : Finset Point} {H : Finset Shortcut}
local notation "C" => PointCertificate S T H
local notation "B" => clippedRegion (upperClosure T) H

structure EdgeEquality (S T : Finset Point) (H : Finset Shortcut) where
  point : Point
  l : Point
  r : Point
  edge : Adjacent (upperVertices S) l r
  along : point ∈ segment ℝ l r
  column : point.1 ∈ Ioo l.1 r.1
  facing : point ∈ frontier (clippedRegion (upperClosure T) H)

theorem EdgeEquality.inner (e : EdgeEquality S T H) : e.point ∈ upperClosure S :=
  (convex_upperClosure S).segment_subset e.edge.1.1 e.edge.2.1.1 e.along

theorem EdgeEquality.no_vertex (e : EdgeEquality S T H) {v : Point} (hv : v ∈ upperVertices S) :
    v.1 ≠ e.point.1 := by
  intro same
  have lim := e.edge.2.2.2 v hv (e.column.1.trans_eq same.symm)
  exact e.column.2.not_ge (lim.trans_eq same)

inductive SiteEnd (S T : Finset Point) (H : Finset Shortcut)
  | selected (c : PointCertificate S T H)
  | equality (e : EdgeEquality S T H)

namespace SiteEnd
local notation "End" => SiteEnd S T H

def point : End → Point
  | .selected c => c.origin
  | .equality e => e.point

def redExit : End → Option Point
  | .selected c => some c.right
  | .equality _ => none

def blueExit : End → Option Point
  | .selected c => some c.left
  | .equality _ => none

def toRight : End → Point
  | .selected c => c.right
  | .equality e => e.point

def toLeft : End → Point
  | .selected c => c.left
  | .equality e => e.point

/-- Strict separation is required for a pair of distinct selected point
certificates. A ray may end on the same column as an equality. -/
def Ordered (p q : End) := p.point.1 < q.point.1 ∧ match p,q with
  | .selected a,.selected b => a.right.1 < b.left.1
  | _,_ => True

def Bits (read : ℝ → SiteInput S) (p q : End) (xs : List ℝ) (c : ProtectedColoring xs.length) :=
  ∀ i (hi : i < xs.length), c.inspect (i+1) =
    (decide (siteRed p.redExit (read xs[i])),decide (siteBlue q.blueExit (read xs[i])))

theorem Bits.uncolored {read : ℝ → SiteInput S} {p q : End} {xs c} (h : Bits read p q xs c)
    (i : ℕ) (hi : i < xs.length) : c.Uncolored (i+1) ↔
      ¬siteRed p.redExit (read xs[i]) ∧ ¬siteBlue q.blueExit (read xs[i]) := by
  have r := congrArg Prod.fst (h i hi)
  have b := congrArg Prod.snd (h i hi)
  simp [ProtectedColoring.inspect] at r b
  unfold ProtectedColoring.Uncolored
  grind

theorem bits_exist {read : ℝ → SiteInput S} (p q : End) {xs}
    (h : SiteRows read p.point q.point xs) : ∃ c : ProtectedColoring xs.length, Bits read p q xs c := by
  have ord : (xs.map read).Pairwise (fun a b => a.p.1 < b.p.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    simp only [List.getElem_map,h.key _ (List.getElem_mem _)]
    exact h.sorted.rel_getElem_of_lt (by simpa using hi) (by simpa using hj) lt
  obtain ⟨c,inspect⟩ := site_coloring (xs.map read) ord p.redExit q.blueExit
  refine ⟨⟨⟨c.redEnd.val,by simpa using c.redEnd.isLt⟩,⟨c.beforeBlue.val,by simpa using c.beforeBlue.isLt⟩⟩,?_⟩
  intro i hi
  have both := inspect i (by simpa using hi)
  simpa only [ProtectedColoring.inspect,List.getElem_map] using both

/-- A suspension verifies an entire gap. With one equality boundary this
checks its incident support line at the opposing exit. With two equalities
and no colored inputs the two equalities lie on the same edge. -/
theorem covered_gap (p q : End) (ord : Ordered p q)
    (covered : ∀ v : SiteInput S, v.p.1 ∈ Icc p.point.1 q.point.1 →
      siteRed p.redExit v ∨ siteBlue q.blueExit v) :
    Nonempty (SlabWitness S T H p.toRight q.toLeft) := by
  cases p with
  | selected a =>
    cases q with
    | selected b =>
      obtain ⟨g⟩ := coveredSite_gap a b ord.1 ord.2 (fun v ray range => by
        simpa [siteRed,siteBlue,redExit,blueExit] using covered ⟨v,ray⟩ range)
      exact ⟨.tangent a b g⟩
    | equality e =>
      have cmp : a.origin.1 ≤ e.l.1 := by
        by_contra! bad
        have impossible := e.edge.2.2.2 _ a.rays.vertex bad
        exact ord.1.not_ge (e.column.2.le.trans impossible)
      obtain ⟨ray⟩ := VertexRays.exists_at e.edge.1
      have color := covered ⟨_,ray⟩ ⟨cmp,e.column.1.le⟩
      have red : rightShadowTest ray a.right := by simpa [redExit,blueExit,siteRed,siteBlue] using color
      exact ⟨.boundaryRight ⟨_,_,_,_,e.edge,e.along,e.facing,a.rightExit,
        right_exit_above_outgoing_ray a ray e.edge cmp red⟩⟩
  | equality e =>
    cases q with
    | selected b =>
      have cmp := e.edge.2.2.2 _ b.rays.vertex (e.column.1.trans ord.1)
      obtain ⟨ray⟩ := VertexRays.exists_at e.edge.2.1
      have color := covered ⟨_,ray⟩ ⟨e.column.2.le,cmp⟩
      have blue : leftShadowTest ray b.left := by simpa [redExit,blueExit,siteRed,siteBlue] using color
      exact ⟨.boundaryLeft ⟨_,_,_,_,e.edge,e.along,e.facing,b.leftExit,
        left_exit_above_incoming_ray ray b e.edge cmp blue⟩⟩
    | equality f =>
      have same : (e.l,e.r) = (f.l,f.r) := by
        by_contra diff
        rcases edges_ordered upperVertex_x_injective e.edge f.edge diff with before | after
        · obtain ⟨ray⟩ := VertexRays.exists_at e.edge.2.1
          have c := covered ⟨_,ray⟩ ⟨e.column.2.le,before.trans f.column.1.le⟩
          simp [redExit,blueExit,siteRed,siteBlue] at c
        · exact ord.1.not_ge (f.column.2.le.trans (after.trans e.column.1.le))
      obtain ⟨eqL,eqR⟩ := Prod.mk.inj same
      exact ⟨.trivial e.l e.r e.edge e.point f.point e.along (by rw [eqL,eqR]; exact f.along) e.facing f.facing⟩

theorem pivot_interior (p q : End) (v : SiteInput S) (range : v.p.1 ∈ Icc p.point.1 q.point.1)
    (noL : ¬siteRed p.redExit v) (noR : ¬siteBlue q.blueExit v) :
    v.p.1 ∈ Ioo p.point.1 q.point.1 := by
  constructor
  · apply lt_of_le_of_ne range.1
    cases p with
    | equality e => exact (e.no_vertex v.ray.vertex).symm
    | selected a =>
      intro eq
      exact noL ⟨a.right,rfl,Or.inl (eq ▸ a.origin_mem.2)⟩
  · apply lt_of_le_of_ne range.2
    cases q with
    | equality e => exact e.no_vertex v.ray.vertex
    | selected b =>
      intro eq
      exact noR ⟨b.left,rfl,Or.inl (eq ▸ b.origin_mem.1)⟩

theorem select_pivot (p q : End) (v : SiteInput S) (range : v.p.1 ∈ Icc p.point.1 q.point.1)
    (noL : ¬siteRed p.redExit v) (noR : ¬siteBlue q.blueExit v) (inside : v.p ∈ interior B) :
    ∃ c : C, c.origin = v.p ∧ Ordered p (.selected c) ∧ Ordered (.selected c) q := by
  obtain ⟨c,eq⟩ := PointCertificate.exists_at v.ray.vertex inside
  obtain ⟨sl,sr⟩ := v.ray.directions_congr c.rays eq.symm
  have mid := pivot_interior p q v range noL noR
  refine ⟨c,eq,⟨by simpa only [point,eq] using mid.1,?_⟩,by simpa only [point,eq] using mid.2,?_⟩
  · cases p with
    | equality => trivial
    | selected a =>
      apply lt_of_not_ge
      intro le
      refine noL ⟨a.right,rfl,?_⟩
      simpa only [rightShadowTest,sl,←eq] using (rightTest_iff a c).mpr le
  · cases q with
    | equality => trivial
    | selected b =>
      apply lt_of_not_ge
      intro le
      refine noR ⟨b.left,rfl,?_⟩
      simpa only [leftShadowTest,sr,←eq] using (leftTest_iff c b).mpr le

end SiteEnd
end DCH.Merger
