module

public import DCH.Merger.Roof
import Mathlib.Tactic

/-! # The full boundary represented by a finite upper chain

The highest point in each column comes from the polygonal roof. The two
extreme columns contribute downward rays, including the coincident rays of
a singleton.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

theorem edge_shape {L : List Point} (hs : L.Pairwise (fun p q => p.1 < q.1))
    {e : Edge} (he : e ∈ edges L) : e.l ∈ L ∧
    (e.l = e.r ∨ Adjacent (↑L.toFinset) e.l e.r) := by
  induction L using edges.induct with
  | case1 => simp [edges] at he
  | case2 a =>
    simp [edges] at he
    simp [he]
  | case3 a b L ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp he with rfl | ht
    · refine ⟨by simp,.inr ⟨by simp,by simp,ha b (by simp),?_⟩⟩
      intro q hq hq'
      rcases (by simpa using hq : q = a ∨ q = b ∨ q ∈ L) with rfl|rfl|hq
      · exact (lt_irrefl _ hq').elim
      · rfl
      · exact ((List.pairwise_cons.mp hb).1 _ hq).le
    · obtain ⟨hl,hh⟩ := ih hb ht
      refine ⟨List.mem_cons_of_mem _ hl,hh.imp_right ?_⟩
      rintro ⟨hl',hr,heq,hn⟩
      refine ⟨by simpa using Or.inr hl,by simpa using Or.inr (List.mem_toFinset.mp hr),heq,?_⟩
      intro q hq hq'
      rcases List.mem_cons.mp (List.mem_toFinset.mp hq) with rfl|hq
      · exact ((ha _ hl).asymm hq').elim
      · exact hn q (List.mem_toFinset.mpr hq) hq'

private theorem graph_top {S : Finset Point} {p : Point} (h : Graph (edges (UpperChain S)) p) :
    p ∈ upperClosure S ∧ ∀ y, (p.1,y) ∈ upperClosure S → y ≤ p.2 := by
  obtain ⟨e,he,hp⟩ := h
  obtain ⟨hl,eq|hadj⟩ := edge_shape (upperChain_increasing S) he
  · have hx := hp.1
    rw [← eq] at hx
    rw [Edge.at_left hp (hx.2.antisymm hx.1)]
    exact ⟨(mem_upperChain.mp hl).1,fun _ h => upperVertex_top (mem_upperChain.mp hl) h⟩
  · have adj : Adjacent (upperVertices S) e.l e.r := by
      simpa only [Adjacent,Finset.mem_coe,List.mem_toFinset,mem_upperChain] using hadj
    refine ⟨(mem_upperClosure_over_edge adj hp.1).mpr hp.2.le,?_⟩
    intro y hy
    exact (upperEdge_support adj _ hy).trans_eq hp.2.symm

private theorem closure_span {S : Finset Point} {p : Point} (h : p ∈ upperClosure S) :
    Spans (UpperChain S) p.1 := by
  let V := vertexFinset S
  have hv : (V : Set Point) = upperVertices S := by ext; simp [V]
  have hcl : p ∈ upperClosure V := by rw [hv,upperClosure_upperVertices]; exact h
  have hn : V.Nonempty := by
    by_contra! he
    simp [he] at hcl
  obtain ⟨a,ha,hm⟩ := V.exists_min_image Prod.fst hn
  obtain ⟨b,hb,hn'⟩ := V.exists_max_image Prod.fst hn
  exact ⟨⟨a,mem_upperChain.mpr (mem_vertexFinset.mp ha),VertexRays.closure_x_ge hm hcl⟩,
    ⟨b,mem_upperChain.mpr (mem_vertexFinset.mp hb),VertexRays.closure_x_le hn' hcl⟩⟩

/-- The closed region represented by the roof, on its exact horizontal domain. -/
theorem closure_iff_roof {S : Finset Point} {p : Point} :
    p ∈ upperClosure S ↔ Spans (UpperChain S) p.1 ∧ p.2 ≤ roof (UpperChain S) p.1 := by
  have top (h : Spans (UpperChain S) p.1) := graph_top ((graph_roof (upperChain_increasing S)
    (p.1,roof (UpperChain S) p.1)).mpr ⟨h,rfl⟩)
  constructor
  · intro hp
    exact ⟨closure_span hp,(top (closure_span hp)).2 _ hp⟩
  · rintro ⟨hs,hy⟩
    obtain ⟨z,hz,hm⟩ := (top hs).1
    exact ⟨z,hy.trans hz,hm⟩

/-- Both strict inequalities on the abscissa distinguish the interior columns. -/
def InnerSpan (L : List Point) (x : ℝ) : Prop :=
  (∃ a ∈ L, a.1 < x) ∧ ∃ b ∈ L, x < b.1

theorem interior_iff_roof {S : Finset Point} {p : Point} :
    p ∈ interior (upperClosure S) ↔
    InnerSpan (UpperChain S) p.1 ∧ p.2 < roof (UpperChain S) p.1 := by
  constructor
  · intro hp
    obtain ⟨ε,he,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
    have inside (z : Point) (h₁ : |z.1-p.1| < ε) (h₂ : |z.2-p.2| < ε) : z ∈ upperClosure S :=
      hball (by simpa [Metric.mem_ball,Prod.dist_eq,Real.dist_eq] using And.intro h₁ h₂)
    have half : |ε/2| < ε := by rw [abs_of_pos (half_pos he)]; linarith
    have left := inside (p.1-ε/2,p.2) (by simpa using half) (by simp [he])
    have right := inside (p.1+ε/2,p.2) (by simpa using half) (by simp [he])
    have up := inside (p.1,p.2+ε/2) (by simp [he]) (by simpa using half)
    obtain ⟨a,ha,hl⟩ := (closure_span left).1
    obtain ⟨b,hb,hr⟩ := (closure_span right).2
    refine ⟨⟨⟨a,ha,hl.trans_lt (by dsimp; linarith)⟩,⟨b,hb,lt_of_lt_of_le (by dsimp; linarith) hr⟩⟩,?_⟩
    exact lt_of_lt_of_le (by linarith : p.2 < p.2+ε/2) (closure_iff_roof.mp up).2
  · rintro ⟨⟨⟨a,ha,hl⟩,⟨b,hb,hr⟩⟩,hy⟩
    let U := {q : Point | a.1 < q.1} ∩ {q : Point | q.1 < b.1} ∩
      {q : Point | q.2 < roof (UpperChain S) q.1}
    apply mem_interior.mpr
    refine ⟨U,?_,?_,⟨⟨hl,hr⟩,hy⟩⟩
    · rintro q ⟨⟨hq,hq'⟩,hq''⟩
      exact closure_iff_roof.mpr ⟨⟨⟨a,ha,le_of_lt hq⟩,⟨b,hb,le_of_lt hq'⟩⟩,le_of_lt hq''⟩
    · exact ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter
        (isOpen_lt continuous_snd ((roof_continuous (upperChain_increasing S)).comp continuous_fst))

def EndRay (L : List Point) (p : Point) : Prop :=
  Spans L p.1 ∧ ¬ InnerSpan L p.1 ∧ p.2 ≤ roof L p.1

/-- The finite graph together with the two downward end rays is exactly the
topological frontier used by the paper. -/
theorem upperHull_iff_graph_or_ray {S : Finset Point} (p : Point) :
    p ∈ upperHull S ↔ Graph (edges (UpperChain S)) p ∨ EndRay (UpperChain S) p := by
  rw [upperHull,frontier,(isClosed_upperClosure S).closure_eq]
  simp only [mem_sdiff,closure_iff_roof,interior_iff_roof,graph_roof (upperChain_increasing S),EndRay]
  grind

end DCH.Merger.Overlay
