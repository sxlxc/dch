module

public import DCH.Merger.Crossings
public import DCH.Merger.Rays
import Mathlib.Tactic

/-! # The roof and the polarity of a streak

On the common horizontal domain the closed finite chains are graphs of
continuous piecewise-affine functions. Their order is constant on every
interval on which the computed contact list is empty.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger.Overlay
open Set

def roof : List Point → ℝ → ℝ
  | [], _ => 0
  | [a], _ => a.2
  | a::b::tail, x => if x ≤ b.1 then edgeHeight a b x else roof (b::tail) x

private theorem roof_first {a : Point} {A : List Point}
    (h : (a::A).Pairwise (fun p q => p.1 < q.1)) : roof (a::A) a.1 = a.2 := by
  cases A with
  | nil => rfl
  | cons b B =>
    simp [roof,edgeHeight,((List.pairwise_cons.mp h).1 b (by simp)).le]

private theorem right_height {a b : Point} (h : a.1 < b.1) : edgeHeight a b b.1 = b.2 :=
  (Edge.on_right (e := ⟨a,b⟩) (.inl h)).2.symm

theorem roof_continuous {L : List Point} (h : L.Pairwise (fun p q => p.1 < q.1)) :
    Continuous (roof L) := by
  induction L using edges.induct with
  | case1 => exact continuous_const
  | case2 a => exact continuous_const
  | case3 a b L ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    change Continuous (fun x : ℝ => if x ≤ b.1 then edgeHeight a b x else roof (b::L) x)
    apply continuous_if_le (f := id) (g := fun _ => b.1) continuous_id continuous_const
    · exact (show Continuous (edgeHeight a b) by unfold edgeHeight; fun_prop).continuousOn
    · exact (ih hb).continuousOn
    · rintro x rfl
      exact (right_height (ha b (by simp))).trans (roof_first hb).symm

/-- The closed horizontal span of all input vertices. -/
def Spans (L : List Point) (x : ℝ) : Prop :=
  (∃ a ∈ L, a.1 ≤ x) ∧ ∃ b ∈ L, x ≤ b.1

private theorem span_cons {a : Point} {L : List Point}
    (ha : ∀ b ∈ L, a.1 < b.1) (x : ℝ) :
    Spans (a::L) x ↔ a.1 ≤ x ∧ (x ≤ a.1 ∨ ∃ b ∈ L, x ≤ b.1) := by
  simp [Spans]
  grind

theorem graph_roof {L : List Point} (h : L.Pairwise (fun p q => p.1 < q.1)) (p : Point) :
    Graph (edges L) p ↔ Spans L p.1 ∧ p.2 = roof L p.1 := by
  induction L using edges.induct with
  | case1 => simp [Spans,edges,Graph]
  | case2 a =>
    simp [Spans,edges,Graph,Edge.On,roof,edgeHeight,edgeSlope]
  | case3 a b L ih =>
    obtain ⟨ha,hb⟩ := List.pairwise_cons.mp h
    have hab := ha b (by simp)
    have htail := (List.pairwise_cons.mp hb).1
    have cons_graph : Graph (edges (a::b::L)) p ↔
        (Edge.On ⟨a,b⟩ p ∨ Graph (edges (b::L)) p) := by simp [edges,Graph]
    rw [cons_graph,ih hb,span_cons ha,span_cons htail]
    simp only [Edge.On,mem_Icc,roof]
    by_cases hx : p.1 ≤ b.1
    · simp only [hx,↓reduceIte]
      constructor
      · rintro (⟨⟨hl,_⟩,h⟩ | ⟨⟨hl,_⟩,h⟩)
        · exact ⟨⟨hl,Or.inr ⟨b,by simp,hx⟩⟩,h⟩
        · have eq := hx.antisymm hl
          rw [eq,roof_first hb] at h
          exact ⟨⟨hab.le.trans hl,Or.inr ⟨b,by simp,hx⟩⟩,by rwa [eq,right_height hab]⟩
      · rintro ⟨⟨hl,_⟩,h⟩
        exact .inl ⟨⟨hl,True.intro⟩,h⟩
    · simp only [hx,↓reduceIte]
      have hba := (lt_of_not_ge hx).le
      have haa := hab.trans (lt_of_not_ge hx)
      simp [haa.le,haa.not_ge,hba,hx]

/-- Equality throughout the interval is detected by the computed list. Thus
one comparison anywhere in a contact-free interval fixes its polarity. -/
theorem streak_polarity {A B : List Point} (ha : A.Pairwise (fun p q => p.1 < q.1))
    (hb : B.Pairwise (fun p q => p.1 < q.1)) {u v : ℝ} (huv : u ≤ v)
    (dom : ∀ x ∈ Icc u v, Spans A x ∧ Spans B x)
    (clear : ∀ x ∈ Icc u v, ∀ c ∈ (contacts A B).1, ¬ c.On (x,roof A x)) :
    roof A u < roof B u ↔ roof A v < roof B v := by
  let diff := fun x => roof A x - roof B x
  have cont : Continuous diff := (roof_continuous ha).sub (roof_continuous hb)
  have ne (x : ℝ) (hx : x ∈ Icc u v) : diff x ≠ 0 := by
    intro eq
    obtain ⟨sa,sb⟩ := dom x hx
    have heights : roof A x = roof B x := sub_eq_zero.mp eq
    obtain ⟨c,hc,hp⟩ := (contacts_correct ha hb (x,roof A x)).mpr
      ⟨(graph_roof ha _).mpr ⟨sa,rfl⟩,(graph_roof hb _).mpr ⟨sb,heights⟩⟩
    exact clear x hx c hc hp
  rw [← sub_neg,← sub_neg (a := roof A v)]
  change diff u < 0 ↔ diff v < 0
  constructor
  · intro hu
    by_contra! hv
    obtain ⟨w,hw,eq⟩ := intermediate_value_Icc huv cont.continuousOn ⟨hu.le,hv⟩
    exact ne w hw eq
  · intro hv
    by_contra! hu
    obtain ⟨w,hw,eq⟩ := intermediate_value_Icc' huv cont.continuousOn ⟨hv.le,hu⟩
    exact ne w hw eq

end DCH.Merger.Overlay
