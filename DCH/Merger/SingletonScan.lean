module

public import DCH.Merger.Static
import Mathlib.Tactic

/-! # Output-sensitive tangent scan from a finger on the other upper chain -/

@[expose] public section

namespace DCH.Merger

open Set

private theorem turn_iff_slope {u v c : Point} (huv : u.1 < v.1) (hvc : v.1 < c.1) :
    Scan.strictTurn u v c ↔ edgeSlope u c < edgeSlope u v := by
  unfold Scan.strictTurn edgeSlope
  rw [div_lt_div_iff₀ (sub_pos.mpr (huv.trans hvc)) (sub_pos.mpr huv)]
  constructor <;> intro h <;> linarith

private theorem visible_iff_turn {B : Finset Point} {u v c : Point}
    (hadj : Adjacent (upperVertices B) u v) (hvc : v.1 < c.1) :
    v ∈ upperVertices (insert c B : Finset Point) ↔ Scan.strictTurn u v c := by
  have huv := hadj.2.2.1
  have huB := upperVertices_subset _ hadj.1
  have hvB := upperVertices_subset _ hadj.2.1
  have hstrict : Scan.strictTurn u v c ↔ edgeSlope v c < edgeSlope u v :=
    (div_lt_div_iff₀ (sub_pos.mpr hvc) (sub_pos.mpr huv)).symm
  rw [hstrict]
  constructor
  · intro hv
    exact upperVertex_slopes hv (Finset.mem_insert_of_mem huB) (Finset.mem_insert_self ..) huv hvc
  · intro hs
    obtain ⟨_, hcol,hturn⟩ := upperVertex_iff_slopes.mp hadj.2.1
    apply upperVertex_iff_slopes.mpr
    refine ⟨Finset.mem_insert_of_mem hvB, ?_, ?_⟩
    · intro q hq he hn
      rcases Finset.mem_insert.mp hq with rfl | hq
      · exact (hvc.ne' he).elim
      · exact hcol q hq he hn
    · intro l hl r hr hlv hvr
      rcases Finset.mem_insert.mp hl with rfl | hlB
      · exact (hvc.asymm hlv).elim
      rcases Finset.mem_insert.mp hr with rfl | hr
      · have hdual := (le_edgeHeight_iff u v l).mp
          (upperEdge_support hadj l (subset_upperClosure _ hlB))
        rw [dual_eq_slope huv] at hdual
        exact hs.trans_le ((dual_le_left hlv _).mp hdual)
      · exact hturn _ hlB _ hr hlv hvr

/-- Linked traversal following immediate successors in the upper chain. -/
inductive Walk (B : Finset Point) : Point → List Point → Prop
  | nil {u : Point} : Walk B u []
  | step {u v : Point} {tail : List Point} :
      Adjacent (upperVertices B) u v → Walk B v tail → Walk B u (v::tail)

theorem Walk.mem_after {B : Finset Point} {u q : Point} {tail : List Point}
    (h : Walk B u tail) (hq : q ∈ tail) : q ∈ upperVertices B ∧ u.1 < q.1 := by
  induction h with
  | nil => simp at hq
  | step h₁ _ ih =>
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨h₁.2.1, h₁.2.2.1⟩
    · obtain ⟨hv,hx⟩ := ih hq
      exact ⟨hv,h₁.2.2.1.trans hx⟩

/-- The loop emits only successful steps and stops at the first failed test.
Its cost counts one inspection for each attempted step, including the terminal one. -/
noncomputable def tangentScan (c u : Point) : List Point → List Point × ℕ
  | [] => ([], 1)
  | v :: tail =>
    if v.1 < c.1 ∧ Scan.strictTurn u v c then
      let (output, visits) := tangentScan c v tail
      (v :: output, visits+1)
    else ([], 1)

theorem tangentScan_cost (c u : Point) (tail : List Point) :
    (tangentScan c u tail).2 = (tangentScan c u tail).1.length + 1 := by
  induction tail generalizing u with
  | nil => rfl
  | cons v tail ih =>
    simp only [tangentScan]
    split
    · simp [ih v, Nat.add_assoc]
    · rfl

private theorem invisible_after_failure {B : Finset Point} {c u v q : Point}
    (hadj : Adjacent (upperVertices B) u v) (hvc : v.1 < c.1) (hn : ¬ Scan.strictTurn u v c)
    (hqB : q ∈ B) (hvq : v.1 < q.1) (hqc : q.1 < c.1) :
    q ∉ upperVertices (insert c B : Finset Point) := by
  intro hv
  have huv := hadj.2.2.1
  have huq := huv.trans hvq
  have hv' := upperVertex_slopes hv
    (Finset.mem_insert_of_mem (upperVertices_subset _ hadj.1)) (Finset.mem_insert_self ..) huq hqc
  have hturn : Scan.strictTurn u q c :=
    (div_lt_div_iff₀ (sub_pos.mpr hqc) (sub_pos.mpr huq)).mp hv'
  have hcut := (turn_iff_slope huq hqc).mp hturn
  have hsup := (le_edgeHeight_iff u v q).mp (upperEdge_support hadj q (subset_upperClosure _ hqB))
  exact hn ((turn_iff_slope huv hvc).mpr (hcut.trans_le ((dual_le_right huq _).mp hsup)))

open Classical in
/-- The singleton scan reads every newly traversed point before the contact and
then one terminal entry. Its geometric output consists exactly of all union
vertices strictly before the singleton in the supplied linked suffix. -/
theorem singletonTangentScan {B : Finset Point} (c u : Point) {tail : List Point}
    (walk : Walk B u tail) :
    (tangentScan c u tail).1 =
      tail.filter (fun v => decide (v.1 < c.1 ∧ v ∈ upperVertices (insert c B : Finset Point))) ∧
    (tangentScan c u tail).2 = (tangentScan c u tail).1.length + 1 := by
  classical
  refine ⟨?_, tangentScan_cost ..⟩
  induction walk with
  | nil => rfl
  | @step u v tail hadj walk ih =>
    simp only [tangentScan,List.filter_cons]
    by_cases hgo : v.1 < c.1 ∧ Scan.strictTurn u v c
    · have hv := (visible_iff_turn hadj hgo.1).mpr hgo.2
      have hkeep := And.intro hgo.1 hv
      simp only [hgo,hkeep,ih]; simp
    · have hn : ¬ (v.1 < c.1 ∧ v ∈ upperVertices (insert c B : Finset Point)) :=
        fun h => hgo ⟨h.1,(visible_iff_turn hadj h.1).mp h.2⟩
      simp only [hgo, hn, decide_false, ↓reduceIte, Bool.false_eq_true]
      symm
      apply List.filter_eq_nil_iff.mpr
      intro q hq
      obtain ⟨hqv,hvq⟩ := walk.mem_after hq
      simp only [decide_eq_true_eq]
      intro h
      have hvc := hvq.trans h.1
      exact invisible_after_failure hadj hvc (fun ht => hgo ⟨hvc,ht⟩)
        (upperVertices_subset _ hqv) hvq h.1 h.2

/-- The same abscissa-reflection as used for the right-hand finger. -/
def reflectX (p : Point) : Point := (-p.1,p.2)

@[simp] theorem reflectX_involutive (p : Point) : reflectX (reflectX p) = p := by
  simp [reflectX]

private theorem reflect_slope (a b : Point) :
    edgeSlope (reflectX a) (reflectX b) = -edgeSlope b a := by
  simp [edgeSlope,reflectX]
  ring_nf

theorem reflect_upperVertex {B : Finset Point} {p : Point} :
    p ∈ upperVertices B → reflectX p ∈ upperVertices (B.image reflectX) := by
  intro hv
  obtain ⟨hp,hcol,hturn⟩ := upperVertex_iff_slopes.mp hv
  apply upperVertex_iff_slopes.mpr
  refine ⟨Finset.mem_image_of_mem _ hp, ?_, ?_⟩
  · intro q hq he hn
    obtain ⟨q',hq',rfl⟩ := Finset.mem_image.mp hq
    apply hcol _ hq' (neg_inj.mp he)
    exact fun h => hn (congrArg reflectX h)
  · intro l hl r hr hlp hpr
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hr
    rw [reflect_slope,reflect_slope,neg_lt_neg_iff]
    exact hturn b hb a ha (neg_lt_neg_iff.mp hpr) (neg_lt_neg_iff.mp hlp)

@[simp] theorem reflect_upperVertex_iff {B : Finset Point} {p : Point} :
    reflectX p ∈ upperVertices (B.image reflectX) ↔ p ∈ upperVertices B := by
  refine ⟨fun h => ?_, reflect_upperVertex⟩
  simpa [Finset.image_image, Function.comp_def] using reflect_upperVertex h

private theorem reflect_adjacent {B : Finset Point} {p q : Point}
    (h : Adjacent (upperVertices B) p q) :
    Adjacent (upperVertices (B.image reflectX)) (reflectX q) (reflectX p) := by
  refine ⟨reflect_upperVertex h.2.1, reflect_upperVertex h.1, neg_lt_neg h.2.2.1, ?_⟩
  intro x hx hqx
  have hv : reflectX x ∈ upperVertices B := by
    apply (reflect_upperVertex_iff (p := reflectX x)).mp
    rwa [reflectX_involutive]
  by_contra! hpx
  change x.1 < -p.1 at hpx
  have hrp : p.1 < (reflectX x).1 := by change p.1 < -x.1; linarith
  have := h.2.2.2 _ hv hrp
  change q.1 ≤ -x.1 at this
  change -q.1 < x.1 at hqx
  linarith

/-- A walk following immediate predecessors in the original chain. -/
inductive BackWalk (B : Finset Point) : Point → List Point → Prop
  | nil {u : Point} : BackWalk B u []
  | step {u v : Point} {tail : List Point} :
      Adjacent (upperVertices B) v u → BackWalk B v tail → BackWalk B u (v::tail)

theorem BackWalk.reflect {B : Finset Point} {u : Point} {tail : List Point}
    (h : BackWalk B u tail) : Walk (B.image reflectX) (reflectX u) (tail.map reflectX) := by
  induction h with
  | nil => exact .nil
  | step ha _ ih => exact .step (reflect_adjacent ha) ih

/-- Right-hand scan uses reflected coordinates only in the orientation test on
the three inspected records. No copy of the supplied suffix is required. -/
noncomputable def tangentScanRight (c u : Point) : List Point → List Point × ℕ
  | [] => ([], 1)
  | v :: tail =>
    if c.1 < v.1 ∧ Scan.strictTurn (reflectX u) (reflectX v) (reflectX c) then
      let (output, visits) := tangentScanRight c v tail
      (v :: output, visits+1)
    else ([], 1)

private theorem tangentScanRight_reflect (c u : Point) (tail : List Point) :
    tangentScan (reflectX c) (reflectX u) (tail.map reflectX) =
      ((tangentScanRight c u tail).1.map reflectX, (tangentScanRight c u tail).2) := by
  induction tail generalizing u with
  | nil => rfl
  | cons v tail ih =>
    simp only [List.map_cons,tangentScan,tangentScanRight]
    have hr : (reflectX v).1 < (reflectX c).1 ↔ c.1 < v.1 := neg_lt_neg_iff
    simp only [hr]
    split
    · simp [ih v]
    · rfl

open Classical in
theorem singletonTangentScanRight {B : Finset Point} (c u : Point) {tail : List Point}
    (walk : BackWalk B u tail) :
    (tangentScanRight c u tail).1 =
      tail.filter (fun v => decide (c.1 < v.1 ∧ v ∈ upperVertices (insert c B : Finset Point))) ∧
    (tangentScanRight c u tail).2 = (tangentScanRight c u tail).1.length + 1 := by
  classical
  obtain ⟨hout,hcost⟩ := singletonTangentScan (reflectX c) (reflectX u) walk.reflect
  rw [tangentScanRight_reflect] at hout hcost
  refine ⟨?_, by simpa only [List.length_map] using hcost⟩
  have hf : ∀ v : Point, (reflectX v).1 < (reflectX c).1 ↔ c.1 < v.1 := fun _ => neg_lt_neg_iff
  apply_fun List.map reflectX at hout
  simpa only [List.filter_map, List.map_map, Function.comp_def, reflectX_involutive, List.map_id',
    ← Finset.image_insert, reflect_upperVertex_iff, hf] using hout

end DCH.Merger
