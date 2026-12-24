module

public import DCH.Geometry.Edges
import Mathlib.Tactic

/-! # Linear upper-chain scan on sorted input

The scan works right to left and prepends to a linked stack, so its final
order is increasing. A visit examines at most two stack cells and performs
a fixed number of arithmetic operations and comparisons. The cost returned
alongside the stack counts these visits, including visits at an empty stack.
-/

@[expose] public section

namespace DCH.Scan

open Set

private structure Cap (L : List Point) : Prop where
  sorted : L.Pairwise (fun a b => a.1 < b.1)
  turn : ∀ a ∈ L, ∀ b ∈ L, ∀ c ∈ L, a.1 < b.1 → b.1 < c.1 → edgeSlope b c < edgeSlope a b

private theorem cap_nil : Cap [] := ⟨.nil, by simp⟩

private theorem Cap.tail {q : Point} {L : List Point} (h : Cap (q::L)) : Cap L :=
  ⟨h.sorted.tail, fun a ha b hb c hc => h.turn a (List.mem_cons_of_mem _ ha)
    b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc)⟩

private theorem slope_between {p q r : Point} (hpq : p.1 < q.1) (hqr : q.1 < r.1)
    (h : edgeSlope q r < edgeSlope p q) :
    edgeSlope q r < edgeSlope p r ∧ edgeSlope p r < edgeSlope p q := by
  unfold edgeSlope at *
  rw [div_lt_div_iff₀ (sub_pos.mpr hqr) (sub_pos.mpr hpq)] at h
  rw [div_lt_div_iff₀ (sub_pos.mpr hqr) (sub_pos.mpr (hpq.trans hqr)),
    div_lt_div_iff₀ (sub_pos.mpr (hpq.trans hqr)) (sub_pos.mpr hpq)]
  constructor <;> linarith

private theorem Cap.prepend {p : Point} {L : List Point} (h : Cap L)
    (hx : ∀ q ∈ L, p.1 < q.1)
    (hfirst : ∀ q r tail, L = q::r::tail → edgeSlope q r < edgeSlope p q) : Cap (p::L) := by
  refine ⟨.cons hx h.sorted, ?_⟩
  intro a ha b hb c hc hab hbc
  rcases List.mem_cons.mp hc with rfl | hcL
  · rcases List.mem_cons.mp hb with rfl | hb
    · exact (lt_irrefl _ hbc).elim
    · exact ((hx _ hb).asymm hbc).elim
  rcases List.mem_cons.mp hb with rfl | hbL
  · rcases List.mem_cons.mp ha with rfl | ha
    · exact (lt_irrefl _ hab).elim
    · exact ((hx _ ha).asymm hab).elim
  rcases List.mem_cons.mp ha with rfl | ha
  · cases L with
    | nil => simp at hbL
    | cons q tail =>
      have hq := List.mem_cons_self (a := q) (l := tail)
      have hpq := hx _ hq
      have hbound : ∀ z ∈ tail, edgeSlope q z < edgeSlope a q := by
        intro z hz
        cases tail with
        | nil => simp at hz
        | cons r rest =>
          have hqr := (List.pairwise_cons.mp h.sorted).1 r (by simp)
          have hstrict := hfirst _ _ _ rfl
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hstrict
          · have hrz := (List.pairwise_cons.mp h.sorted.tail).1 z hz
            have ht := h.turn q hq r (by simp) z (by simp [hz]) hqr hrz
            exact (slope_between hqr hrz ht).2.trans hstrict
      rcases List.mem_cons.mp hbL with rfl | hbT
      · rcases List.mem_cons.mp hcL with rfl | hcT
        · exact (lt_irrefl _ hbc).elim
        · exact hbound _ hcT
      · have hqb := (List.pairwise_cons.mp h.sorted).1 b hbT
        have ht := h.turn q hq b hbL c hcL hqb hbc
        exact ht.trans (slope_between hpq hqb (hbound _ hbT)).1
  · exact h.turn a ha b hbL c hcL hab hbc

private theorem Cap.vertices {L : List Point} (h : Cap L) :
    (↑L.toFinset : Set Point) = upperVertices L.toFinset := by
  refine Subset.antisymm ?_ (upperVertices_subset _)
  intro p hp
  apply upperVertex_iff_slopes.mpr
  refine ⟨hp, ?_, ?_⟩
  · intro q hq he hn
    have hxa := List.pairwise_map.mpr h.sorted
    have hd : (L.map Prod.fst).Nodup := hxa.imp (R := fun x y : ℝ => x < y) (by intro x y; exact LT.lt.ne)
    have hnd : L.Nodup := h.sorted.imp (fun hxy he => (he ▸ hxy).false)
    have hi := (List.nodup_map_iff_inj_on hnd).mp hd
    exact (hn (hi q (List.mem_toFinset.mp hq) p (List.mem_toFinset.mp hp) he)).elim
  · intro a ha b hb
    exact h.turn a (List.mem_toFinset.mp ha) p (List.mem_toFinset.mp hp) b (List.mem_toFinset.mp hb)

inductive Action | dropNew | dropHead | keep

/-- Sign test for a strict upper turn. Cross multiplication avoids division. -/
abbrev strictTurn (p q r : Point) : Prop :=
  (r.2-q.2)*(q.1-p.1) < (q.2-p.2)*(r.1-q.1)

private theorem strictTurn_iff {p q r : Point} (hpq : p.1 < q.1) (hqr : q.1 < r.1) :
    strictTurn p q r ↔ edgeSlope q r < edgeSlope p q :=
  (div_lt_div_iff₀ (sub_pos.mpr hqr) (sub_pos.mpr hpq)).symm

noncomputable def action (p q : Point) (tail : List Point) : Action :=
  if p.1 = q.1 then
    if p.2 ≤ q.2 then .dropNew else .dropHead
  else
    match tail with
    | [] => .keep
    | r::_ => if strictTurn p q r then .keep else .dropHead

/-- One insertion on the left. Its second component counts visited stack positions. -/
noncomputable def push (p : Point) : List Point → List Point × ℕ
  | [] => ([p], 1)
  | q :: tail => match action p q tail with
    | .dropNew => (q::tail, 1)
    | .dropHead => let (stack, cost) := push p tail; (stack, cost+1)
    | .keep => (p::q::tail, 1)

/-- Compute the chain and the number of visits. -/
noncomputable def build : List Point → List Point × ℕ
  | [] => ([], 0)
  | p::tail =>
    let (stack, cost) := build tail
    let (result, visits) := push p stack
    (result, cost+visits)

theorem push_visits (p : Point) (L : List Point) :
    (push p L).2 + (push p L).1.length ≤ L.length + 2 := by
  induction L with
  | nil => simp [push]
  | cons q tail ih =>
    cases h : action p q tail <;> simp [push, h] <;> omega

/-- At most two stack visits per input, amortized over the complete scan. -/
theorem visits_le (L : List Point) : (build L).2 + (build L).1.length ≤ 2 * L.length := by
  induction L with
  | nil => simp [build]
  | cons p tail ih =>
    have h := push_visits p (build tail).1
    simp only [build, List.length_cons]
    omega

private def region (L : List Point) := upperClosure (↑L.toFinset : Set Point)

private theorem region_mono {L K : List Point} (h : L ⊆ K) : region L ⊆ region K :=
  upperClosure_mono (by intro q hq; exact List.mem_toFinset.mpr (h (List.mem_toFinset.mp hq)))

private theorem mem_region {p : Point} {L : List Point} (hp : p ∈ L) : p ∈ region L :=
  subset_upperClosure _ (List.mem_toFinset.mpr hp)

private theorem region_cons_eq {p : Point} {L : List Point} (hp : p ∈ region L) :
    region (p::L) = region L := by
  refine (upperClosure_min ?_).antisymm (region_mono (List.subset_cons_self ..))
  intro q hq
  rcases List.mem_cons.mp (List.mem_toFinset.mp hq) with rfl | hm
  · exact hp
  · exact mem_region hm

private theorem region_cons_congr (p : Point) {L K : List Point} (he : region L = region K) :
    region (p::L) = region (p::K) := by
  suffices h : ∀ {A B : List Point}, region A = region B → region (p::A) ⊆ region (p::B) from
    (h he).antisymm (h he.symm)
  intro A B hAB
  apply upperClosure_min
  intro q hq
  rcases List.mem_cons.mp (List.mem_toFinset.mp hq) with rfl | hq
  · exact mem_region (List.mem_cons_self ..)
  · apply region_mono (List.subset_cons_self ..)
    rw [← hAB]
    exact mem_region hq

private theorem below_in_column {p q : Point} {L : List Point} (hq : q ∈ L)
    (hx : p.1 = q.1) (hy : p.2 ≤ q.2) : p ∈ region L :=
  ⟨q.2, hy, by rw [hx]; exact subset_convexHull ℝ _ (List.mem_toFinset.mpr hq)⟩

private theorem push_spec (p : Point) (L : List Point) (h : Cap L) (hx : ∀ q ∈ L, p.1 ≤ q.1) :
    Cap (push p L).1 ∧ region (push p L).1 = region (p::L) := by
  induction L with
  | nil =>
    exact ⟨cap_nil.prepend (by simp) (by simp), rfl⟩
  | cons q tail ih =>
    have hpq := hx q (.head _)
    have htail : ∀ r ∈ tail, p.1 < r.1 :=
      fun r hr => hpq.trans_lt ((List.pairwise_cons.mp h.sorted).1 r hr)
    have hrec := ih h.tail (fun r hr => (htail r hr).le)
    cases hd : action p q tail with
    | dropNew =>
      simp only [push,hd]
      refine ⟨h, (region_cons_eq ?_).symm⟩
      unfold action at hd
      split at hd
      next he =>
        split at hd
        next hy => exact below_in_column (.head _) he hy
        next => contradiction
      next =>
        cases tail with
        | nil => contradiction
        | cons r rest =>
          change (if strictTurn p q r then Action.keep else Action.dropHead) = .dropNew at hd
          split at hd <;> contradiction
    | dropHead =>
      simp only [push, hd]
      refine ⟨hrec.1, hrec.2.trans ?_⟩
      have hq : q ∈ region (p::tail) := by
        unfold action at hd
        split at hd
        next he =>
          split at hd
          next => contradiction
          next hpy => exact below_in_column (.head _) he.symm (le_of_not_ge hpy)
        next he =>
          have hpql := lt_of_le_of_ne hpq he
          cases tail with
          | nil => contradiction
          | cons r rest =>
            change (if strictTurn p q r then Action.keep else Action.dropHead) = .dropHead at hd
            split at hd
            next => contradiction
            next hn =>
              have hqr := (List.pairwise_cons.mp h.sorted).1 r (.head _)
              apply below_chord_mem (l := p) (r := r) (by simp) (by simp) (hpql.trans hqr)
                ⟨hpql.le, hqr.le⟩
              unfold strictTurn at hn
              unfold edgeHeight edgeSlope
              have hpr : 0 < r.1 - p.1 := sub_pos.mpr (hpql.trans hqr)
              field_simp [hpr]
              linarith
      have he : region (p::q::tail) = region (q::p::tail) := by
        simp [region, Finset.insert_comm]
      exact (region_cons_eq hq).symm.trans he.symm
    | keep =>
      simp only [push,hd, and_true]
      have hne : p.1 ≠ q.1 := by
        rintro he
        unfold action at hd
        simp only [he, ↓reduceIte] at hd
        split at hd <;> contradiction
      apply h.prepend
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact lt_of_le_of_ne hpq hne
        · exact htail _ hr
      · rintro q' r rest hin
        cases hin
        have hqr := (List.pairwise_cons.mp h.sorted).1 r (.head _)
        apply (strictTurn_iff (lt_of_le_of_ne hpq hne) hqr).mp
        unfold action at hd
        simp only [hne, ite_false] at hd
        split at hd
        next ht => exact ht
        next => contradiction

private theorem build_spec {L : List Point} (hx : L.Pairwise (fun p q => p.1 ≤ q.1)) :
    Cap (build L).1 ∧ region (build L).1 = region L := by
  induction L with
  | nil => exact ⟨cap_nil,rfl⟩
  | cons p tail ih =>
    obtain ⟨hc,he⟩ := ih hx.tail
    have hsub : (build tail).1 ⊆ tail := by
      intro q hq
      have hv : q ∈ upperVertices tail.toFinset := by
        change q ∈ (region tail).extremePoints ℝ
        rw [← he]
        change q ∈ upperVertices (build tail).1.toFinset
        rw [← hc.vertices]
        exact List.mem_toFinset.mpr hq
      exact List.mem_toFinset.mp (upperVertices_subset _ hv)
    obtain ⟨hc',he'⟩ := push_spec p _ hc (fun q hq => (List.pairwise_cons.mp hx).1 _ (hsub hq))
    exact ⟨hc', he'.trans (region_cons_congr p he)⟩

/-- The costed scan returns the exact ordered upper-chain identities on every
weakly x-sorted input, even with duplicates, vertical columns and collinear faces. -/
theorem build_correct {L : List Point} (hx : L.Pairwise (fun p q => p.1 ≤ q.1)) :
    (build L).1 = UpperChain L.toFinset := by
  obtain ⟨hc,he⟩ := build_spec hx
  have hmem (p : Point) : p ∈ (build L).1 ↔ p ∈ UpperChain L.toFinset := by
    rw [mem_upperChain]
    change _ ↔ p ∈ (region L).extremePoints ℝ
    rw [← he]
    change _ ↔ p ∈ upperVertices (build L).1.toFinset
    rw [← hc.vertices]
    exact List.mem_toFinset.symm
  have hnd {K : List Point} (hK : K.Pairwise (fun p q => p.1 < q.1)) : K.Nodup :=
    hK.imp (fun hxy heq => (heq ▸ hxy).false)
  have hperm := List.perm_ext_iff_of_nodup (hnd hc.sorted) (hnd (upperChain_increasing _)) |>.mpr hmem
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (h₁.asymm h₂).elim)
    hc.sorted (upperChain_increasing _)

end DCH.Scan
