module

public import DCH.IntervalTree.Query
import Mathlib.Tactic

/-! Vertical minima on the interval-tree path, including empty secondary
structures. The same operation verifies a proposed slope for a tangent. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Envelope Cslib.Algorithms.Lean

def VerticalAnswer (S : Finset Point) (x : ℝ) : Option Point → Prop
  | none => S = ∅
  | some p => p ∈ S ∧ x ∈ activity S p

structure SecondaryVertical where
  query : Finset Point → ℝ → TimeM ℕ (Option Point)
  correct : ∀ B x, VerticalAnswer B x (query B x).ret

def lower (x : ℝ) : Option Point → Option Point → Option Point
  | none, b => b
  | a, none => a
  | some a,some b => if dual a x ≤ dual b x then some a else some b

theorem lower_valid {A B : Finset Point} {x : ℝ} {a b : Option Point}
    (ha : VerticalAnswer A x a) (hb : VerticalAnswer B x b) :
    VerticalAnswer (A ∪ B) x (lower x a b) := by
  cases a with
  | none => simpa [show A = ∅ from ha,lower] using hb
  | some p =>
    cases b with
    | none => simpa [show B = ∅ from hb,lower] using ha
    | some q =>
      obtain ⟨hp,ap⟩ := ha
      obtain ⟨hq,aq⟩ := hb
      change VerticalAnswer (A ∪ B) x (if dual p x ≤ dual q x then some p else some q)
      split
      next le =>
        exact ⟨Finset.mem_union_left _ hp,fun r h => (Finset.mem_union.mp h).elim (ap r)
          (fun hr => le.trans (aq r hr))⟩
      next gt =>
        exact ⟨Finset.mem_union_right _ hq,fun r h => (Finset.mem_union.mp h).elim
          (fun hr => (le_of_not_ge gt).trans (ap r hr)) (aq r)⟩

def Index.vertical (sec : SecondaryVertical) (x : ℝ) : Index → TimeM ℕ (Option Point)
  | .stop => ⟨none,1⟩
  | .bucket B t => do
    let a ← sec.query B x
    let b ← t.vertical sec x
    TimeM.tick 1
    return lower x a b
  | .cut c l r => do
    TimeM.tick 1
    if x < c then l.vertical sec x else r.vertical sec x

theorem Index.vertical_path (t : Index) (sec : SecondaryVertical) (x : ℝ) :
    VerticalAnswer (t.path x) x (t.vertical sec x).ret := by
  induction t with
  | stop => rfl
  | bucket B t ih => exact lower_valid (sec.correct B x) ih
  | cut c l r il ir =>
    by_cases h : x < c
    · simpa [vertical,path,h] using il
    · simpa [vertical,path,h] using ir

theorem vertical_min {S D} (t : Index) (sec : SecondaryVertical) (x : ℝ)
    (ord : t.Ordered S D) (cov : t.Covers S ∅ D) (hx : x ∈ D) :
    VerticalAnswer S x (t.vertical sec x).ret := by
  have h := t.vertical_path sec x
  obtain ⟨hn,hs,he⟩ := path_min t ord cov hx
  cases eq : (t.vertical sec x).ret with
  | none =>
    rw [eq] at h
    exact False.elim (hn.ne_empty h)
  | some p =>
    rw [eq] at h
    refine ⟨t.path_subset ord x h.1,?_⟩
    rw [mem_activity hs,← he,← mem_activity hn]
    exact h.2

theorem Index.vertical_cost (t : Index) (sec : SecondaryVertical) (x : ℝ) (K : ℕ)
    (fits : t.Fits (fun B => (sec.query B x).time ≤ K)) :
    (t.vertical sec x).time ≤ t.queryBudget K := by
  induction t with
  | stop => rfl
  | bucket B t ih =>
    have h := ih fits.2
    have hb := fits.1
    simp [vertical,queryBudget]; omega
  | cut c l r il ir =>
    simp only [vertical,queryBudget,TimeM.time_bind,TimeM.time_tick]
    split
    · exact Nat.add_le_add_left ((il fits.1).trans (le_max_left ..)) 1
    · exact Nat.add_le_add_left ((ir fits.2).trans (le_max_right ..)) 1

/-- One vertical query answers feasibility at the supplied test coordinate. -/
def Index.verify (t : Index) (sec : SecondaryVertical) (q : Point) (x : ℝ) : TimeM ℕ Bool := do
  let a ← t.vertical sec x
  TimeM.tick 1
  return match a with
    | none => true
    | some p => decide (dual q x ≤ dual p x)

theorem verify_iff {S D} (t : Index) (sec : SecondaryVertical) (q : Point) (x : ℝ)
    (ord : t.Ordered S D) (cov : t.Covers S ∅ D) (hx : x ∈ D) :
    (t.verify sec q x).ret = true ↔ x ∈ activity S q := by
  have h := vertical_min t sec x ord cov hx
  cases eq : (t.vertical sec x).ret with
  | none =>
    rw [eq] at h
    have hS : S = ∅ := h
    simp [Index.verify,eq,hS,activity]
  | some p =>
    rw [eq] at h
    simp only [Index.verify,TimeM.ret_bind,TimeM.ret_pure,eq,decide_eq_true_eq]
    exact ⟨fun hl b hb => hl.trans (h.2 b hb),fun hf => hf p h.1⟩

end DCH.IntervalTree
