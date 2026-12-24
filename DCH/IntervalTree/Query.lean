module

public import DCH.IntervalTree.Search
public import Cslib.Algorithms.Lean.TimeM
import Mathlib.Tactic

/-! Query algorithm using the actual answer lines of secondary structures.
Time is the sum of the nested query times plus key/candidate comparisons
and query dispatches. The tree maintenance and the secondary implementations
are separate parts of the bootstrap construction. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Cslib.Algorithms.Lean
open Parametric Envelope

/-- The right-end constraint contributed by a returned line. -/
def value (q : Point) : Option Point → WithTop ℝ
  | none => ⊤
  | some p => lineBound p q

def choose (q : Point) (a b : Option Point) : Option Point :=
  if value q a ≤ value q b then a else b

@[simp] theorem value_choose (q : Point) (a b : Option Point) :
    value q (choose q a b) = min (value q a) (value q b) := by
  unfold choose
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

/-- A finite bound comes with an attaining stored line of smaller slope. -/
def BoundAnswer (B : Finset Point) (q : Point) (candidate : Option Point) : Prop :=
  value q candidate = rightBound B q ∧ ∀ a, candidate = some a → a ∈ B ∧ a.1 < q.1

theorem boundAnswer_exists (B : Finset Point) (q : Point) : ∃ a, BoundAnswer B q a := by
  classical
  let small := B.filter (fun p => p.1 < q.1)
  by_cases hn : small.Nonempty
  · obtain ⟨p,hp,hm⟩ := small.exists_min_image (fun a => edgeSlope a q) hn
    obtain ⟨hb,hx⟩ := Finset.mem_filter.mp hp
    refine ⟨some p,⟨?_,fun _ h => Option.some.inj h ▸ ⟨hb,hx⟩⟩⟩
    have hl : value q (some p) = ↑(edgeSlope p q) := by simp [value,lineBound,hx]
    apply le_antisymm _ (Finset.inf_le hb)
    change value q (some p) ≤ rightBound B q
    rw [hl,le_rightBound]
    exact fun a ha h => (dual_le_left h _).mpr (hm a (Finset.mem_filter.mpr ⟨ha,h⟩))
  · refine ⟨none,⟨?_,by simp⟩⟩
    symm
    apply top_unique
    apply Finset.le_inf
    intro a ha
    have h : ¬ a.1 < q.1 := fun hx => hn ⟨a,Finset.mem_filter.mpr ⟨ha,hx⟩⟩
    simp [lineBound,h]

/-- The recursive interface of §3.7. A secondary returns a contact when
the query has a feasible time. On an infeasible query its candidate is
unconstrained, since the vertical verification rejects every finite time. -/
structure SecondaryQuery where
  query : Finset Point → Point → TimeM ℕ (Option Point)
  correct : ∀ B q, (activity B q).Nonempty → BoundAnswer B q (query B q).ret

namespace Index

/-- One query per bucket on the path, even when several key comparisons
are needed in the multiway node. Each result retains a handle to its line. -/
def contact (secondary : SecondaryQuery) (q : Point) (candidate : Option Point) :
    Index → TimeM ℕ (Option Point)
  | .stop => ⟨candidate,1⟩
  | .bucket B t => do
    let line ← secondary.query B q
    TimeM.tick 1
    t.contact secondary q (choose q candidate line)
  | .cut c l r => do
    TimeM.tick 1
    if value q candidate < ↑c then l.contact secondary q candidate
    else r.contact secondary q candidate

theorem contact_value {S D} (t : Index) (ord : t.Ordered S D)
    (sec : SecondaryQuery) (q : Point) (feasible : (activity S q).Nonempty) (candidate : Option Point) :
    value q (t.contact sec q candidate).ret = t.search q (value q candidate) := by
  induction t generalizing D candidate with
  | stop => rfl
  | bucket B t ih =>
    have hf := feasible.mono (activity_antitone ord.1 q)
    simp [contact,Index.search,ih ord.2,(sec.correct B q hf).1]
  | cut c l r il ir =>
    simp only [contact,Index.search,TimeM.ret_bind]
    split
    · apply il ord.2.1
    · apply ir ord.2.2

theorem contact_line {S D} (t : Index) (ord : t.Ordered S D) (sec : SecondaryQuery)
    (q : Point) (feasible : (activity S q).Nonempty) (candidate : Option Point)
    (start : ∀ p, candidate = some p → p ∈ S ∧ p.1 < q.1) :
    ∀ p, (t.contact sec q candidate).ret = some p → p ∈ S ∧ p.1 < q.1 := by
  induction t generalizing candidate D with
  | stop => exact start
  | bucket B t ih =>
    apply ih ord.2
    intro p hp
    unfold choose at hp
    split at hp
    · exact start p hp
    · have h := (sec.correct B q (feasible.mono (activity_antitone ord.1 q))).2 p hp
      exact ⟨ord.1 h.1,h.2⟩
  | cut c l r il ir =>
    simp only [contact,TimeM.ret_bind]
    split
    · exact il ord.2.1 candidate start
    · exact ir ord.2.2 candidate start

/-- Worst path cost, counting bucket queries and routing comparisons
separately. The multiway organization supplies different bounds on their counts. -/
def queryBudget (bucketCost : ℕ) : Index → ℕ
  | .stop => 1
  | .bucket _ t => bucketCost + 1 + t.queryBudget bucketCost
  | .cut _ l r => 1 + max (l.queryBudget bucketCost) (r.queryBudget bucketCost)

def Fits (B : Finset Point → Prop) : Index → Prop
  | .stop => True
  | .bucket s t => B s ∧ t.Fits B
  | .cut _ l r => l.Fits B ∧ r.Fits B

theorem contact_cost (t : Index) (sec : SecondaryQuery) (q : Point) (candidate : Option Point)
    (K : ℕ) (fits : t.Fits (fun B => (sec.query B q).time ≤ K)) :
    (t.contact sec q candidate).time ≤ t.queryBudget K := by
  induction t generalizing candidate with
  | stop => rfl
  | bucket B t ih =>
    have hc := fits.1
    have hi := ih (choose q candidate (sec.query B q).ret) fits.2
    simp only [contact,queryBudget,TimeM.time_bind,TimeM.time_tick]
    omega
  | cut c l r il ir =>
    simp only [contact,queryBudget,TimeM.time_bind,TimeM.time_tick]
    split
    · exact Nat.add_le_add_left ((il candidate fits.1).trans (le_max_left ..)) 1
    · exact Nat.add_le_add_left ((ir candidate fits.2).trans (le_max_right ..)) 1

end Index

/-- Exact returned handle and slope at a finite feasible right endpoint. -/
theorem contact_correct {S : Finset Point} {q : Point} {y : ℝ} (tree : Index)
    (sec : SecondaryQuery) (ord : tree.Ordered S Set.univ) (cov : tree.Covers S ∅ Set.univ)
    (hy : IsGreatest (activity S q) y) :
    ∃ p ∈ S, (tree.contact sec q none).ret = some p ∧ p.1 < q.1 ∧
      edgeSlope p q = y ∧ dual p y = dual q y := by
  have hx := (search_verify tree ord cov).mpr hy
  have feasible : (activity S q).Nonempty := ⟨y,hy.1⟩
  have h := (tree.contact_value ord sec q feasible none).trans hx.1
  cases hp : (tree.contact sec q none).ret with
  | none => simp [hp,value] at h
  | some p =>
    obtain ⟨hm,hlt⟩ := tree.contact_line ord sec q feasible none (by simp) p hp
    have he : edgeSlope p q = y := by simpa [hp,value,lineBound,hlt] using h
    exact ⟨p,hm,rfl,hlt,he,he ▸ dual_eq_slope hlt⟩

end DCH.IntervalTree
