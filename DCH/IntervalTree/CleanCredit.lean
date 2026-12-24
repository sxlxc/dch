module

public import DCH.IntervalTree.BucketErase
import Mathlib.Tactic

/-! Physical dirty tests and the cleanup potential. Each exceptional
handle removed from a saturated heap pays for two relocations. The
weighted sum telescopes across any list of tested addresses. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Parametric Cslib.Algorithms.Lean Registry Finset
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

def bad (U : Finset ℕ) (s : Registry.State) := ∑ u ∈ U, (extra s u).card

def rate (hp : VerticalHeap H D) (cap : ℕ) := (6*hp.factor+29)*logBudget cap+2*hp.factor+104

def bank (hp : VerticalHeap H D) (cap : ℕ) (U : Finset ℕ) (s : State H) :=
  credit hp U s+2*rate hp cap*bad U s.links

def repair (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (u : ℕ) : TimeM ℕ (State H) :=
  if s.links.dirty u then
    let z := clean hp point s u
    ⟨z.ret,z.time+3⟩
  else ⟨s,3⟩

theorem clean_population (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (vs : Valid hp point s) (u k : ℕ) :
    let t := (clean hp point s u).ret
    extra t.links k = (if k=u then ∅ else extra s.links k) ∧
      fixed s.links k ⊆ fixed t.links k := by
  let t := (clean hp point s u).ret
  have ⟨valid,home,actual,_⟩ := clean_ok hp point s vs u
  have old := populations vs.1 k
  have new := populations valid.1 k
  constructor
  · ext i; rw [new.2.2.1,home,actual]
    by_cases eq : k=u
    · subst k; by_cases hit : s.links.actual.owner i=some u <;> simp [hit]
    · by_cases hit : s.links.actual.owner i=some u <;> simp [eq,hit,old.2.2.1,Ne.symm eq]
  · intro i hi; obtain ⟨prev,c⟩ := (old.2.2.2.1 i).mp hi
    apply (new.2.2.2.1 i).mpr
    rw [home,actual,prev,c]; simp

theorem repair_ok (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) (vs : Valid hp point s) (u : ℕ) :
    let z := repair hp point s u
    Valid hp point z.ret ∧ z.ret.links.canonical=s.links.canonical ∧
      (∀ i, z.ret.links.actual.owner i = if s.links.dirty u ∧ s.links.actual.owner i=some u then s.links.canonical.owner i else s.links.actual.owner i) ∧
      (∀ k, k=u ∨ ¬s.links.dirty k → ¬z.ret.links.dirty k) ∧
      ∀ cap U, u ∈ U → (∀ i, s.links.actual.owner i=some u → ∀ k, s.links.canonical.owner i=some k → k ∈ U) →
        (∀ k ∈ U, (contents z.ret k).card+1≤cap) → z.time+bank hp cap U z.ret ≤ bank hp cap U s+rate hp cap+3 := by
  by_cases dirty : s.links.dirty u
  · have aligned : repair hp point s u=⟨(clean hp point s u).ret,(clean hp point s u).time+3⟩ := by simp [repair,dirty]
    rw [aligned]
    have ⟨valid,home,own,work⟩ := clean_ok hp point s vs u
    refine ⟨valid,home,fun i => by simpa [dirty] using own i,?_,?_⟩
    · intro k cond
      apply (dense_iff valid.1 k).mpr
      have pop := clean_population hp point s vs u k
      rw [pop.1]; by_cases eq : k=u
      · simp [eq]
      · simp only [eq,ite_false]; exact ((dense_iff vs.1 k).mp (cond.resolve_left eq)).trans (card_le_card pop.2)
    · intro cap U inside allowed limit
      have price := work U cap allowed limit
      let done := (clean hp point s u).ret
      let K := rate hp cap
      have eq : bad U done.links+(extra s.links u).card=bad U s.links := by
        have before := sum_erase_add (f := fun k => (extra s.links k).card) _ inside
        have after := sum_erase_add (f := fun k => (extra done.links k).card) _ inside
        have same : ∑ k ∈ U.erase u, (extra done.links k).card=∑ k ∈ U.erase u, (extra s.links k).card := by
          apply sum_congr rfl; intro k hk; rw [(clean_population hp point s vs u k).1,ite_eq_right (mem_erase.mp hk).1]
        rw [same,(clean_population hp point s vs u u).1] at after
        simp only [ite_true,card_empty,Nat.add_zero] at after
        unfold bad; omega
      have pop := populations vs.1 u
      have few : s.links.actual.count u ≤ 2*(extra s.links u).card := by
        unfold Registry.State.dirty at dirty; omega
      have scale := Nat.mul_le_mul_right K few
      have transfer := congrArg (2*K*·) eq
      change (clean hp point s u).time+credit hp U done ≤ credit hp U s+(s.links.actual.count u+1)*K at price
      change (clean hp point s u).time+3+(credit hp U done+2*K*bad U done.links) ≤ credit hp U s+2*K*bad U s.links+K+3
      nlinarith
  · have aligned : repair hp point s u=⟨s,3⟩ := by simp [repair,dirty]
    rw [aligned]
    exact ⟨vs,rfl,by simp [dirty],fun k cond => cond.elim (fun eq => eq ▸ dirty) id,fun cap U _ _ _ => by change 3+bank hp cap U s ≤ bank hp cap U s+rate hp cap+3; omega⟩

end DCH.IntervalTree.BucketMemory
