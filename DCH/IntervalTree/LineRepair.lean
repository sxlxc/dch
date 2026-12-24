module

public import DCH.IntervalTree.LineWork
import Mathlib.Tactic

/-! After changing one line only its previous actual bucket can violate
density. Test that address directly, including when the new home is in
another branch. Every resettled addition to any other heap is settled. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BucketMemory
open Parametric BTree.Addressed Registry Finset Cslib.Algorithms.Lean Sentinels
open scoped Classical
variable {H : Type} {D : ℕ → ℕ}

theorem final_fresh (m : Extents) (a : Option ℕ) (d : Option Placement) (k : ℕ) (new : final m a d=some k)
    (away : a≠some k) : d.map Placement.node=some k := by
  cases d with
  | none => exact (away new).elim
  | some p =>
    cases a with
    | none => exact new
    | some n =>
      by_cases fit : fits (m n) p.lo p.hi
      · exact (away (by simpa [final,fit] using new)).elim
      · simpa [final,fit] using new

theorem revise_density (hp : VerticalHeap H D) (point : ℕ → Point) (m : Extents) (s : State H) (vs : Valid hp point s)
    (disj : Distinct point s) (i : ℕ) (unique : ∀ j, s.links.actual.owner j≠none → point j=point i → j=i)
    (dest : Option Placement) (k : ℕ) (away : s.links.actual.owner i≠some k) (dense : ¬s.links.dirty k) :
    ¬(revise hp point m s i dest).ret.links.dirty k := by
  have ⟨valid,_,homes,actual⟩ := revise_ok hp point m s vs disj i unique dest
  let t := (revise hp point m s i dest).ret
  have before := populations vs.1 k; have after_ := populations valid.1 k
  have exception : extra t.links k ⊆ extra s.links k := by
    intro j hj; have ⟨resident,diff⟩ := (after_.2.2.1 j).mp hj
    rw [actual] at resident; rw [homes] at diff
    by_cases changed : j=i
    · subst j; rw [Function.update_self] at resident diff
      exact (diff (final_fresh m _ dest k resident away)).elim
    · rw [Function.update_of_ne changed] at resident diff
      exact (before.2.2.1 j).mpr ⟨resident,diff⟩
  have fixedGrowth : fixed s.links k ⊆ fixed t.links k := by
    intro j hj; obtain ⟨was,assigned⟩ := (before.2.2.2.1 j).mp hj
    have diff : j≠i := fun e => away (e ▸ was)
    apply (after_.2.2.2.1 j).mpr; rw [homes,actual,Function.update_of_ne diff,Function.update_of_ne diff]; exact ⟨was,assigned⟩
  exact (dense_iff valid.1 k).mpr ((card_le_card exception).trans (((dense_iff vs.1 k).mp dense).trans (card_le_card fixedGrowth)))

def tidy (hp : VerticalHeap H D) (point : ℕ → Point) (s : State H) : Option ℕ → TimeM ℕ (State H)
  | none => ⟨s,1⟩
  | some k => repair hp point s k

def changeLine (hp : VerticalHeap H D) (point : ℕ → Point) (m : Extents) (s : State H) (i : ℕ) (dest : Option Placement) : TimeM ℕ (State H) :=
  let a := revise hp point m s i dest
  let b := tidy hp point a.ret (s.links.actual.owner i)
  ⟨b.ret,a.time+b.time+2⟩

theorem changeLine_ok (hp : VerticalHeap H D) (point : ℕ → Point) (m : Extents) (s : State H) (vs : Valid hp point s)
    (disj : Distinct point s) (i : ℕ) (unique : ∀ j, s.links.actual.owner j≠none → point j=point i → j=i)
    (dest : Option Placement) (dense : ∀ k, ¬s.links.dirty k) :
    let mid := (revise hp point m s i dest).ret
    let out := (changeLine hp point m s i dest).ret
    Valid hp point out ∧ Distinct point out ∧ out.links.canonical.owner=Function.update s.links.canonical.owner i (dest.map Placement.node) ∧
      (∀ k, ¬out.links.dirty k) ∧ ∀ j, out.links.actual.owner j =
      if ∃ k, s.links.actual.owner i=some k ∧ mid.links.dirty k ∧ mid.links.actual.owner j=some k
      then mid.links.canonical.owner j else mid.links.actual.owner j := by
  let t := (revise hp point m s i dest).ret
  have ⟨v,distinct,canon,actual⟩ := revise_ok hp point m s vs disj i unique dest
  cases u : s.links.actual.owner i with
  | none =>
    simp only [changeLine,u,tidy]
    exact ⟨v,distinct,canon,fun k => revise_density hp point m s vs disj i unique dest k (by simp [u]) (dense k),by simp⟩
  | some k =>
    have ⟨valid,homes,rule,restore,_⟩ := repair_ok hp point t v k
    have oldSet (j) : (repair hp point t k).ret.links.actual.owner j≠none → t.links.actual.owner j≠none := by
      intro live no; rw [rule,no] at live; simp at live
    simp only [changeLine,u,tidy]
    refine ⟨valid,fun a b ra rb eq => distinct _ _ (oldSet a ra) (oldSet b rb) eq,(congrArg Incidence.Fields.owner homes).trans canon,?_,?_⟩
    · intro a; by_cases eq : a=k
      · exact restore a (.inl eq)
      · exact restore a (.inr (revise_density hp point m s vs disj i unique dest a (by simp [u,Ne.symm eq]) (dense a)))
    · intro j; simpa [t] using rule j

end DCH.IntervalTree.BucketMemory
