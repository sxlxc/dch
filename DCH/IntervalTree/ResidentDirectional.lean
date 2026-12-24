module

public import DCH.IntervalTree.Resident
public import DCH.IntervalTree.Directional
import Mathlib.Tactic

/-! Right-active vertical queries on stored secondary states, with the
directional tie rule at every combination along the search path. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Resident
open Cslib.Algorithms.Lean Envelope Parametric Set
variable {H : Type} {D : ℕ → ℕ}

def directional (f : H → ℝ → TimeM ℕ (Option Point)) (x : ℝ) : Resident H → TimeM ℕ (Option Point)
  | .stop => ⟨none,1⟩
  | .slot h s =>
    let a := f h x
    let b := directional f x s
    ⟨directedLower x a.ret b.ret,a.time+b.time+1⟩
  | .cut k l r =>
    let a := if x < k then directional f x l else directional f x r
    ⟨a.ret,1+a.time⟩

theorem directional_path {hp : VerticalHeap H D} {cap s t} (rep : Rep hp cap s t)
    (f : H → ℝ → TimeM ℕ (Option Point)) (x : ℝ) (K : ℕ)
    (local_ok : ∀ {h B n}, hp.rep h B n → n ≤ cap →
      DirectionalAnswer B x (f h x).ret ∧ (f h x).time ≤ K) :
    DirectionalAnswer (t.path x) x (s.directional f x).ret ∧
      (s.directional f x).time ≤ t.queryBudget K := by
  induction rep with
  | stop => exact ⟨rfl,le_rfl⟩
  | slot hr cap _ ih =>
    have loc := local_ok hr cap
    refine ⟨directedLower_valid loc.1 ih.1,?_⟩
    simp only [directional,Index.queryBudget]; omega
  | cut k _ _ il ir =>
    by_cases cmp : x < k <;> simp only [directional,Index.path,Index.queryBudget,cmp,ite_true,ite_false]
    · exact ⟨il.1,Nat.add_le_add_left (il.2.trans (le_max_left ..)) 1⟩
    · exact ⟨ir.1,Nat.add_le_add_left (ir.2.trans (le_max_right ..)) 1⟩

theorem directional_ok {hp : VerticalHeap H D} {cap s t S} (rep : Rep hp cap s t)
    (f : H → ℝ → TimeM ℕ (Option Point)) (x : ℝ) (K : ℕ)
    (local_ok : ∀ {h B n}, hp.rep h B n → n ≤ cap →
      DirectionalAnswer B x (f h x).ret ∧ (f h x).time ≤ K)
    (order : t.Ordered S univ) (covers : S.Nonempty → t.Covers S ∅ univ) :
    DirectionalAnswer S x (s.directional f x).ret ∧ (s.directional f x).time ≤ t.queryBudget K := by
  obtain ⟨ans,time⟩ := directional_path rep f x K local_ok
  refine ⟨?_,time⟩
  cases eq : (s.directional f x).ret with
  | none =>
    rw [eq] at ans
    by_contra ne
    exact (path_min t order (covers (Finset.nonempty_iff_ne_empty.mpr ne)) (mem_univ x)).choose.ne_empty ans
  | some p =>
    rw [eq] at ans
    have member := t.path_subset order x ans.1
    exact ⟨member,t.rightActive_global order (covers ⟨_,member⟩) ans.2⟩

end DCH.IntervalTree.Resident
