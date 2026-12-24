module

public import DCH.Merger.BypassWalk
import Mathlib.Tactic

/-! # Directed bridge jumps obtained from old bridge spans

On a given input side, distinct old bridge edges enclose disjoint open
horizontal intervals. Their directed jumps therefore satisfy the
approach and return conditions of the protected-window proof.
-/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set
open scoped Classical

namespace BypassTable

abbrev Key := ℕ × ℕ

def lookup (P : Finset Key) (i : ℕ) (dir : Bool) : Option ℕ :=
  if h : ∃ j, (i,j) ∈ P ∧ (if dir then i < j else j < i) then some h.choose else none

theorem lookup_mem {P : Finset Key} {i j : ℕ} {d : Bool} (h : lookup P i d = some j) :
    (i,j) ∈ P ∧ (if d then i < j else j < i) := by
  by_cases ok : ∃ k, (i,k) ∈ P ∧ (if d then i < k else k < i)
  · simp only [lookup,ok,↓reduceDIte,Option.some.injEq] at h
    exact h ▸ ok.choose_spec
  · simp [lookup,ok] at h

def Separated (P : Finset Key) : Prop :=
  ∀ a ∈ P, ∀ b ∈ P, a ≠ b →
    max a.1 a.2 ≤ min b.1 b.2 ∨ max b.1 b.2 ≤ min a.1 a.2

/-- An old bridge contributes at most one bypass on this chain. The
index order is inherited directly from the old union's ordered edges. -/
theorem separated_of_edges {S : Finset Point} (A : SearchChain S) (P : Finset Key)
    {C : Set Point} (mono : InjOn Prod.fst C) (owner : Key → Point × Point)
    (edge : ∀ p ∈ P, Adjacent C (owner p).1 (owner p).2)
    (uniq : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → owner p ≠ owner q)
    (bounds : ∀ p ∈ P, ∀ i ∈ ({p.1,p.2} : Finset ℕ), i < A.length ∧
      (A.node i).point.1 ∈ Icc (owner p).1.1 (owner p).2.1) : Separated P := by
  have ordered {p q : Key} (hp : p ∈ P) (hq : q ∈ P) (le : (owner p).2.1 ≤ (owner q).1.1) :
      max p.1 p.2 ≤ min q.1 q.2 := by
    have indices (i : ℕ) (hi : i ∈ ({p.1,p.2} : Finset ℕ))
        (j : ℕ) (hj : j ∈ ({q.1,q.2} : Finset ℕ)) : i ≤ j := by
      obtain ⟨iv,_,ir⟩ := bounds p hp i hi
      obtain ⟨jv,jl,_⟩ := bounds q hq j hj
      exact le_of_not_gt (fun lt => ((A.ordered j jv i iv).mp lt).not_ge ((ir.trans le).trans jl))
    exact max_le (le_min (indices _ (by simp) _ (by simp)) (indices _ (by simp) _ (by simp)))
      (le_min (indices _ (by simp) _ (by simp)) (indices _ (by simp) _ (by simp)))
  intro p hp q hq ne
  exact (edges_ordered mono (edge _ hp) (edge _ hq) (uniq _ hp _ hq ne)).imp (ordered hp hq) (ordered hq hp)

def makeBypass {P : Finset Key} (sep : Separated P) {s t : ℕ} (member : (s,t) ∈ P) (d : Bool)
    (lt : if d then s < t else t < s) : DirectedBypass (lookup P) := by
  refine ⟨s,t,d,lt,?_,?_,?_⟩
  · have ex : ∃ j, (s,j) ∈ P ∧ (if d then s < j else j < s) := ⟨t,member,lt⟩
    simp only [lookup,ex,↓reduceDIte]
    apply congrArg some
    obtain ⟨hm,hd⟩ := ex.choose_spec
    by_contra diff
    have cmp := sep _ hm _ member (fun eq => diff (congrArg Prod.snd eq))
    dsimp only at cmp
    cases d <;> simp_all <;> omega
  · intro i j dir entry
    obtain ⟨hm,hj⟩ := lookup_mem entry
    have un : (i,j) ≠ (s,t) := by cases d <;> simp_all <;> grind
    have cmp := sep _ hm _ member un
    dsimp only at cmp
    cases d <;> simp_all <;> omega
  · intro i j entry
    obtain ⟨hm,hj⟩ := lookup_mem entry
    have un : (i,j) ≠ (s,t) := by cases d <;> simp_all <;> grind
    have cmp := sep _ hm _ member un
    dsimp only at cmp
    cases d <;> simp_all <;> omega

/-- The implementation probes a bounded list of locally stored jumps.
Each inspected entry compares its source and its orientation. -/
def findJump (i : ℕ) (dir : Bool) : List Key → Option ℕ × ℕ
  | [] => (none,0)
  | (a,b)::rest =>
    if a = i ∧ (if dir then a < b else b < a) then (some b,1)
    else
      let (result,visits) := findJump i dir rest
      (result,visits+1)

theorem findJump_correct (P : List Key) (i : ℕ) (dir : Bool) (sep : Separated P.toFinset) :
    (findJump i dir P).1 = lookup P.toFinset i dir ∧ (findJump i dir P).2 ≤ P.length := by
  have spec (L : List Key) :
      (match (findJump i dir L).1 with
       | some j => (i,j) ∈ L ∧ (if dir then i < j else j < i)
       | none => ∀ j, (i,j) ∈ L → ¬ (if dir then i < j else j < i)) ∧
      (findJump i dir L).2 ≤ L.length := by
    induction L with
    | nil => simp [findJump]
    | cons p L ih =>
      obtain ⟨a,b⟩ := p
      by_cases hit : a = i ∧ (if dir then a < b else b < a)
      · obtain ⟨rfl,ord⟩ := hit
        simp [findJump,ord]
      · simp only [findJump,hit,↓reduceIte,List.length_cons]
        obtain ⟨valid,cost⟩ := ih
        constructor
        · cases h : (findJump i dir L).1 with
          | none =>
            rw [h] at valid
            intro j hj yes
            rcases List.mem_cons.mp hj with eq | tail
            · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
              exact hit ⟨rfl,yes⟩
            · exact valid j tail yes
          | some j =>
            rw [h] at valid
            exact ⟨List.mem_cons_of_mem _ valid.1,valid.2⟩
        · omega
  obtain ⟨result,cost⟩ := spec P
  refine ⟨?_,cost⟩
  cases h : (findJump i dir P).1 with
  | none =>
    rw [h] at result
    by_cases ok : ∃ j, (i,j) ∈ P.toFinset ∧ (if dir then i < j else j < i)
    · obtain ⟨j,jm,ord⟩ := ok
      exact (result j (List.mem_toFinset.mp jm) ord).elim
    · simp only [lookup,ok,↓reduceDIte]
  | some j =>
    rw [h] at result
    exact (makeBypass sep (List.mem_toFinset.mpr result.1) dir result.2).source.symm

end BypassTable
end DCH.Merger
