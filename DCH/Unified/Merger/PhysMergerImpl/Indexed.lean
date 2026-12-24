module

public import DCH.Unified.Merger.PhysMergerImpl.Splice
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerImpl
open PointerMachine HeapFrame DCH.Merger DCH.Merger.Physical DCH.Unified.JoinDelete
open DCH.JoinDelete.Physical (Directory)
open MergerReplace CertRefine PerturbCmp Filter
open FingerTree24Mut (Step)
open scoped Classical

namespace Link
open PointerBridgeSearch
open SymbolicBridgeSearch (SymSearchChain)

variable {g : Rows 10} {b : ℕ → ℕ} {D : SymSearchChain} {k : Links}
    {i : ℕ} {tag : Tag} {xs : List Point} {bs : List ℕ}

/-- Index correspondence only for the fresh interval. All positions here
are logical indices. New rows initially carry two empty bypass slots. -/
def Matches (b : ℕ → ℕ) (D : SymSearchChain) (k : Links) (i : ℕ)
    (tag : Tag) (xs : List Point) (bs : List ℕ) :=
  ∀ n, ∀ hn : n < xs.length, bs[n]? = some (b (i+n)) ∧
    (D.node (i+n)).point = ⟨xs[n],tag⟩ ∧ k (i+n) false = none ∧ k (i+n) true = none

theorem cells_index (pos : 0 < i) (inside : i + xs.length < D.length)
    (align : Matches b D k i tag xs bs)
    (body : Cells tag g (b (i+xs.length)) (b (i-1)) xs bs) :
    start (b (i+xs.length)) bs = .ptr (b i) ∧
    finish (b (i-1)) bs = .ptr (b (i+xs.length-1)) ∧
    ∀ j, i ≤ j → j < i+xs.length → g.lookup (b j) = some (ptrRow b D k j) := by
  induction xs generalizing i bs with
  | nil =>
    cases bs with
    | nil => exact ⟨rfl,rfl,fun _ _ h => by simp at h; omega⟩
    | cons => contradiction
  | cons x xs ih =>
    cases bs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨head,pt,left,right⟩ := align 0 (by simp)
      change some c = some (b i) at head
      obtain rfl := Option.some.inj head
      change (D.node i).point = ⟨x,tag⟩ at pt
      change k i false = none at left
      change k i true = none at right
      have len : i + (x::xs).length = i+1+xs.length := by simp;omega
      have tail : Matches b D k (i+1) tag xs cs := by
        intro j hj
        have e := align (j+1) (by simp [hj])
        rw [show i+(j+1) = i+1+j by omega] at e
        exact e
      rw [len] at inside body ⊢
      obtain ⟨rd,rest⟩ := body
      obtain ⟨first,last,reads⟩ := ih (i:=i+1) (by omega) inside tail rest
      refine ⟨rfl,last,?_⟩
      intro j lo hi
      by_cases eq : j = i
      · subst j
        rw [rd,first]
        congr 1
        funext f
        have ne : i+1 ≠ D.length := by omega
        fin_cases f <;> simp +decide [ptrRow,pt,left,right,linkWord,forward,blank,
          pointRow,pos.ne',ne]
      exact reads j (by omega) hi

end Link

end DCH.Unified.Merger.PhysMergerImpl
