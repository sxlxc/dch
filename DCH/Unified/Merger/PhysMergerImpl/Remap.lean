module

public import DCH.Unified.Merger.PhysMergerImpl.Realize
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

/-- Logical index of a surviving target. The address itself does not
change. This function is never evaluated by the pointer machine. -/
def moved (i n t : ℕ) := if t < i then t else t - 1 + n

def relink (i n : ℕ) (j : Links) : Links :=
  fun t d => if (single i n).kept t then
    (j ((single i n).old t) d).map (moved i n) else none

def Clear (A : SymSearchChain) (j : Links) (i : ℕ) :=
  ∀ x < A.length, x ≠ i → ∀ d, j x d ≠ some i

variable {a b : ℕ → ℕ} {A D : SymSearchChain} {j : Links} {i n : ℕ}

theorem transport (hc : Layout a A j) (clear : Clear A j i)
    (fits : i+1 ≤ A.length) (len : D.length = A.length - 1 + n)
    (same : ∀ t < D.length, (single i n).kept t →
      b t = a ((single i n).old t) ∧ (D.node t).point = (A.node ((single i n).old t)).point) :
    (single i n).Splices a A j b D (relink i n j) ∧
    ∀ t < D.length, ∀ d y, relink i n j t d = some y →
      y < D.length ∧ (if d then t < y else y < t) := by
  have src (t) (ht : t < D.length) (keep : (single i n).kept t) :
      (single i n).old t < A.length ∧ (single i n).old t ≠ i ∧
      moved i n ((single i n).old t) = t := by
    change t < i ∨ i + n ≤ t at keep
    change (if t < i then t else t-n+1) < _ ∧ (if t < i then t else t-n+1) ≠ i ∧
      moved i n (if t < i then t else t-n+1) = t
    unfold moved
    split_ifs <;> omega
  have dst (t d y) (ht : t < D.length) (keep : (single i n).kept t)
      (e : j ((single i n).old t) d = some y) :
      moved i n y < D.length ∧ (single i n).kept (moved i n y) ∧
      (single i n).old (moved i n y) = y ∧
      (if d then t < moved i n y else moved i n y < t) := by
    obtain ⟨bound,ne,eq⟩ := src t ht keep
    obtain ⟨hy,order⟩ := hc.directed _ bound d y e
    have ny : y ≠ i := fun z => clear _ bound ne d (z ▸ e)
    change moved i n y < D.length ∧ (moved i n y < i ∨ i+n ≤ moved i n y) ∧
      (if moved i n y < i then moved i n y else moved i n y-n+1) = y ∧ _
    unfold moved at eq ⊢
    cases d <;> simp only [Bool.false_eq_true,↓reduceIte] at order ⊢ <;>
      split_ifs at eq ⊢ <;> omega
  refine ⟨⟨fits,len,same,?_⟩,?_⟩
  · intro t ht keep _ d
    rw [relink,ite_eq_left keep]
    cases e : j ((single i n).old t) d with
    | none => rfl
    | some y =>
      obtain ⟨hy,kept,eq,_⟩ := dst _ _ _ ht keep e
      change Word.ptr (b (moved i n y)) = .ptr (a y)
      rw [(same _ hy kept).1,eq]
  intro t ht d y e
  unfold relink at e
  split at e
  · rename_i keep
    obtain ⟨z,eq,rfl⟩ := Option.map_eq_some_iff.mp e
    obtain ⟨hy,_,_,order⟩ := dst _ _ _ ht keep eq
    exact ⟨hy,order⟩
  contradiction

end Link

end DCH.Unified.Merger.PhysMergerImpl
