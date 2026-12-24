module

public import DCH.Unified.Merger.PhysMergerImpl.Detach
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


variable {a : ℕ → ℕ} {A D : SymSearchChain} {j : Links} {i n : ℕ}

private theorem detached_eq (layout : Layout a A j) (pair : Reciprocal A.length j) (hi : i < A.length)
    {x : ℕ} (hx : x < A.length) (d : Bool) :
    detached i j x d = if j x d = some i then none else j x d := by
  have eq : j i (!d) = some x ↔ j x d = some i :=
    ⟨fun e => by simpa using pair i hi (!d) x e, fun e => pair x hx d i e⟩
  have aux : disconnect i false j i true = j i true := by
    unfold disconnect
    cases e : j i false with
    | none => rfl
    | some t =>
      have ne : i ≠ t := by have := (layout.directed i hi false t e).2; simp at this; omega
      simp [setBypass,ne]
  unfold detached
  rw [disconnect,aux]
  cases d <;> cases hl : j i false <;> cases hr : j i true <;>
    simp [hl,hr,disconnect,setBypass] at eq ⊢ <;> grind

theorem detached_clear (layout : Layout a A j) (pair : Reciprocal A.length j) (hi : i < A.length) :
    Clear A (detached i j) i := by
  intro x hx _ d
  rw [detached_eq layout pair hi hx]
  split <;> simp_all

/-- After deletion all remaining arcs are reciprocal. This also covers
a packet of length zero and links spanning both sides of the edit. -/
theorem relink_reciprocal (layout : Layout a A j) (pair : Reciprocal A.length j)
    (hi : i < A.length) (len : D.length = A.length-1+n) :
    Reciprocal D.length (relink i n (detached i j)) := by
  intro x hx d y e
  unfold relink at e ⊢
  split at e
  · rename_i keep
    let t := (single i n).old x
    have src : t < A.length ∧ t ≠ i ∧ moved i n t = x := by
      change x < i ∨ i+n ≤ x at keep
      change (if x < i then x else x-n+1) < _ ∧
        (if x < i then x else x-n+1) ≠ i ∧ moved i n (if x < i then x else x-n+1) = x
      unfold moved
      split_ifs <;> omega
    obtain ⟨k,link,rfl⟩ := Option.map_eq_some_iff.mp e
    have ne : k ≠ i := fun h => detached_clear layout pair hi t src.1 src.2.1 d (link.trans (congrArg some h))
    rw [detached_eq layout pair hi src.1 d] at link
    split at link
    · contradiction
    have hk := (layout.directed t src.1 d k link).1
    have dst : (single i n).kept (moved i n k) ∧ (single i n).old (moved i n k) = k := by
      change (moved i n k < i ∨ i+n ≤ moved i n k) ∧
        (if moved i n k < i then moved i n k else moved i n k-n+1) = k
      unfold moved
      split_ifs <;> omega
    rw [ite_eq_left dst.1,dst.2,detached_eq layout pair hi hk,pair t src.1 d k link]
    simp [src.2.1,src.2.2]
  contradiction

end Link

end DCH.Unified.Merger.PhysMergerImpl
