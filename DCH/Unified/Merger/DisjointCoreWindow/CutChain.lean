module
public import DCH.Unified.Merger.DisjointCoreWindow.CutRetirement
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

namespace CutList

def Chain (h : Heap) : ℕ → Fin 10 → List ℕ → Prop
  | root,j,[] => ∃ row, h.lookup root = some row ∧ row j = .nil
  | root,j,i::xs => (∃ row, h.lookup root = some row ∧ row j = .ptr i) ∧ Chain h i 2 xs

def prior (root : ℕ) (j : Fin 10) : List ℕ → ℕ × Fin 10
  | [] => (root,j)
  | i::xs => prior i 2 xs

variable {h g f : Heap} {i root : ℕ} {j : Fin 10} {pre post xs : List ℕ} {s : Store R_win 10}

theorem Chain.read (c : Chain h root j xs) :
    ∃ row, h.lookup root = some row ∧ row j = front xs := by
  cases xs with
  | nil => exact c
  | cons => exact c.1

theorem Chain.move (c : Chain h root j xs)
    (same : ∀ k ∈ root :: xs, g.lookup k = h.lookup k) : Chain g root j xs := by
  induction xs generalizing root j with
  | nil =>
    obtain ⟨_,lk,eq⟩ := c
    exact ⟨_,(same _ List.mem_cons_self).trans lk,eq⟩
  | cons a xs ih =>
    obtain ⟨⟨_,lk,eq⟩,rest⟩ := c
    exact ⟨⟨_,(same _ List.mem_cons_self).trans lk,eq⟩,ih rest (fun _ m => same _ (.tail _ m))⟩

theorem prior_mem (root : ℕ) (j : Fin 10) (pre : List ℕ) :
    (prior root j pre).1 ∈ root::pre := by
  induction pre generalizing root j with
  | nil => exact List.mem_cons_self
  | cons a pre ih => exact .tail _ (ih a 2)

theorem Chain.remove (c : Chain h root j (pre ++ i::post)) (nd : (root :: (pre ++ i::post)).Nodup) :
    let p := prior root j pre
    p.1 ≠ i ∧ (∃ row, h.lookup p.1 = some row ∧ row p.2 = .ptr i) ∧
    (∃ row, h.lookup i = some row ∧ row 2 = front post) ∧
    Chain (bypass h p.1 p.2 i (front post)) root j (pre ++ post) := by
  induction pre generalizing root j with
  | nil =>
    obtain ⟨⟨row,rd,link⟩,tail⟩ := c
    obtain ⟨off,rest⟩ := List.nodup_cons.mp nd
    have ne : root ≠ i := fun e => off (by simp [e])
    refine ⟨ne,⟨_,rd,link⟩,tail.read,?_⟩
    have head : (bypass h root j i (front post)).lookup root =
        some (Function.update row j (front post)) :=
      (Finmap.lookup_erase_ne ne).trans (updField_lookup_self _ _ rd)
    cases post with
    | nil => exact ⟨_,head,Function.update_self ..⟩
    | cons z zs =>
      refine ⟨⟨_,head,Function.update_self ..⟩,tail.2.move ?_⟩
      intro k m
      have a : k ≠ i := fun e => (List.nodup_cons.mp rest).1 (e ▸ m)
      have b : root ≠ k := fun e => off (.tail _ (e.symm ▸ m))
      exact (Finmap.lookup_erase_ne a).trans (updField_lookup_ne _ _ (mt Option.some.inj b))
  | cons z pre ih =>
    obtain ⟨⟨row,rd,link⟩,tail⟩ := c
    obtain ⟨off,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨ne,ptr,cur,done⟩ := ih tail rest
    have diff : root ≠ i := fun e => off (by simp [e])
    have prev : (prior z 2 pre).1 ≠ root := by
      intro e
      have m := prior_mem z 2 pre
      rw [e] at m
      apply off
      exact List.mem_cons.mp m |>.elim (fun e => List.mem_cons.mpr (.inl e))
        (fun n => .tail _ (List.mem_append_left _ n))
    exact ⟨ne,ptr,cur,⟨_,(Finmap.lookup_erase_ne diff).trans
      ((updField_lookup_ne _ _ (mt Option.some.inj prev)).trans rd),link⟩,done⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
