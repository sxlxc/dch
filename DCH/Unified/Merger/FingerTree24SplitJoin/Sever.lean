module

public import DCH.Unified.Merger.FingerTree24SplitJoin.Links
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


/-- Split a linked level into its two consecutive nonempty parts. Both endpoints
keep their structural fields, including the parent links for a subsequent ascent. -/
theorem sever_exec {a f : Rows} {x y : ℕ} {l r : Fin R} {g : Reg} {xs ys : List ℕ}
    (hd : a.Disjoint f) (hl : g l = .ptr x) (hr : g r = .ptr y) (gn : g rNull = .nil)
    (el : xs.getLast? = some x) (er : ys.head? = some y)
    (nd : (xs ++ ys).Nodup) (dl : DLLAt a (xs ++ ys)) :
    ∃ b : Rows, (sever l r).exec ⟨g, a ∪ f⟩ = some ⟨g, b ∪ f⟩ ∧
      b.Disjoint f ∧ LinkChange a b x y ∧ DLLAt b xs ∧ DLLAt b ys := by
  have mx := List.mem_of_getLast? el
  have my := List.mem_of_head? er
  have sep {u v : ℕ} (hu : u ∈ xs) (hv : v ∈ ys) := nodup_ne_of_mem_lr nd hu hv
  obtain ⟨rx, hx⟩ := dll_mem dl (List.mem_append_left _ mx)
  obtain ⟨ry, hy⟩ := dll_mem dl (List.mem_append_right _ my)
  obtain ⟨b, he, db, ch, bx, by'⟩ := links_exec (v := rNull) (w := r) hd hl hr (sep mx my) hx hy
  rw [gn] at bx
  rw [hr] at by'
  refine ⟨b, he, db, ch, ?_, ?_⟩
  · intro i hi
    obtain ⟨u, hu, hp, hn⟩ := dl i (by simp; omega)
    rw [List.getElem_append_left hi] at hu
    rw [List.getElem?_append_left (by omega : i-1 < xs.length)] at hp
    by_cases last : i+1 = xs.length
    · have eq : xs[i] = x := by
        rw [List.getLast?_eq_getElem?, ← last, Nat.add_sub_cancel, List.getElem?_eq_getElem hi] at el
        exact Option.some.inj el
      rw [eq] at hu ⊢
      obtain rfl := Option.some.inj (hu.symm.trans hx)
      refine ⟨_, bx, (Function.update_of_ne (by decide : prevField ≠ nextField) _ _).trans hp, ?_⟩
      rw [Function.update_self, last,List.getElem?_eq_none le_rfl]; rfl
    · have j : xs.length-1 < xs.length := by omega
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem j] at el
      have neq : xs[i] ≠ x := by
        rw [← Option.some.inj el]
        intro e
        have := (List.nodup_append.mp nd).1.getElem_inj_iff.mp e
        omega
      rw [List.getElem?_append_left (by omega : i+1 < xs.length)] at hn
      exact ⟨_,(ch.other _ neq (sep (List.getElem_mem hi) my)).trans hu,hp,hn⟩
  · intro i hi
    obtain ⟨u, hu, hp, hn⟩ := dl (xs.length+i) (by simp [hi])
    have get : (xs ++ ys)[xs.length+i]'(by simp [hi]) = ys[i] := by
      rw [List.getElem_append_right (by omega : xs.length ≤ xs.length+i)]
      simp
    rw [get] at hu
    rw [Nat.add_assoc,List.getElem?_append_right (by omega : xs.length ≤ xs.length+(i+1)),
      Nat.add_sub_cancel_left] at hn
    have pos : 0 < ys.length := by omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem pos] at er
    by_cases first : i = 0
    · subst i
      rw [Option.some.inj er] at hu ⊢
      obtain rfl := Option.some.inj (hu.symm.trans hy)
      refine ⟨_,by',?_,(Function.update_of_ne (by decide : nextField ≠ prevField) _ _).trans hn⟩
      rw [Function.update_self, Nat.zero_sub, List.getElem?_eq_getElem pos, Option.some.inj er]; rfl
    · have neq : ys[i] ≠ y := by
        rw [← Option.some.inj er]
        intro e
        exact first ((List.nodup_append.mp nd).2.1.getElem_inj_iff.mp e)
      rw [List.getElem?_append_right (by omega : xs.length ≤ xs.length+i-1),
        show xs.length+i-1-xs.length = i-1 by omega] at hp
      exact ⟨_,(ch.other _ (sep mx (List.getElem_mem hi)).symm neq).trans hu,hp,hn⟩
