module

public import DCH.Unified.Merger.FingerTree24Mut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.FingerTree24SplitJoin

open PointerMachine HeapFrame FingerTree FingerTree.Code.Flow
open FingerTree24 FingerTree24Mut
open scoped Classical


abbrev Reg := Fin R → Word

/-- Splice two entire nonempty levels, including the item level. -/
def bridge (l r : Fin R) : Step R 10 :=
  .seq (.write l nextField r) (.write r prevField l)

/-- Cut immediately before the right pointer. -/
def sever (l r : Fin R) : Step R 10 :=
  .seq (.write l nextField rNull) (.write r prevField r)

structure LinkChange (a b : Rows) (x y : ℕ) : Prop where
  keys : b.keys = a.keys
  structural : ∀ i, AgreeStruct a b i
  other : ∀ i, i ≠ x → i ≠ y → b.lookup i = a.lookup i

theorem disj_of_keys {a b f : Rows} (d : a.Disjoint f) (e : b.keys = a.keys) :
    b.Disjoint f := rows_disjoint_iff_keys.mpr (e.symm ▸ rows_disjoint_iff_keys.mp d)

theorem dll_mem {a : Rows} {xs : List ℕ} (d : DLLAt a xs) {x : ℕ} (m : x ∈ xs) :
    ∃ r, a.lookup x = some r := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨r, h, _⟩ := d i hi
  exact ⟨r, h⟩

theorem links_exec {a f : Rows} {x y : ℕ} {l r v w : Fin R} {g : Reg}
    (hd : a.Disjoint f) (hl : g l = .ptr x) (hr : g r = .ptr y) (hne : x ≠ y)
    {rx ry : Record} (hx : a.lookup x = some rx) (hy : a.lookup y = some ry) :
    ∃ b : Rows,
      (Step.seq (.write l nextField v) (.write r prevField w)).exec ⟨g, a ∪ f⟩ =
        some ⟨g, b ∪ f⟩ ∧ b.Disjoint f ∧ LinkChange a b x y ∧
      b.lookup x = some (Function.update rx nextField (g v)) ∧
      b.lookup y = some (Function.update ry prevField (g w)) := by
  let a' := a.insert x (Function.update rx nextField (g v))
  have ke : a'.keys = a.keys := keys_insert_of_lookup hx
  have hy' : a'.lookup y = some ry := (Finmap.lookup_insert_of_ne _ hne.symm).trans hy
  have ex := Step.exec_seq (exec_write_owned (f := nextField) (v := v) hl hx hd)
    (exec_write_owned (f := prevField) (v := w) hr hy' (disj_of_keys hd ke))
  refine ⟨_, ex, disj_of_keys hd ((keys_insert_of_lookup hy').trans ke),
    ⟨(keys_insert_of_lookup hy').trans ke, fun i => agreeStruct_trans
      (agreeStruct_insert_dll hx (by decide) i) (agreeStruct_insert_dll hy' (by decide) i), ?_⟩,
    (Finmap.lookup_insert_of_ne _ hne).trans (Finmap.lookup_insert _), Finmap.lookup_insert _⟩
  intro i hix hiy
  rw [Finmap.lookup_insert_of_ne _ hiy, Finmap.lookup_insert_of_ne _ hix]

theorem bridge_exec {a f : Rows} {x y : ℕ} {l r : Fin R} {g : Reg} {xs ys : List ℕ}
    (hd : a.Disjoint f) (hl : g l = .ptr x) (hr : g r = .ptr y)
    (el : xs.getLast? = some x) (er : ys.head? = some y)
    (nd : (xs ++ ys).Nodup) (dl : DLLAt a xs) (dr : DLLAt a ys) :
    ∃ b : Rows, (bridge l r).exec ⟨g, a ∪ f⟩ = some ⟨g, b ∪ f⟩ ∧
      b.Disjoint f ∧ LinkChange a b x y ∧ DLLAt b (xs ++ ys) := by
  have mx := List.mem_of_getLast? el
  have my := List.mem_of_head? er
  have sep {u v : ℕ} (hu : u ∈ xs) (hv : v ∈ ys) := nodup_ne_of_mem_lr nd hu hv
  obtain ⟨rx, hx⟩ := dll_mem dl mx
  obtain ⟨ry, hy⟩ := dll_mem dr my
  obtain ⟨b, he, db, ch, bx, by'⟩ := links_exec (v := r) (w := l) hd hl hr (sep mx my) hx hy
  refine ⟨b, he, db, ch, ?_⟩
  rw [hr] at bx
  rw [hl] at by'
  intro i hi
  rw [List.length_append] at hi
  by_cases il : i < xs.length
  · rw [List.getElem_append_left il, List.getElem?_append_left (by omega : i - 1 < xs.length)]
    obtain ⟨u, hu, hp, hn⟩ := dl i il
    by_cases last : i + 1 = xs.length
    · have eq : xs[i] = x := by
        rw [List.getLast?_eq_getElem?, ← last, Nat.add_sub_cancel, List.getElem?_eq_getElem il] at el
        exact Option.some.inj el
      rw [eq] at hu ⊢
      obtain rfl := Option.some.inj (hu.symm.trans hx)
      refine ⟨_, bx, (Function.update_of_ne (by decide : prevField ≠ nextField) _ _).trans hp, ?_⟩
      rw [Function.update_self, last, List.getElem?_append_right le_rfl, Nat.sub_self,
        ← List.head?_eq_getElem?, er]; rfl
    · have ine : xs[i] ≠ x := by
        have j : xs.length - 1 < xs.length := by omega
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem j] at el
        rw [← Option.some.inj el]
        exact fun e => last (by have := (List.nodup_append.mp nd).1.getElem_inj_iff.mp e; omega)
      rw [List.getElem?_append_left (by omega : i + 1 < xs.length)]
      exact ⟨_, (ch.other _ ine (sep (List.getElem_mem il) my)).trans hu, hp, hn⟩
  · have ir : i - xs.length < ys.length := by omega
    rw [List.getElem_append_right (by omega : xs.length ≤ i),
      List.getElem?_append_right (by omega : xs.length ≤ i + 1),
      show i + 1 - xs.length = i - xs.length + 1 by omega]
    obtain ⟨u, hu, hp, hn⟩ := dr _ ir
    have iz : 0 < ys.length := by omega
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem iz] at er
    by_cases first : i = xs.length
    · have ex : 0 < xs.length := List.length_pos_of_mem mx
      have eq : ys[i - xs.length] = y := by simpa [first] using Option.some.inj er
      rw [eq] at hu ⊢
      obtain rfl := Option.some.inj (hu.symm.trans hy)
      refine ⟨_, by', ?_, (Function.update_of_ne (by decide : nextField ≠ prevField) _ _).trans hn⟩
      rw [Function.update_self, first, List.getElem?_append_left (by omega : xs.length - 1 < xs.length),
        ← List.getLast?_eq_getElem?, el]; rfl
    · have ine : ys[i - xs.length] ≠ y := by
        rw [← Option.some.inj er]
        intro e
        have := (List.nodup_append.mp nd).2.1.getElem_inj_iff.mp e
        omega
      rw [List.getElem?_append_right (by omega : xs.length ≤ i - 1),
        show i - 1 - xs.length = i - xs.length - 1 by omega]
      exact ⟨_, (ch.other _ (sep mx (List.getElem_mem ir)).symm ine).trans hu, hp, hn⟩
