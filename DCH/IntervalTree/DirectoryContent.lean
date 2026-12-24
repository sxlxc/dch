module

public import DCH.IntervalTree.DirectoryMap
import Mathlib.Tactic

/-! Child replacement preserves payload identities even when erasure of
those payloads is not injective. The proof uses the exact lists emitted
by zipper closing, directory enumeration and rebuilding. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.BTree
open Cslib.Algorithms.Lean
variable {α β : Type*}

theorem Directory.collapse_entries (fallback : Directory α) (ps : List (Directory α)) (ne : ps ≠ []) :
    (collapse fallback ps).ret.page.entries = children ps := by
  induction ps using collapse.induct fallback with
  | case1 => contradiction
  | case2 p => simp [collapse,children]
  | case3 a b ps pass ih =>
    have len := (pairs_spec (a::b::ps)).2.1
    have pos : pass.ret ≠ [] := List.ne_nil_of_length_pos (by change 0 < (pairs _).ret.length; rw [len]; simp)
    rw [collapse]
    exact (ih pos).trans (pairs_spec _).1

theorem Directory.build_entries (a : Child α) (xs : List (Child α)) (ne : xs ≠ []) : (build a xs).ret.page.entries = xs := by
  apply (collapse_entries (tip a) (xs.map tip) (by simpa)).trans
  clear ne; induction xs with
  | nil => rfl
  | cons a xs ih => simpa [children,page,Page.entries] using congrArg (a::·) ih

theorem Store.repair_entries {g : ℕ} (hg : 2≤g) (p : Store α) (count : p.entries.length = p.arity)
    (x : ℝ) (v : Growth (Child α)) :
    let site := (Directory.seek x p.dir []).ret
    (p.repair g site v).ret.elems.flatMap entries = p.replacement x v := by
  let site := (Directory.seek x p.dir []).ret
  have expected := Directory.seek_position x p.dir [] v.elems
  change Directory.surrounding site.path v.elems = p.replacement x v at expected
  cases v with
  | one a =>
    have got := (Directory.close_spec site.path (.tip a)).1.trans expected
    simpa [repair,site,entries,Growth.elems] using got
  | two a b =>
    let q := Directory.close site.path (Directory.link (.tip a) (.tip b))
    let xs := (Directory.collect q.ret []).ret
    have same : xs = p.replacement x (.two a b) := by
      simpa only [xs,q,List.append_nil] using (Directory.collect_spec q.ret []).1.trans
        (congrArg (· ++ []) ((Directory.close_spec site.path _).1.trans expected))
    have sz : xs.length = p.arity+1 := same ▸ (p.replacement_length x (.two a b)).trans (by simp [count,Growth.extra])
    have all : xs ≠ [] := List.ne_nil_of_length_pos (by omega)
    by_cases fit : p.arity < 2*g
    · simp only [repair,fit,ite_true,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      change (Directory.build a xs).ret.page.entries = _
      rw [Directory.build_entries a xs all,same]
    · simp only [repair,fit,ite_false,Growth.elems,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      change (Directory.build a (xs.take g)).ret.page.entries ++ (Directory.build b (xs.drop g)).ret.page.entries = _
      rw [Directory.build_entries a (xs.take g) (List.ne_nil_of_length_pos (by simp only [List.length_take]; omega)),
        Directory.build_entries b (xs.drop g) (List.ne_nil_of_length_pos (by simp only [List.length_drop]; omega)),
        List.take_append_drop,same]

@[simp] theorem Store.map_entries (f : α → β) (p : Store α) : (p.map f).entries = p.entries.map (Child.map f) :=
  Directory.map_entries ..

theorem Directory.map_position (f : α → β) (x : ℝ) (d : Directory α) :
    (d.map f).page.position x = ⟨(d.page.position x).left.map (Child.map f),
      (d.page.position x).val.map f,(d.page.position x).right.map (Child.map f)⟩ := by
  induction d with
  | tip => rfl
  | fork lo hi k l r il ir => by_cases cmp : x < k <;> simp [map,page,Page.position,cmp,il,ir]

end DCH.IntervalTree.BTree
