module
public import DCH.Unified.Merger.DisjointCoreWindow.DoubleCuts
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

open ArchivePath
namespace CutList

variable {h : Heap} {root i : ℕ} {d : Bool} {l u : List ℕ} {c : Cut}
  {p q : Option ℕ} {a b : Word}

def relink (h : Heap) (root : ℕ) (d : Bool) (p q : Option ℕ) :=
  updField (bypassCut h root d p q) q 7 (optPtr p)

theorem relink_paths (f : Walk h 2 (l ++ i::u)) (b : Walk h 7 (l ++ i::u).reverse)
    (nd : (root :: (l ++ i::u)).Nodup) (d : Bool) :
    let g := relink h root d l.getLast? u.head?
    Walk g 2 (l ++ u) ∧ Walk g 7 (l ++ u).reverse := by
  obtain ⟨off,uniq⟩ := List.nodup_cons.mp nd
  have first : Walk (bypassCut h root d l.getLast? u.head?) 2 (l ++ u) := by
    cases l with
    | nil =>
      exact f.2.update (p:=some root) (k:=cutHeadField d) (front u)
        (.inr fun j m e => off (.tail _ ((Option.some.inj e).symm ▸ m)))
    | cons z zs =>
      have eq : bypassCut h root d (z::zs).getLast? u.head? =
          updField h (z::zs).getLast? 2 (front u) := by
        unfold bypassCut
        split
        next e => simp at e
        next j e => rw [e];rfl
      rw [eq];exact f.bypass uniq
  have second : Walk (bypassCut h root d l.getLast? u.head?) 7 (l ++ i::u).reverse := by
    unfold bypassCut
    split
    · exact b.update _ (.inr fun j m e => off (Option.some.inj e ▸ List.mem_reverse.mp m))
    exact b.update _ (.inl (by decide))
  have rev := List.nodup_reverse.mpr uniq
  simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at second rev
  refine ⟨first.update _ (.inl (by decide)),?_⟩
  simpa only [List.getLast?_reverse,front,List.head?_reverse,List.reverse_append,relink] using
    second.bypass rev

theorem relink_header {row : Row} (rd : h.lookup root = some row)
    (head : row (cutHeadField d) = front (l ++ i::u)) (off : root ∉ l ++ i::u) :
    ∃ w, (relink h root d l.getLast? u.head?).lookup root = some w ∧
      w (cutHeadField d) = front (l ++ u) := by
  rw [relink,updField_lookup_ne _ _ (fun e => off (List.mem_append_right _
    (.tail _ (List.mem_of_mem_head? e))))]
  cases l with
  | nil => exact ⟨_,updField_lookup_self _ _ rd,Function.update_self ..⟩
  | cons z zs =>
    unfold bypassCut
    split
    next e => simp at e
    next j e =>
      have ne : j ≠ root := fun eq => off (List.mem_append_left _ (eq ▸ List.mem_of_getLast? e))
      exact ⟨_,(updField_lookup_ne _ _ (mt Option.some.inj ne)).trans rd,head⟩

theorem relink_row (rd : h.lookup c.addr = some (cutRow c a b)) (ne : c.addr ≠ root)
    (d : Bool) (p q : Option ℕ) :
    ∃ v w, (relink h root d p q).lookup c.addr = some (cutRow c v w) := by
  have mid : ∃ w, (bypassCut h root d p q).lookup c.addr = some (cutRow c a w) := by
    cases p with
    | none => exact ⟨_,(updField_lookup_ne _ _ (mt Option.some.inj ne.symm)).trans rd⟩
    | some j =>
      by_cases e : j = c.addr
      · subst j
        refine ⟨optPtr q,(updField_lookup_self _ _ rd).trans ?_⟩
        congr 1;funext k;fin_cases k <;> rfl
      exact ⟨_,(updField_lookup_ne _ _ (mt Option.some.inj e)).trans rd⟩
  obtain ⟨w,lk⟩ := mid
  by_cases e : q = some c.addr
  · subst q
    refine ⟨optPtr p,w,(updField_lookup_self _ _ lk).trans ?_⟩
    congr 1;funext k;fin_cases k <;> rfl
  exact ⟨_,_,(updField_lookup_ne _ _ e).trans lk⟩

end CutList

end DCH.Unified.Merger.DisjointCoreWindow
