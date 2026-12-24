module
public import DCH.Unified.Merger.DisjointCoreWindow.EditWindow
public import DCH.Unified.Merger.DisjointCoreFront.SiteFrame
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront PerturbCmp
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical

/-- The fragment contains precisely the specified live rows of the bigger heap. -/
structure Fragment (g a : Heap) (ids : List ℕ) : Prop where
  mem : ∀ i, i ∈ a ↔ i ∈ ids
  read : ∀ i row, a.lookup i = some row → g.lookup i = some row

variable {g a b : Heap} {xs ys : List ℕ} {i : ℕ} {r : Row} {x : Data}

theorem Fragment.nil (g : Heap) : Fragment g ∅ [] :=
  ⟨fun _ => iff_of_false Finmap.notMem_empty (by simp),by simp⟩

theorem Fragment.insert (ha : Fragment g a xs) (rd : g.lookup i = some r) :
    Fragment g (a.insert i r) (i::xs) := by
  refine ⟨by simp [ha.mem],?_⟩
  intro k row lk
  by_cases e : k = i
  · subst k; rw [Finmap.lookup_insert] at lk;exact rd.trans lk
  rw [Finmap.lookup_insert_of_ne _ e] at lk
  exact ha.read _ _ lk

theorem Fragment.join (ha : Fragment g a xs) (hb : Fragment g b ys) :
    Fragment g (a ∪ b) (xs ++ ys) := by
  refine ⟨by simp [ha.mem,hb.mem],?_⟩
  intro k row lk
  by_cases m : k ∈ a
  · rw [Finmap.lookup_union_left m] at lk;exact ha.read _ _ lk
  rw [Finmap.lookup_union_right m] at lk;exact hb.read _ _ lk

theorem Fragment.disjoint (ha : Fragment g a xs) (hb : Fragment g b ys)
    (nd : (xs ++ ys).Nodup) : a.Disjoint b :=
  fun j m n => (List.nodup_append.mp nd).2.2 j ((ha.mem _).mp m) j ((hb.mem _).mp n) rfl

def boundIds (d : BoundRec) := d.addr :: (d.line.map Line.addr).toList

theorem bound_fragment {d : BoundRec} (rd : d.stored x g) (nd : (boundIds d).Nodup) :
    ∃ a, Fragment g a (boundIds d) ∧ bounds.owns (.ptr d.addr) a := by
  obtain ⟨_,lk,lines⟩ := rd
  obtain ⟨a,frag,own⟩ : ∃ a, Fragment g a (d.line.map Line.addr).toList ∧
      leaf.owns (optPtr (d.line.map Line.addr)) a := by
    cases e : d.line with
    | none => exact ⟨_,Fragment.nil _,Chain.nil⟩
    | some l =>
      have row := (lines l e).2.2.1
      exact ⟨_,(Fragment.nil _).insert row,leaf_owns _ rfl⟩
  have hd := (Fragment.nil _).insert lk
  have diff : a.Disjoint (single d.addr (boundRow d)) :=
    rows_disjoint_comm (hd.disjoint frag nd)
  refine ⟨_,?_,Chain.cons (r:=boundRow d) (b:=∅) ?_ Chain.nil Finmap.notMem_empty diff⟩
  · have part := frag.join hd
    exact ⟨fun i => (part.mem i).trans (by simp [boundIds,or_comm]),part.read⟩
  exact ⟨a,∅,Finmap.union_empty.symm,rows_disjoint_comm (Finmap.disjoint_empty _),own,rfl⟩

end DCH.Unified.Merger.DisjointCoreWindow.RetireQueue
