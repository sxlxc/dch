module
public import DCH.Unified.Merger.DisjointCoreWindow.LinkWrites
public import DCH.Unified.Merger.SpineFront.PacketFields
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineFront
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow PerturbCmp Filter SpineCore
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

open ArchivePath TaggedLane CutList
variable {h g : Heap} {i : ℕ} {xs ys l r : List ℕ} {p n : Word} {a b : Pair}

theorem DCell.pair (c : DCell h i p n) (off : i ≠ b.node) :
    DCell (joinPair h a b) i (if i = b.loc then .ptr a.loc else p)
      (if i = a.loc then .ptr b.loc else n) := by
  obtain ⟨_,lk,fwd,back⟩ := c
  unfold joinPair
  unfold DCell
  rw [updField_lookup_ne _ _ (mt Option.some.inj off.symm)]
  refine ⟨_,write_at (write_at (write_at lk _ _ _) _ _ _) _ _ _,?_⟩
  split_ifs <;> exact ⟨by first | rfl | exact fwd,by first | rfl | exact back⟩

theorem DCell.move (c : DCell h i p n) (eq : g.lookup i = h.lookup i) : DCell g i p n := by
  unfold DCell;rw [eq];exact c

theorem DLinks.move (c : DLinks h xs) (eq : ∀ i ∈ xs, g.lookup i = h.lookup i) : DLinks g xs :=
  fun l i r e => (c l i r e).move (eq _ (by simp [e]))

def DPart (h : Heap) (l xs r : List ℕ) :=
  ∀ u i v, xs = u ++ i::v → DCell h i (backPtr (l ++ u)) (front (v ++ r))

theorem DPart.append (left : DPart h l xs (ys ++ r)) (right : DPart h (l ++ xs) ys r) :
    DPart h l (xs ++ ys) r := by
  intro p u q e
  rcases List.append_eq_append_iff.mp e with ⟨w,eq,more⟩|⟨w,eq,more⟩
  · subst p
    rw [← List.append_assoc]
    exact right _ _ _ more
  cases w with
  | nil =>
    simp only [List.append_nil,List.nil_append] at eq more
    subst xs
    simpa using right [] u q more.symm
  | cons a w =>
    obtain ⟨rfl,rfl⟩ := List.cons.inj more
    change DCell h _ _ (front ((w ++ ys) ++ r))
    rw [List.append_assoc]
    exact left p u w eq

theorem first_ptr (nd : (l ++ i::r).Nodup) {j : ℕ}
    (eq : front (l ++ i::r) = .ptr j) (u : List ℕ) (q : Word)
    (same : l ≠ [] → q = backPtr l) :
    (if i = j then backPtr u else q) = backPtr (u ++ l) := by
  cases l with
  | nil => rw [ite_eq_left (Word.ptr.inj eq),List.append_nil]
  | cons a l =>
    have ne : i ≠ j := by
      rw [← show a = j from Word.ptr.inj eq]
      exact fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    rw [ite_eq_right ne,same (by simp),backPtr,backPtr,List.getLast?_append_of_ne_nil _ (by simp)]

theorem last_ptr (nd : (l ++ i::r).Nodup) {j : ℕ}
    (eq : backPtr (l ++ i::r) = .ptr j) (u : List ℕ) (q : Word)
    (same : r ≠ [] → q = front r) :
    (if i = j then front u else q) = front (r ++ u) := by
  cases r using List.reverseRecOn with
  | nil => rw [ite_eq_left (by simpa [backPtr,optPtr] using eq),List.nil_append]
  | append_singleton r z =>
    have hit : z = j := by
      rw [← List.cons_append,← List.append_assoc,backPtr,List.getLast?_concat] at eq
      exact Word.ptr.inj eq
    have ne : i ≠ j := by
      rw [← hit]
      exact fun e => (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1 (by simp [e])
    rw [ite_eq_right ne,same (by simp)]
    cases r <;> rfl

end DCH.Unified.Merger.SpineFront
