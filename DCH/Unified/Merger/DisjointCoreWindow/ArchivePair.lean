module
public import DCH.Unified.Merger.DisjointCoreWindow.ArchivePath
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreWindow
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront
open TieBookWrapper (Heap Row Split Name volume)
open DCH.JoinDelete.Physical (Directory)
open FingerTree24Mut (Step)
open InitLane (Wide)
open scoped Classical

namespace ArchivePath

abbrev Lists := Bool → List ℕ
def both (a : Lists) := a false ++ a true
def delete (a : Lists) (i : ℕ) : Lists := fun b => (a b).filter fun j => decide (j ≠ i)
def redirectHead (w : Word) (i : ℕ) (q : Option ℕ) := if w = .ptr i then optPtr q else w

structure Chains (h : Heap) (a : Lists) : Prop where
  path : ∀ b, Both h (a b)
  unique : (both a).Nodup

structure Removed (h : Heap) (a : Lists) (i : ℕ) (p q : Option ℕ) : Prop where
  read : ∃ r, h.lookup i = some r ∧ r 0 = optPtr p ∧ r 1 = optPtr q
  before : ∀ j, p = some j → j ∈ both a
  after : ∀ j, q = some j → j ∈ both a
  result : Chains (excise h p q) (delete a i)
  heads : ∀ b, front (delete a i b) = redirectHead (front (a b)) i q

variable {h : Heap} {a : Lists} {i : ℕ} {xs : List ℕ}

theorem member_iff : i ∈ both a ↔ ∃ b, i ∈ a b := by
  simp [both,Bool.exists_bool]

theorem Chains.mem (c : Chains h a) (m : i ∈ both a) : i ∈ h := by
  obtain ⟨b,n⟩ := member_iff.mp m;exact (c.path b).1.member n

theorem keep_filter (m : i ∉ xs) :
    (xs.filter fun j => decide (j ≠ i)) = xs :=
  List.filter_eq_self.mpr fun _ n => decide_eq_true fun e => m (e ▸ n)

theorem Chains.remove (c : Chains h a) (m : i ∈ both a) :
    ∃ p q, Removed h a i p q := by
  obtain ⟨d,md⟩ := member_iff.mp m
  obtain ⟨l,r,eq⟩ := List.append_of_mem md
  have sub (b) : a b ⊆ both a := fun _ n => member_iff.mpr ⟨b,n⟩
  have dis (b) (ne : b ≠ d) : List.Disjoint (a d) (a b) := by
    have sep := (List.nodup_append.mp c.unique).2.2
    have apart : List.Disjoint (a false) (a true) := fun _ m n => sep _ m _ n rfl
    cases d <;> cases b <;> first | contradiction | exact apart | exact apart.symm
  have nd : (a d).Nodup := by
    cases d
    · exact (List.nodup_append.mp c.unique).1
    exact (List.nodup_append.mp c.unique).2.1
  have path := c.path d
  rw [eq] at nd path
  have nl : i ∉ l := fun e => (List.nodup_append.mp nd).2.2 _ e _ List.mem_cons_self rfl
  have nr := (List.nodup_cons.mp (List.nodup_append.mp nd).2.1).1
  have del : delete a i d = l ++ r := by
    rw [delete,eq,List.filter_append,keep_filter nl,List.filter_cons,keep_filter nr];simp
  have same (b) (ne : b ≠ d) : delete a i b = a b :=
    keep_filter fun e => dis b ne md e
  have prev (j) (e : l.getLast? = some j) : j ∈ a d :=
    by rw [eq];exact List.mem_append_left _ (List.mem_of_getLast? e)
  have next (j) (e : r.head? = some j) : j ∈ a d :=
    by rw [eq];exact List.mem_append_right _ (.tail _ (List.mem_of_head? e))
  refine ⟨l.getLast?,r.head?,?_,fun _ e => sub _ (prev _ e),fun _ e => sub _ (next _ e),
    ⟨?_,?_⟩,?_⟩
  · obtain ⟨q,lk,post⟩ := path.1.head
    have rev := path.2
    simp only [List.reverse_append,List.reverse_cons,List.append_assoc,List.singleton_append] at rev
    obtain ⟨z,rd,pre⟩ := rev.head
    obtain rfl := Option.some.inj (rd.symm.trans lk)
    exact ⟨_,lk,by simpa only [front,List.head?_reverse] using pre,post⟩
  · intro b
    by_cases ne : b ≠ d
    · rw [same b ne]
      exact ⟨((c.path b).1.update _ (.inr fun _ n e => dis b ne (prev _ e) n)).update _
        (.inl (by decide)),((c.path b).2.update _ (.inl (by decide))).update _
          (.inr fun _ n e => dis b ne (next _ e) (List.mem_reverse.mp n))⟩
    rw [not_ne_iff.mp ne,del];exact cut path nd
  · unfold both delete
    rw [← List.filter_append];exact c.unique.filter _
  intro b
  by_cases ne : b ≠ d
  · rw [same b ne,redirectHead,ite_eq_right]
    intro e
    cases t : a b with
    | nil => simp [t,front,optPtr] at e
    | cons j js =>
      have ji : j = i := Word.ptr.inj (by rw [t] at e;exact e)
      exact dis b ne md (by rw [t,ji];simp)
  rw [not_ne_iff.mp ne,del,eq]
  cases l with
  | nil => simp [front,optPtr,redirectHead]
  | cons j js => simp [front,optPtr,redirectHead,show j ≠ i from fun e => nl (by rw [e];simp)]

end ArchivePath

end DCH.Unified.Merger.DisjointCoreWindow
