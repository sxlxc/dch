module

public import DCH.Merger.Machine.SpliceEntry
import Mathlib.Tactic

/-! The source header is the head of both threads, in increasing and
decreasing order. An empty source stores null in both header fields. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.SourceSplice
open PointerMachine FingerTree.Code

def nextAt (xs : List ℕ) (fallback : Word) := (xs.head?.map Word.ptr).getD fallback

def Links (h : Storage) (f : Fin 9) : List ℕ → Word → Prop
  | [], _ => True
  | a::xs, last => FingerTree.Code.read h a f=some (nextAt xs last) ∧ Links h f xs last

structure Thread (h : Storage) (root : ℕ) (xs : List Cell) : Prop where
  forward : Links h 1 (root::xs.map Cell.addr) .nil
  backward : Links h 8 (root::(xs.map Cell.addr).reverse) .nil
  unique : (root::xs.map Cell.addr).Nodup
  cells : Chain h 1 xs

theorem nextAt_append (xs ys : List ℕ) (w : Word) : nextAt (xs++ys) w=nextAt xs (nextAt ys w) := by
  cases xs <;> rfl

theorem links_append {h : Storage} {f : Fin 9} (xs ys : List ℕ) (w : Word) :
    Links h f (xs++ys) w ↔ Links h f xs (nextAt ys w) ∧ Links h f ys w := by
  induction xs with
  | nil => simp [Links]
  | cons a xs ih => simp [Links,nextAt_append,ih,and_assoc]

theorem Links.copy {h k : Storage} {xs : List ℕ} {f w} (old : Links h f xs w)
    (same : ∀ a∈xs, FingerTree.Code.read k a f=FingerTree.Code.read h a f) : Links k f xs w := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨(same a List.mem_cons_self).trans old.1,ih old.2 (fun b hb => same b (.tail _ hb))⟩

theorem lastAddr_mem {xs : List Cell} {i : ℕ} (mem : i∈lastAddr xs) : i∈xs.map Cell.addr := by
  obtain ⟨q,hq,eq⟩ : ∃ q, xs.getLast?=some q ∧ q.addr=i := by simpa [lastAddr] using mem
  exact eq ▸ List.mem_map_of_mem (f:=Cell.addr) (List.mem_of_getLast? hq)

theorem linked_read {h : Storage} (root : ℕ) (prev after : Option ℕ) (xs : List Cell)
    (left : prev.getD root ∈ h.keys) (right : after.getD root ∈ h.keys) (tail : ∀ i∈lastAddr xs, i∈h.keys) (a : ℕ) (f : Fin 9) :
    FingerTree.Code.read (linked h root prev after xs) a f =
    if a=after.getD root ∧ f=8 then some (lastWord prev xs)
    else if a=prev.getD root ∧ f=1 then some (firstWord xs after)
    else if a∈lastAddr xs ∧ f=1 then some (ptr after)
    else FingerTree.Code.read h a f := by
  unfold linked rightHeap leftHeap
  rw [set_read (by simpa only [set_keys,tail_keys] using right),set_read (by simpa only [tail_keys] using left)]
  split_ifs <;> try rfl
  all_goals
    unfold tailHeap
    split <;> rename_i eq
    · simp_all
    · rename_i i
      rw [set_read (tail i eq)]
      split_ifs <;> simp_all

theorem chain_fields {xs : List Cell} {h : Storage} {f : Fin 9} (s : Chain h f xs) : Links h f (xs.map Cell.addr) .nil := by
  induction xs with
  | nil => trivial
  | cons q qs ih =>
    obtain ⟨r,lk,_,next,_,tail⟩ := s
    refine ⟨?_,ih tail⟩
    cases qs <;> simp_all [FingerTree.Code.read,head,nextAt]

theorem rows_fields {xs : List Cell} {d : Bool} {h : Storage} {before : Word} (s : SourceRows.Rows h d before xs) :
    Links h 8 (xs.map Cell.addr).reverse before := by
  induction xs generalizing before with
  | nil => trivial
  | cons q qs ih =>
    rw [List.map_cons,List.reverse_cons,links_append]
    exact ⟨ih s.2,s.1.1,trivial⟩

theorem nextAt_head (xs : List Cell) (after : Option ℕ) : nextAt (xs.map Cell.addr) (ptr after)=firstWord xs after := by
  cases xs <;> rfl

theorem nextAt_rev (xs : List Cell) (prev : Option ℕ) : nextAt (xs.map Cell.addr).reverse (ptr prev)=lastWord prev xs := by
  simp only [nextAt,lastWord,lastAddr,List.head?_reverse,List.getLast?_map,Option.map_map]
  cases xs.getLast? <;> rfl

/-- For a thread, deleting one cell and inserting a packet changes only
the links out of the adjacent guard and the links of the packet itself. -/
theorem links_splice {h k : Storage} (f : Fin 9) (before : List ℕ) (guard removed : ℕ) (after fresh : List ℕ) (w : Word)
    (old : Links h f (before++guard::removed::after) w)
    (outside : ∀ a∈before++after, FingerTree.Code.read k a f=FingerTree.Code.read h a f)
    (atGuard : FingerTree.Code.read k guard f=some (nextAt fresh (nextAt after w)))
    (rows : Links k f fresh (nextAt after w)) : Links k f (before++guard::fresh++after) w := by
  obtain ⟨left,rest⟩ := (links_append before (guard::removed::after) w).mp old
  change _ ∧ _ ∧ Links h f after w at rest
  rw [List.append_assoc,links_append]
  refine ⟨left.copy fun a ha => outside a (List.mem_append_left _ ha),?_⟩
  change _ ∧ Links k f (fresh++after) w
  exact ⟨(nextAt_append ..).symm ▸ atGuard,(links_append fresh after w).mpr ⟨rows,rest.2.2.copy fun a ha => outside a (List.mem_append_right _ ha)⟩⟩

end DCH.Merger.Physical.SourceSplice
