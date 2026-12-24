module

public import DCH.IntervalTree.Canonical
import Mathlib.Tactic

/-! Partition a left-to-right envelope stream into chunks (§3.6.2).
The accumulator contains at most one unfinished chunk. Once full, a block
of 2h elements is split into two h-element blocks. Finishing never creates
an undersized final fragment next to a full block. -/

@[expose] public section
namespace DCH.IntervalTree

structure Chunks (α : Type*) where
  doneRev : List (List α)
  pendingRev : List α
  count : ℕ

namespace Chunks
variable {α : Type*}

def empty : Chunks α := ⟨[],[],0⟩

def contents (s : Chunks α) := s.doneRev.reverse.flatten ++ s.pendingRev.reverse

def Valid (h : ℕ) (s : Chunks α) := s.count = s.pendingRev.length ∧ s.count < 2*h ∧
  (∀ chunk ∈ s.doneRev, chunk.length = h) ∧ (s.doneRev ≠ [] → h ≤ s.count)

/-- Each step receives the next record at the stream cursor. -/
def push (h : ℕ) (s : Chunks α) (a : α) : Chunks α :=
  if s.count+1 = 2*h then
    let buf := a::s.pendingRev
    ⟨(buf.drop h).reverse::s.doneRev,buf.take h,h⟩
  else ⟨s.doneRev,a::s.pendingRev,s.count+1⟩

theorem push_valid (h : ℕ) (pos : 0 < h) (s : Chunks α) (ok : s.Valid h) (a : α) :
    (s.push h a).Valid h ∧ (s.push h a).contents = s.contents ++ [a] := by
  obtain ⟨cnt,cap,allLen,lo⟩ := ok
  unfold push
  split
  next full =>
    let buf := a::s.pendingRev
    have size : buf.length = 2*h := by dsimp [buf]; omega
    have eq : (buf.drop h).reverse ++ (buf.take h).reverse = buf.reverse := by
      rw [←List.reverse_append,List.take_append_drop]
    refine ⟨⟨?_,show h < 2*h by omega,?_,fun _ => le_rfl⟩,?_⟩
    · change h = (buf.take h).length; rw [List.length_take,size,Nat.min_eq_left (by omega)]
    · intro L hL
      rcases List.mem_cons.mp hL with rfl|hL
      · change (buf.drop h).reverse.length = h; simp [size]; omega
      · exact allLen _ hL
    · simp only [contents,List.reverse_cons,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
      simpa [contents,List.append_assoc,buf] using congrArg (s.doneRev.reverse.flatten ++ ·) eq
  next notFull =>
    refine ⟨⟨by simp [cnt],show s.count+1 < 2*h by omega,allLen,fun ne => (lo ne).trans (Nat.le_succ _)⟩,?_⟩
    simp [contents,List.append_assoc]

def finish (s : Chunks α) : List (List α) :=
  if s.count = 0 then s.doneRev.reverse else s.doneRev.reverse ++ [s.pendingRev.reverse]

theorem finish_ok {h : ℕ} (pos : 0 < h) (s : Chunks α) (ok : s.Valid h) :
    (s.finish).flatten = s.contents ∧ (∀ L ∈ s.finish, 0 < L.length ∧ L.length < 2*h) ∧
    (∀ L ∈ s.finish, h ≤ L.length ∨ s.finish = [L]) := by
  obtain ⟨cnt,cap,size,lo⟩ := ok
  unfold finish
  split
  next z =>
    have zero : s.pendingRev = [] := List.length_eq_zero_iff.mp (cnt ▸ z)
    have emp : s.doneRev = [] := by_contra (fun ne => by have := lo ne; omega)
    simp [emp,contents,zero]
  next nz =>
    refine ⟨by simp [contents],?_,?_⟩
    · intro L hL
      rcases List.mem_append.mp hL with settled|last
      · rw [size _ (List.mem_reverse.mp settled)]; omega
      · simpa [List.mem_singleton.mp last,←cnt] using And.intro (Nat.pos_of_ne_zero nz) cap
    · intro L hL
      rcases List.mem_append.mp hL with settled|last
      · exact .inl (size _ (List.mem_reverse.mp settled)).ge
      · rw [List.mem_singleton.mp last]
        by_cases emp : s.doneRev = []
        · simp [emp]
        · exact .inl (by simpa [←cnt] using lo emp)

/-- Input visits are charged one per push. Splitting a full pending block
reads at most 3h+1 additional links (take, drop, reverse). The potential
4·count pays for them, including the reversal at the end. -/
def pushCost (h : ℕ) (s : Chunks α) := if s.count+1 = 2*h then 3*h+2 else 1

def streamCost (h : ℕ) (s : Chunks α) : List α → ℕ
  | [] => s.count + s.doneRev.length + 1
  | a::xs => s.pushCost h + streamCost h (s.push h a) xs

theorem pack (h : ℕ) (pos : 0 < h) (xs : List α) :
    let s := xs.foldl (push h) empty
    s.finish.flatten = xs ∧ (∀ L ∈ s.finish, 0 < L.length ∧ L.length < 2*h) ∧
      (∀ L ∈ s.finish, h ≤ L.length ∨ s.finish = [L]) ∧
      streamCost h empty xs ≤ 8*xs.length+1 := by
  have loop (s : Chunks α) (ok : s.Valid h) (ys : List α) :
      let t := ys.foldl (push h) s
      t.Valid h ∧ t.contents = s.contents ++ ys ∧
      streamCost h s ys ≤ 8*ys.length + 4*s.count+s.doneRev.length+1 := by
    induction ys generalizing s with
    | nil => simp [streamCost,ok]; omega
    | cons a ys ih =>
      obtain ⟨valid,eq⟩ := push_valid h pos s ok a
      obtain ⟨hv,he,cost⟩ := ih _ valid
      refine ⟨hv,by simpa [eq,List.append_assoc] using he,?_⟩
      change s.pushCost h + streamCost h (s.push h a) ys ≤ 8*(ys.length+1)+4*s.count+s.doneRev.length+1
      unfold pushCost
      split <;> rename_i full
      · simp only [push,full,↓reduceIte,List.length_cons] at cost
        simp only [push,full,↓reduceIte]
        omega
      · simp only [push,full,↓reduceIte] at cost ⊢
        omega
  obtain ⟨ok,he,time⟩ := loop (empty : Chunks α) (by simp [Valid,empty]; omega) xs
  obtain ⟨content,lo,hi⟩ := finish_ok pos _ ok
  exact ⟨content.trans (by simpa [contents,empty] using he),lo,hi,by simpa [empty] using time⟩

end Chunks
end DCH.IntervalTree
