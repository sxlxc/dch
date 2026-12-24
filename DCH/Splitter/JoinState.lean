module

public import DCH.Splitter.Join
public import DCH.Splitter.Window
public import DCH.FingerTree.Endpoint
import Mathlib.Tactic

/-! Joined splitters retain the two previous open sequences and a list of fresh
elements. Endpoint insertion builds a binary concatenation node. Cached first
and last elements suffice for this particular operation. -/

@[expose] public section
namespace DCH.SplitterJoin
open ProtectedSearch

inductive Rope (α : Type*) where
  | empty
  | leaf (x : α)
  | balanced (cursor : FingerTree.Cursor α)
  | window (span : Window α)
  | append (a b : Rope α)

def Rope.items {α} : Rope α → List α
  | .empty => []
  | .leaf x => [x]
  | .balanced c => c.items
  | .window w => w.items
  | .append a b => a.items ++ b.items

/-- Cached extrema and size can be read without traversing the concatenation tree. -/
structure Ends (α : Type*) where
  tree : Rope α
  first : Option α
  last : Option α
  size : ℕ
  first_ok : first = tree.items.head?
  last_ok : last = tree.items.getLast?
  size_ok : size = tree.items.length

namespace Ends
variable {α : Type*}

def empty : Ends α := ⟨.empty,none,none,0,rfl,rfl,rfl⟩

def pushLeft (e : Ends α) (x : α) : Ends α :=
  ⟨.append (.leaf x) e.tree,some x,e.last.or (some x),e.size+1,rfl,
    by simp [Rope.items,e.last_ok,List.getLast?_cons],
    by simp [Rope.items,e.size_ok]⟩

def pushRight (e : Ends α) (x : α) : Ends α :=
  ⟨.append e.tree (.leaf x),e.first.or (some x),some x,e.size+1,
    by simp [Rope.items,e.first_ok,List.head?_append],
    by simp [Rope.items],by simp [Rope.items,e.size_ok]⟩

def ofList : List α → Ends α
  | [] => empty
  | x::xs => (ofList xs).pushLeft x

@[simp] theorem ofList_items (xs : List α) : (ofList xs).tree.items = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [ofList,pushLeft,Rope.items] using congrArg (x :: ·) ih

/-- Loading the remaining deque from right to left performs one left insertion
per deque item. -/
def prepend : List α → Ends α → Ends α
  | [], e => e
  | x::xs, e => (prepend xs e).pushLeft x

@[simp] theorem prepend_items (xs : List α) (e : Ends α) :
    (prepend xs e).tree.items = xs ++ e.tree.items := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa [prepend,pushLeft,Rope.items] using congrArg (x :: ·) ih

end Ends

structure Blocks (α : Type*) where
  left : Ends α
  fresh : List α
  right : Ends α

namespace Blocks
variable {α : Type*}

def items (b : Blocks α) := b.left.tree.items ++ b.fresh ++ b.right.tree.items

/-- Transfer the first `n` fresh items to the left by individual insertions. -/
def advance : ℕ → Blocks α → Blocks α
  | 0, b => b
  | _+1, ⟨l,[],r⟩ => ⟨l,[],r⟩
  | n+1, ⟨l,x::xs,r⟩ => advance n ⟨l.pushRight x,xs,r⟩

theorem advance_ok (n : ℕ) (b : Blocks α) (h : n ≤ b.fresh.length) :
    (advance n b).items = b.items ∧
    (advance n b).left.size = b.left.size + n ∧
    (advance n b).fresh.length = b.fresh.length-n := by
  induction n generalizing b with
  | zero => simp [advance]
  | succ n ih =>
    obtain ⟨l,f,r⟩ := b
    cases f with
    | nil => simp at h
    | cons x xs =>
      have hn : n ≤ xs.length := by simp at h; omega
      obtain ⟨hm,hl,hf⟩ := ih ⟨l.pushRight x,xs,r⟩ hn
      refine ⟨hm.trans ?_,hl.trans ?_,hf.trans ?_⟩
      · simp [items,Ends.pushRight,Rope.items,List.append_assoc]
      · change l.size + 1 + n = l.size + (n + 1)
        omega
      · simp

end Blocks

/-- Canonical list view of a special closed splitter. `xs` indexes its
unchanging contents. -/
structure Closed {α : Type*} (xs : List α) where
  blocks : Blocks α
  stop : ℕ
  colors : ProtectedColoring xs.length
  contents : blocks.items = xs
  stop_ok : stop = blocks.left.size + blocks.fresh.length
  valid : Valid colors blocks.left.size stop

/-- Join two existing handles in constant work once the length of the fresh
deque is known. The list model expresses the color initialization on ranks. -/
def join {α} (l r : Ends α) (fresh : List α) :
    Closed (l.tree.items ++ fresh ++ r.tree.items) :=
  let c : ProtectedColoring (l.tree.items ++ fresh ++ r.tree.items).length :=
    ⟨⟨l.size+fresh.length,by simp only [List.length_append]; have := l.size_ok; omega⟩,⟨l.size,by simp only [List.length_append]; have := l.size_ok; omega⟩⟩
  ⟨⟨l,fresh,r⟩,l.size+fresh.length,c,rfl,rfl,
    ⟨⟨by simp,by simp only [List.length_append]; have := l.size_ok; omega,le_rfl,le_rfl⟩⟩⟩

inductive Reply {α : Type*} (xs : List α) where
  | suspended (next : Closed xs)
  | split (left : Ends α) (pivot : α) (right : Ends α)

structure Measured {α : Type*} (xs : List α) where
  reply : Reply xs
  inspections : ℕ
  transfers : ℕ

private theorem head_some {α} (ys : List α) (h : 0 < ys.length) :
    ∃ x, ys.head? = some x := by cases ys <;> simp_all

private theorem last_some {α} (ys : List α) (h : 0 < ys.length) :
    ∃ x, ys.getLast? = some x := by
  rw [List.getLast?_eq_head?_reverse]
  apply head_some
  simpa using h

/-- A pivot at the last element of the left block is copied to the beginning
of the right block. The other case copies the first element of the right block
to the end of the left one. Both outputs therefore contain the pivot. -/
def finish {α} {xs : List α} (b : Blocks α) (hb : b.items = xs) (i : ℕ)
    (hr : 0 < i ∧ i ≤ xs.length) (hi : i = b.left.size ∨ i = b.left.size+1) :
    Reply xs :=
  let right := Ends.prepend b.fresh b.right
  if he : i = b.left.size then
    match hl : b.left.last with
    | some x => .split b.left x (right.pushLeft x)
    | none => False.elim (by
        obtain ⟨x,hx⟩ := last_some b.left.tree.items (by rw [← b.left.size_ok,← he]; exact hr.1)
        rw [b.left.last_ok,hx] at hl
        contradiction)
  else
    match hh : right.first with
    | some x => .split (b.left.pushRight x) x right
    | none => False.elim (by
        have hi' := hi.resolve_left he
        have hn := congrArg List.length hb
        simp [Blocks.items] at hn
        obtain ⟨x,hx⟩ := head_some right.tree.items (by
          simp [right]
          rw [b.left.size_ok] at hi'
          omega)
        rw [right.first_ok,hx] at hh
        contradiction)

/-- The two open results have the same pivot identity and recover all of the
input in its original order. The first output has one-based length `i`. -/
def SplitAt {α} {xs : List α} (i : ℕ) : Reply xs → Prop
  | .suspended _ => False
  | .split l p r => ∃ front tail, xs = front ++ p :: tail ∧
      i = front.length+1 ∧ l.tree.items = front ++ [p] ∧ r.tree.items = p :: tail

theorem finish_ok {α} {xs : List α} (b : Blocks α) (hb : b.items = xs) (i : ℕ)
    (hr : 0 < i ∧ i ≤ xs.length) (hi : i = b.left.size ∨ i = b.left.size+1) :
    SplitAt i (finish b hb i hr hi) := by
  simp only [finish]
  split
  next he =>
    split
    next p hp =>
      obtain ⟨front,hf⟩ := List.getLast?_eq_some_iff.mp (b.left.last_ok.symm.trans hp)
      refine ⟨front,b.fresh ++ b.right.tree.items,?_,?_,hf,?_⟩
      · rw [← hb,Blocks.items,hf]
        simp
      · rw [he,b.left.size_ok,hf]
        simp
      · simp [Ends.pushLeft,Rope.items]
    next _ => contradiction
  next he =>
    split
    next p hp =>
      have hr' := (Ends.prepend b.fresh b.right).first_ok.symm.trans hp
      rw [Ends.prepend_items] at hr'
      obtain ⟨tail,ht⟩ := List.head?_eq_some_iff.mp hr'
      refine ⟨b.left.tree.items,tail,?_,?_,rfl,?_⟩
      · rw [← hb,Blocks.items,List.append_assoc,ht]
      · rw [hi.resolve_left he,b.left.size_ok]
      · simpa using ht
    next _ => contradiction

/-- Each call either preserves the closed handle and certifies coverage, or
returns two inclusive open results at an uncolored element. -/
def Reply.Correct {α} {xs : List α} (c : ProtectedColoring xs.length) (r : Reply xs) : Prop :=
  match r with
  | .suspended next => next.colors = c ∧ ∀ i, ¬ c.Uncolored i
  | .split _ _ _ => ∃ i, c.Uncolored i ∧ SplitAt i r

private theorem Reply.correct_of_split {α} {xs : List α} {c : ProtectedColoring xs.length}
    {r : Reply xs} {i : ℕ} (h : c.Uncolored i) (hs : SplitAt i r) : r.Correct c := by
  cases r with
  | split => exact ⟨i,h,hs⟩
  | suspended => exact hs.elim

/-- An executed call carries the changes of available fresh items in its
cost invariant. The same inequality telescopes over repeated calls. -/
def Measured.Correct {α} {xs : List α} (c : ProtectedColoring xs.length)
    (fresh : ℕ) (m : Measured xs) : Prop :=
  m.reply.Correct c ∧ m.inspections + m.transfers +
      3*(match m.reply with | .suspended next => next.blocks.fresh.length | .split .. => 0)
    ≤ 3*fresh+3

private theorem finish_credit {α} {xs : List α} {i} {r : Reply xs} (hs : SplitAt i r) :
    (match r with | .suspended next => next.blocks.fresh.length | .split .. => 0) = 0 := by
  cases r with
  | split => rfl
  | suspended => exact hs.elim

/-- Run the specialized split on a physical block representation. An insertion
for the second reference to the shared pivot is included in `transfers`. -/
def Closed.split {α} {xs : List α} (s : Closed xs) (c : ProtectedColoring xs.length)
    (hm : s.colors.Shrinks c) : {m : Measured xs // m.Correct c s.blocks.fresh.length} :=
  let old := s.valid.shrinks hm
  let q := query c s.blocks.left.size s.stop old
  have hq := query_correct old
  have hf : q.finger = s.blocks.left.size + q.transfers := hq.1
  have hb : q.finger ≤ s.stop := hq.2.1
  have hstop := s.stop_ok
  have htrans : q.transfers ≤ s.blocks.fresh.length := by omega
  let b := s.blocks.advance q.transfers
  have hok := Blocks.advance_ok q.transfers s.blocks htrans
  have hitems : b.items = xs := hok.1.trans s.contents
  have hleft : b.left.size = q.finger := hok.2.1.trans hf.symm
  have hfresh : b.fresh.length = s.blocks.fresh.length - q.transfers := hok.2.2
  have hout : match q.outcome with
    | .found i => c.Uncolored i ∧ (i = q.finger ∨ i = q.finger+1)
    | .suspended => Valid c q.finger s.stop ∧ ∀ i, ¬ c.Uncolored i := hq.2.2
  match he : q.outcome with
  | .found i =>
    have hr : c.Uncolored i ∧ (i = q.finger ∨ i = q.finger+1) := by simpa only [he] using hout
    have hi : i = b.left.size ∨ i = b.left.size+1 := by rw [hleft]; exact hr.2
    let ans := finish b hitems i hr.1.real hi
    have ha := finish_ok b hitems i hr.1.real hi
    ⟨⟨ans,2*(q.transfers+1),q.transfers+(s.stop-q.finger)+1⟩,by
      refine ⟨Reply.correct_of_split hr.1 ha,?_⟩
      change 2*(q.transfers+1)+(q.transfers+(s.stop-q.finger)+1)+3*_ ≤ _
      rw [finish_credit ha]
      omega⟩
  | .suspended =>
    have hr : Valid c q.finger s.stop ∧ ∀ i, ¬ c.Uncolored i := by simpa only [he] using hout
    let next : Closed xs := ⟨b,s.stop,c,hitems,by omega,by rw [hleft]; exact hr.1⟩
    ⟨⟨.suspended next,2*(q.transfers+1),q.transfers⟩,by
      refine ⟨⟨rfl,hr.2⟩,?_⟩
      change 2*(q.transfers+1)+q.transfers+3*b.fresh.length ≤ _
      omega⟩

section Interface
variable {α : Type*} [LinearOrder α] {xs : List α}

/-- Read a special closed splitter as the general splitter specification. -/
def Closed.asSpec (s : Closed xs) (hs : xs.Pairwise (· < ·)) : SplitterSpec α .closed :=
  ⟨xs,hs,(s.colors,s.blocks.left.size,s.stop),s.valid.bracket⟩

theorem join_agrees (a b : Ends α) (fresh : List α)
    (h : (a.tree.items++fresh++b.tree.items).Pairwise (· < ·))
    (ha : a.tree.items.Pairwise (· < ·)) (hb : b.tree.items.Pairwise (· < ·)) :
    let result := (join a b fresh).asSpec h
    let general := SplitterSpec.join (SplitterSpec.build _ ha) (SplitterSpec.build _ hb) fresh h
    result.items = general.items ∧ (∀ i, result.cursor.1.inspect i = general.cursor.1.inspect i) := by
  refine ⟨rfl,?_⟩
  intro i
  change (decide (i ≤ a.size+fresh.length),decide (a.size < i)) =
    (decide (i ≤ a.tree.items.length+fresh.length),decide (a.tree.items.length < i))
  rw [a.size_ok]

/-- Under a common sorted input the open handles are exactly the two sorted
inclusive subsequences in the split interface. -/
theorem split_agrees (s : Closed xs) (hs : xs.Pairwise (· < ·))
    (c : ProtectedColoring xs.length) (hc : s.colors.Shrinks c) :
    match (s.split c hc).val.reply with
    | .suspended next => (next.asSpec hs).items = xs ∧ next.colors = c ∧ ∀ i, ¬ c.Uncolored i
    | .split l p r => ∃ (i : ℕ) (hi : c.Uncolored i),
      let parts := SplitterSpec.parts (s.asSpec hs) i hi.real
      l.tree.items = parts.partLeft.items ∧ p = parts.pivot ∧ r.tree.items = parts.partRight.items := by
  have h := (s.split c hc).property.1
  cases he : (s.split c hc).val.reply with
  | suspended next =>
    rw [he] at h
    exact ⟨rfl,h⟩
  | split l p r =>
    rw [he] at h
    obtain ⟨i,hi,front,tail,hxs,hrank,hl,hr⟩ := h
    refine ⟨i,hi,?_⟩
    have hin : i-1 < xs.length := by have := hi.real; omega
    change l.tree.items = xs.take i ∧ p = xs[i-1] ∧ r.tree.items = xs.drop (i-1)
    have hp : i-1 = front.length := by omega
    have hleft : xs.take i = front ++ [p] := by
      rw [hxs,hrank,List.take_succ_eq_append_getElem (by simp)]
      simp
    have hright : xs.drop (i-1) = p::tail := by rw [hxs,hp,List.drop_left]
    refine ⟨hl.trans hleft.symm,?_,hr.trans hright.symm⟩
    simp [hxs,hp]

end Interface

/-- A trace of actual suspended calls, starting from any retained handle. -/
inductive Suspensions {α : Type*} {xs : List α} (first : Closed xs) :
    Closed xs → ℕ → ℕ → Prop
  | empty : Suspensions first first 0 0
  | step {s t calls cost} (hist : Suspensions first s calls cost)
      {c : ProtectedColoring xs.length} (hm : s.colors.Shrinks c)
      (he : (s.split c hm).val.reply = .suspended t) :
      Suspensions first t (calls+1)
        (cost + (s.split c hm).val.inspections + (s.split c hm).val.transfers)

theorem Suspensions.accounting {α} {xs : List α} {first s : Closed xs} {calls cost}
    (h : Suspensions first s calls cost) :
    cost + 3*s.blocks.fresh.length ≤ 3*first.blocks.fresh.length+3*calls := by
  induction h with
  | empty => simp
  | step hist hm he ih =>
    have hh := (Closed.split _ _ hm).property.2
    rw [he] at hh
    dsimp only at hh
    omega

/-- Across all calls, the physical join-split algorithm performs at most
three times the number of fresh elements plus three times the number of calls
in combined color inspections and endpoint insertions. -/
theorem totalJoinSplit {α} (l r : Ends α) (f : List α)
    {s : Closed (l.tree.items++f++r.tree.items)} {calls cost}
    (h : Suspensions (join l r f) s calls cost)
    (c : ProtectedColoring (l.tree.items++f++r.tree.items).length) (hm : s.colors.Shrinks c) :
    cost + (s.split c hm).val.inspections + (s.split c hm).val.transfers ≤
      3*f.length+3*(calls+1) := by
  have hh := (s.split c hm).property.2
  have hp := h.accounting
  change cost + 3*s.blocks.fresh.length ≤ 3*f.length+3*calls at hp
  omega

end DCH.SplitterJoin
