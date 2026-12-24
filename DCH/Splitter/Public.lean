module

public import DCH.Splitter.Build
public import DCH.Splitter.EndDelete
import Mathlib.Tactic

/-! Unified splitter entry points. Freshly closed trees use the endpoint
search. A join consumes its two cached endpoint handles. A successful split stores the
resulting endpoint handles for immediate reuse by another join. -/

@[expose] public section
namespace DCH.TreeSplitter
open FingerTree
variable {β : Type*} [LinearOrder β]

structure Open (β : Type*) [LinearOrder β] where
  ends : SplitterJoin.Ends β
  sorted : ends.tree.items.Pairwise (· < ·)

def Open.items (s : Open β) := s.ends.tree.items

/-- The ordinary search retains the original outer extrema through every
suspension. A split supplies the two new inner extrema and the split rank. -/
structure Bounds {β : Type*} (xs : List β) where
  first : Option β
  last : Option β
  size : ℕ
  first_ok : first = xs.head?
  last_ok : last = xs.getLast?
  size_ok : size = xs.length

def ofList (xs : List β) (hs : xs.Pairwise (· < ·)) : Open β :=
  let e := SplitterJoin.Ends.ofList xs
  ⟨e,by simpa [e] using hs⟩

theorem ofList_items (xs : List β) (h : xs.Pairwise (· < ·)) : (ofList xs h).items = xs :=
  SplitterJoin.Ends.ofList_items xs

def minimum (s : Open β) : Option β := s.ends.first
def maximum (s : Open β) : Option β := s.ends.last

theorem minimum_spec (s : Open β) : minimum s = s.items.head? := s.ends.first_ok
theorem maximum_spec (s : Open β) : maximum s = s.items.getLast? := s.ends.last_ok

def extendLeft (s : Open β) (x : β) (hx : ∀ y ∈ s.items, x < y) : Open β :=
  ⟨s.ends.pushLeft x,List.pairwise_cons.mpr ⟨hx,s.sorted⟩⟩

def extendRight (s : Open β) (x : β) (hx : ∀ y ∈ s.items, y < x) : Open β :=
  ⟨s.ends.pushRight x,by
    change (s.items++[x]).Pairwise (· < ·)
    simpa [List.pairwise_append] using And.intro (show s.items.Pairwise (· < ·) from s.sorted) hx⟩

def deleteMin (s : Open β) : Option β × Open β :=
  (minimum s,⟨s.ends.pop .left,by
    rw [SplitterJoin.Ends.pop_items]
    exact s.sorted.sublist s.items.tail_sublist⟩)

def deleteMax (s : Open β) : Option β × Open β :=
  (maximum s,⟨s.ends.pop .right,by
    rw [SplitterJoin.Ends.pop_items]
    exact s.sorted.sublist s.items.dropLast_sublist⟩)

theorem deleteMin_spec (s : Open β) : (deleteMin s).1 = s.items.head? ∧
    (deleteMin s).2.items = s.items.tail :=
  ⟨s.ends.first_ok,s.ends.pop_items .left⟩

theorem deleteMax_spec (s : Open β) : (deleteMax s).1 = s.items.getLast? ∧
    (deleteMax s).2.items = s.items.dropLast :=
  ⟨s.ends.last_ok,s.ends.pop_items .right⟩

inductive Closed (β : Type*) [LinearOrder β] (xs : List β) where
  | empty (eq : xs = [])
  | tree (bounds : Bounds xs) (nonempty : xs ≠ [])
      (s : SplitterTree.Closed (SplitterTree.buildLeaves xs nonempty))
  | joined (s : SplitterJoin.Closed xs)

def close (s : Open β) : Closed β s.items :=
  let b : Bounds s.items := ⟨s.ends.first,s.ends.last,s.ends.size,
    s.ends.first_ok,s.ends.last_ok,s.ends.size_ok⟩
  if h : b.size = 0 then .empty (List.length_eq_zero_iff.mp (b.size_ok.symm.trans h)) else
    let hn : s.items ≠ [] := fun he => h (by rw [b.size_ok,he]; rfl)
    .tree b hn (SplitterTree.buildClosed s.items hn)

def join (a b : Open β) (fresh : List β) : Closed β (a.items++fresh++b.items) :=
  .joined (SplitterJoin.join a.ends b.ends fresh)

def Closed.colors {xs : List β} : Closed β xs → ProtectedColoring xs.length
  | .empty _ => ⟨0,0⟩
  | .tree _ _ s => s.colors
  | .joined s => s.colors

inductive Answer (β : Type*) [LinearOrder β] (xs : List β)
  | split (left : Open β) (pivot : β) (right : Open β)
  | pause (next : Closed β xs)

def Answer.correct {xs : List β} (c : ProtectedColoring xs.length) : Answer β xs → Prop
  | .pause s => s.colors = c ∧ ∀ i, ¬ c.Uncolored i
  | .split l p r => ∃ i, c.Uncolored i ∧ l.items = xs.take i ∧ r.items = xs.drop (i-1) ∧
      l.items.getLast? = some p ∧ r.items.head? = some p

omit [LinearOrder β] in
theorem slices {xs l r : List β} {p : β} {i : ℕ}
    (hs : SplitterJoin.SplitAt i (.split (xs := xs) l' p r'))
    (hl : l = l'.tree.items) (hr : r = r'.tree.items) :
    l = xs.take i ∧ r = xs.drop (i-1) ∧ l.getLast? = some p ∧ r.head? = some p := by
  obtain ⟨front,tail,hx,hi,ha,hb⟩ := hs
  subst xs l r
  rw [ha,hb,hi]
  simp [List.take_succ_eq_append_getElem (l := front++p::tail) (i := front.length) (by simp)]

/-- The public joined answer preserves exactly the two concrete open blocks
or the suspended three-block state of the measured special query. -/
def joinedAnswer {xs : List β} (sorted : xs.Pairwise (· < ·)) (c : ProtectedColoring xs.length)
    (reply : SplitterJoin.Reply xs) (hh : reply.Correct c) : {a : Answer β xs // a.correct c} := by
  cases reply with
  | suspended later =>
    exact ⟨.pause (.joined later),hh⟩
  | split l p r =>
    have sl : l.tree.items.Pairwise (· < ·) := by
      obtain ⟨i,_,hs⟩ := hh
      exact (slices hs rfl rfl).1 ▸ sorted.sublist (List.take_sublist ..)
    have sr : r.tree.items.Pairwise (· < ·) := by
      obtain ⟨i,_,hs⟩ := hh
      exact (slices hs rfl rfl).2.1 ▸ sorted.sublist (List.drop_sublist ..)
    refine ⟨.split ⟨l,sl⟩ p ⟨r,sr⟩,?_⟩
    obtain ⟨i,hu,hs⟩ := hh
    exact ⟨i,hu,slices hs rfl rfl⟩

def Closed.query {xs : List β} (s : Closed β xs) (sorted : xs.Pairwise (· < ·))
    (c : ProtectedColoring xs.length) (hm : s.colors.Shrinks c) :
    {a : Answer β xs // a.correct c} := by
  cases s with
  | empty he =>
    subst xs
    refine ⟨.pause (.empty rfl),?_,SplitterTree.empty_covered c⟩
    change (⟨0,0⟩ : ProtectedColoring 0) = c
    obtain ⟨red,blue⟩ := c
    exact congrArg₂ ProtectedColoring.mk (Fin.ext (by have h : red.val < 1 := red.isLt; omega))
      (Fin.ext (by have h : blue.val < 1 := blue.isLt; omega))
  | tree b non state =>
    let z := state.query c hm
    have hh := z.sound
    cases he : z.response with
    | pause later =>
      rw [he] at hh
      exact ⟨.pause (.tree b non later),hh⟩
    | split i r =>
      rw [he] at hh
      obtain ⟨hu,hl,hr,hp,hq⟩ := hh
      have hi : 0 < i ∧ i ≤ xs.length := hu.real
      let left : SplitterJoin.Ends β := ⟨.balanced r.left,b.first,some r.pivot,i,
        by change b.first = r.left.items.head?; rw [hl,b.first_ok,List.head?_take]; simp [Nat.ne_of_gt hi.1],
        hp.symm,by change i = r.left.items.length; rw [hl,List.length_take,Nat.min_eq_left hi.2]⟩
      let right : SplitterJoin.Ends β := ⟨.balanced r.right,some r.pivot,b.last,b.size-(i-1),
        hq.symm,by change b.last = r.right.items.getLast?; rw [hr,b.last_ok,List.getLast?_drop]
                   simp [show ¬ xs.length ≤ i-1 by omega],
        by change b.size-(i-1) = r.right.items.length; rw [hr,List.length_drop,b.size_ok]⟩
      have sl : r.left.items.Pairwise (· < ·) := hl ▸ sorted.sublist (List.take_sublist ..)
      have sr : r.right.items.Pairwise (· < ·) := hr ▸ sorted.sublist (List.drop_sublist ..)
      exact ⟨.split ⟨left,sl⟩ r.pivot ⟨right,sr⟩,i,hu,hl,hr,hp,hq⟩
  | joined state =>
    let z := state.split c hm
    exact joinedAnswer sorted c z.val.reply z.property.1

end DCH.TreeSplitter
