module

public import DCH.Kinetic.ChainWindow

/-! The same exterior records serve before and after a deletion. Only the
replaced vertex, the reported vertices and the two neighboring records
can require new fields. -/

@[expose] public section
noncomputable section

namespace DCH.Kinetic.ChainTree

open Merger Cslib.Algorithms.Lean

/-- Points immediately outside a replacement, and the chain strictly
beyond these two points. The empty end has no exterior part. -/
structure Border where
  before : List Point
  lower : Option Point
  upper : Option Point
  after_ : List Point
  leftEnd : lower = none → before = []
  rightEnd : upper = none → after_ = []

def Border.whole (b : Border) (fresh : List Point) :=
  b.before ++ (b.lower.toList ++ fresh ++ b.upper.toList) ++ b.after_

def Border.lowerPart (b : Border) := links none b.before b.lower
def Border.upperPart (b : Border) := links b.upper b.after_ none

def Border.middle (b : Border) (fresh : List Point) :=
  links b.before.getLast? (b.lower.toList ++ fresh ++ b.upper.toList) b.after_.head?

theorem Border.parts (b : Border) (fresh : List Point) :
    links none (b.whole fresh) none = b.lowerPart ++ b.middle fresh ++ b.upperPart := by
  let mid := b.lower.toList++fresh++b.upper.toList
  change links none (b.before++mid++b.after_) none = _
  rw [List.append_assoc,links_append none b.before (mid++b.after_),links_append _ mid b.after_]
  simp only [Option.or_none]
  have L : links none b.before (mid++b.after_).head? = b.lowerPart := by
    cases e : b.lower with
    | none => simp [b.leftEnd e,Border.lowerPart,links]
    | some x => simp [Border.lowerPart,mid,e,List.append_assoc]
  have R : links (mid.getLast?.or b.before.getLast?) b.after_ none = b.upperPart := by
    cases e : b.upper with
    | none => simp [b.rightEnd e,Border.upperPart,links]
    | some x => simp [Border.upperPart,mid,e,List.getLast?_append]
  rw [L,R]; simp [Border.middle,mid,List.append_assoc]

def Border.lo (b : Border) (p : Point) : Option Neighbors := b.lower.map (fun x => ⟨b.before.getLast?,x,some p⟩)
def Border.hi (b : Border) (p : Point) : Option Neighbors := b.upper.map (fun x => ⟨some p,x,b.after_.head?⟩)
def Border.pivot (b : Border) (p : Point) : Neighbors := ⟨b.lower,p,b.upper⟩

theorem Border.single (b : Border) (p : Point) :
    b.middle [p] = (b.lo p).toList ++ [b.pivot p] ++ (b.hi p).toList := by
  cases x : b.lower <;> cases y : b.upper <;>
    simp [Border.middle,Border.lo,Border.hi,Border.pivot,x,y,links]
  all_goals first
    | simp [b.leftEnd x,b.rightEnd y]
    | simp [b.leftEnd x]
    | simp [b.rightEnd y]

theorem Border.source (b : Border) (p : Point) :
    (links none (b.whole [p]) none).reverse =
      b.upperPart.reverse ++ (b.hi p).toList ++ [b.pivot p] ++ (b.lo p).toList ++ b.lowerPart.reverse := by
  rw [b.parts,b.single]
  cases e₁ : b.hi p <;> cases e₂ : b.lo p <;>
  simp [List.reverse_append,List.append_assoc]

theorem Border.of_split (l r : List Point) :
    ∃ b : Border, ∀ m, b.whole m = l++m++r := by
  let z : Border := ⟨l.dropLast,l.getLast?,r.head?,r.tail,fun x => by simp [List.getLast?_eq_none_iff.mp x],
    fun x => by simp [List.head?_eq_none_iff.mp x]⟩
  refine ⟨z,fun m => ?_⟩
  have L : l.dropLast++l.getLast?.toList = l := by
    cases e : l.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp e]
    | some x => obtain ⟨s,rfl⟩ := List.getLast?_eq_some_iff.mp e; simp
  have R : r.head?.toList++r.tail = r := by cases r <;> simp
  change l.dropLast++(l.getLast?.toList++m++r.head?.toList)++r.tail = _
  simpa only [List.append_assoc] using congrArg₂ (fun a b => a++m++b) L R

def atOptional (s : Index) (p : Option Point) : TimeM ℕ (Option Neighbors) :=
  match p with
  | none => ⟨none,1⟩
  | some q => atPoint s q

theorem atOptional_ok {s : Index} (l r : List Neighbors) (v : Option Neighbors)
    (src : sequence s = l++v.toList++r) (sorted : Descending (sequence s)) :
    (atOptional s (v.map Neighbors.point)).ret = v := by
  cases v with
  | none => rfl
  | some v => exact atPoint_ok (by simpa using src) sorted

theorem atOptional_cost (s : Index) (v : Option Point) : (atOptional s v).time ≤ 3*height s+1 := by
  cases v with
  | none => change 1 ≤ _; omega
  | some v => exact le_rfl

/-- Input is the ordered list returned by deleting the visible vertex.
The extreme keys outside that list are fetched from the old central
record, and the adjacent records supply the remaining outer links. -/
def replaceVisible (s : Index) (p : Point) (fresh : List Point) : TimeM ℕ Index := do
  let some old ← atPoint s p | pure s
  let left ← atOptional s old.prev
  let right ← atOptional s old.next
  let points := old.prev.toList++fresh++old.next.toList
  let updates := (links (left.bind Neighbors.prev) points (right.bind Neighbors.next)).reverse
  let z ← writeWindow s p old.next old.prev updates
  ⟨z,5*fresh.length+15⟩

end DCH.Kinetic.ChainTree
