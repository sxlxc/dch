module

public import DCH.Splitter.ProbeDynamicCutLeaf
import Mathlib.Tactic

/-! An ordinary suspended search retains one tower, digit, or block pointer and the current lower boundary. Each individual transition follows only bounded-size records and the successor or predecessor links of the underlying sequence. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

open Replay
inductive Body (α : Type)
  | rise {h : ℕ} (t : Tower α h)
  | strip {h : ℕ} (xs : List (Block α h))
  | down {h : ℕ} (b : Block α h)
  | end_

def Body.rows : Body α → List α
  | .rise t => values false t
  | .strip xs => xs.flatMap (Block.values false)
  | .down b => b.values false
  | .end_ => []

structure Finger (α : Type) where
  base : α
  body : Body α

inductive Signal (α : Type)
  | hit
  | stop
  | next (p : Finger α)

def turn (t : Tape α) (test : α → Bool × Bool) (p : α) (x y : Finger α) : Signal α :=
  match testPair test (p,t.next p) with
  | .found _ => .hit
  | .pause => .stop
  | .left => .next x
  | .right => .next y

def expandAt (t : Tape α) (test : α → Bool × Bool) (p q : α) (x y z : Finger α) : Signal α :=
  match testPair test (p,t.next p) with
  | .found _ => .hit
  | .pause => .stop
  | .left => .next x
  | .right => turn t test q y z

def choose (t : Tape α) (test : α → Bool × Bool) (a : α) : Body α → Signal α
  | .rise .empty | .strip [] | .end_ => turn t test a ⟨a,.end_⟩ ⟨a,.end_⟩
  | .rise (.single b) => .next ⟨a,.down b⟩
  | .rise (.tier l r m) =>
    let p := (l.rows.getLast (by have := l.small;intro e;rw [e,List.length_nil] at this;omega)).hi
    let q := t.prev (r.rows.getLast (by have := r.small;intro e;rw [e,List.length_nil] at this;omega)).lo
    expandAt t test p q ⟨a,.strip l.rows⟩ ⟨p,.rise m⟩ ⟨q,.strip r.rows.reverse⟩
  | .strip (x::xs) => turn t test x.hi ⟨a,.down x⟩ ⟨x.hi,.strip xs⟩
  | .down (h:=0) x => turn t test a ⟨a,.end_⟩ ⟨x.hi,.end_⟩
  | .down (h:=_+1) x =>
    let l := (split false x).1
    let r := (split false x).2
    turn t test l.hi ⟨a,.down l⟩ ⟨l.hi,.down r⟩

def Fits (row : ℕ → α) (lo hi : ℕ) (xs : List α) :=
  lo+xs.length=hi ∧ ∀i (h : i<xs.length),xs[i]=row (lo+i+1)

variable {row : ℕ → α} {lo hi : ℕ} {xs ys : List α}

theorem Fits.parts (ok : Fits row lo hi (xs++ys)) :
    Fits row lo (lo+xs.length) xs ∧ Fits row (lo+xs.length) hi ys := by
  obtain ⟨size,seq⟩ := ok
  rw [List.length_append] at size
  refine ⟨⟨rfl,?_⟩,⟨by omega,?_⟩⟩
  · intro i h
    rw [←List.getElem_append_left (as:=xs) (bs:=ys) h,seq]
    rw [List.length_append];omega
  · intro i h
    have := seq (xs.length+i) (by rw [List.length_append];omega)
    rw [List.getElem_append_right (by omega),Nat.add_assoc] at this
    simpa only [Nat.add_sub_cancel_left,Nat.add_assoc] using this

theorem Fits.last (ok : Fits row lo hi xs) {x : α} (end_ : xs.getLast?=some x) :
    x=row hi := by
  have pos : 0<xs.length := by
    cases xs with
    | nil => cases end_
    | cons => simp
  rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at end_
  have seen := ok.2 (xs.length-1) (by omega)
  rw [Option.some.inj end_,show lo+(xs.length-1)+1=hi by have := ok.1;omega] at seen
  exact seen

theorem Fits.first (ok : Fits row lo hi xs) {x : α} (first_ : xs.head?=some x) :
    x=row (lo+1) := by
  cases xs with
  | nil => cases first_
  | cons a xs =>
    cases first_
    exact ok.2 0 (by simp)

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
