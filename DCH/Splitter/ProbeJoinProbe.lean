module

public import DCH.Splitter.ProbeJoinMoves
import Mathlib.Tactic

/-! A retained pair is inspected directly. The chosen compact bracket has actual neighbor pointers at both ends. A successful answer likewise carries the exact splitter row. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical


open Replay
variable {ι : Type} {n a h : ℕ} {col : ProtectedColoring n}

inductive Move (ι : Type)
  | hit (u : ι)
  | stop
  | more (c : Cursor) (x y : ι)

def locate (row : ℕ → ι) : Choice → Move ι
  | .found i => .hit (row i)
  | .pause => .stop
  | .next c => .more c (row (fringe c).1) (row (fringe c).2)

def inspect (t : Tape ι) (test : ι → Bool × Bool) (ptr : Tips ι) : Cursor → Move ι
  | .grow l r z =>
    match testPair test (ptr.first,t.next ptr.first) with
    | .found u => .hit u
    | .pause => .stop
    | .left => .more (.narrow l (up l r z-1)) ptr.low (t.prev ptr.first)
    | .right =>
      match testPair test (ptr.second,t.next ptr.second) with
      | .found u => .hit u
      | .pause => .stop
      | .left => .more (.grow (up l r z+1) (down l r z-1) (2*z))
          (t.next ptr.first) (t.prev ptr.second)
      | .right => .more (.narrow (down l r z+1) r) (t.next ptr.second) ptr.high
  | .narrow l r =>
    match testPair test (ptr.first,t.next ptr.first) with
    | .found u => .hit u
    | .pause => .stop
    | .left => .more (.narrow l (l+(r-l)/2-1)) ptr.low (t.prev ptr.first)
    | .right => .more (.narrow (l+(r-l)/2+1) r) (t.next ptr.first) ptr.high

variable {row : ℕ → ι} {t : Tape ι} {test : ι → Bool × Bool}

def Marks (n : ℕ) (row : ℕ → ι) (test : ι → Bool × Bool) (c : ProtectedColoring n) :=
  ∀i,i≤n+1 → test (row i)=c.inspect i

theorem marks_pair (ok : t.Maps n row) (bits : Marks n row test col) {i : ℕ} (le : i≤n) :
    testPair test (row i,t.next (row i))=interpret row (probe col.inspect i) := by
  rw [(ok i le).1]
  simp only [testPair,bits i (by omega),bits (i+1) (by omega),probe]
  split_ifs <;> rfl

theorem move_left (ok : t.Maps n row) {i : ℕ} (le : i≤n)
    (direction : probe col.inspect i=.left) : t.prev (row i)=row (i-1) := by
  have pos := backward_ind direction
  have eq := (ok (i-1) (by omega)).2
  rwa [show i-1+1=i by omega] at eq
where
  backward_ind (direction : probe col.inspect i=.left) : 0 < i := by
    by_contra! e
    simp [probe,ProtectedColoring.inspect,Nat.eq_zero_of_le_zero e] at direction
    split_ifs at direction

theorem inspect_eq (ok : t.Maps n row) (bits : Marks n row test col)
    (c : Cursor) (start : Valid col (fringe c).1 (fringe c).2)
    (pos : ∀l r z,c=.grow l r z → 0<z) :
    inspect t test (tips row c) c=locate row (Replay.step col.inspect c) := by
  have le := start.ordered
  have stop := start.bounded
  cases c with
  | narrow l r =>
    simp only [fringe] at le stop
    have h := show l+(r-l)/2≤n by omega
    simp only [tips,inspect,step,marks_pair ok bits h]
    cases eq : probe col.inspect (l+(r-l)/2) with
    | found => rfl
    | suspend => rfl
    | left => rw [move_left ok h eq];rfl
    | right => rw [(ok _ h).1];rfl
  | grow l r z =>
    have positive := pos _ _ _ rfl
    simp only [fringe] at le stop
    have h := show up l r z≤n by unfold up;omega
    simp only [tips,inspect,marks_pair ok bits h,Replay.step]
    change _=locate row (match probe col.inspect (up l r z) with
      | .found i => .found i
      | .suspend => .pause
      | .left => .next (.narrow l (up l r z-1))
      | .right =>
        match probe col.inspect (max (up l r z+1) (r+1-z)) with
        | .found i => .found i
        | .suspend => .pause
        | .left => .next (.grow (up l r z+1) (max (up l r z+1) (r+1-z)-1) (2*z))
        | .right => .next (.narrow (max (up l r z+1) (r+1-z)+1) r))
    cases eq : probe col.inspect (up l r z) with
    | found => rfl
    | suspend => rfl
    | left => rw [move_left ok h eq];rfl
    | right =>
      have go := probe_spec start (j:=up l r z) (by change l≤_;unfold up;omega)
        (by change _≤r;exact min_le_left ..)
      rw [eq] at go
      have left : up l r z<r := go.1
      have at_ : down l r z=max (up l r z+1) (r+1-z) := min_eq_right (by omega)
      have h' : down l r z≤n := by omega
      rw [←at_,marks_pair ok bits h']
      cases see : probe col.inspect (down l r z) with
      | found => rfl
      | suspend => rfl
      | left => rw [(ok _ h).1,move_left ok h' see];rfl
      | right => rw [(ok _ h').1];rfl

end DCH.OracleArray.ProbeTree.Junction
