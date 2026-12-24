module

public import DCH.Splitter.ProbeJoinRelease
public import DCH.Splitter.ProbeScalar
import Mathlib.Tactic

/-! Represent a joined query with boundary fingers and the two retained test pairs. Growth follows next and previous links. Bisection advances once per two decrements of the scalar width. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical


open Replay
variable {ι : Type} {n : ℕ} {col : ProtectedColoring n}

structure Tape (ι : Type) where
  next : ι → ι
  prev : ι → ι

def Tape.Maps (t : Tape ι) (n : ℕ) (row : ℕ → ι) :=
  ∀ i, i≤n → t.next (row i)=row (i+1) ∧ t.prev (row (i+1))=row i

variable {t : Tape ι} {row : ℕ → ι}

def shift (f : ι → ι) (x : ι) : ℕ → ι
  | 0 => x
  | k+1 => shift f (f x) k

def middle (f : ι → ι) (x : ι) : ℕ → ι
  | 0 | 1 => x
  | k+2 => middle f (f x) k

theorem Tape.Maps.right (r : t.Maps n row) {i h} (le : i≤h) (stop : h≤n) :
    shift t.next (row i) (h-i)=row h := by
  rcases le.lt_or_eq with lt|rfl
  · rw [show h-i=h-(i+1)+1 by omega,shift,(r i (by omega)).1,r.right lt stop]
  · simp [shift]
termination_by h-i
decreasing_by omega

theorem Tape.Maps.left (r : t.Maps n row) {i h} (le : i≤h) (stop : h≤n) :
    shift t.prev (row h) (h-i)=row i := by
  rcases le.lt_or_eq with lt|rfl
  · cases h with
    | zero => omega
    | succ h =>
      rw [show h+1-i=h-i+1 by omega,shift,(r h (by omega)).2,r.left (by omega) (by omega)]
  · simp [shift]
termination_by h-i
decreasing_by omega

theorem Tape.Maps.middle (r : t.Maps n row) (i w : ℕ) (stop : i+w≤n) :
    Junction.middle t.next (row i) w=row (i+w/2) := by
  match w with
  | 0 | 1 => rfl
  | w+2 =>
    rw [Junction.middle,(r i (by omega)).1,r.middle (i+1) w (by omega),
      show i+1+w/2=i+(w+2)/2 by omega]

structure Tips (ι : Type) where
  low : ι
  high : ι
  first : ι
  second : ι

def up (a b z : ℕ) := min b (a+z-1)
def down (a b z : ℕ) := min b (max (up a b z+1) (b+1-z))

def tips (row : ℕ → ι) : Cursor → Tips ι
  | .grow l r z => ⟨row l,row r,row (up l r z),row (down l r z)⟩
  | .narrow l r => ⟨row l,row r,row (l+(r-l)/2),row (l+(r-l)/2)⟩

def configure (t : Tape ι) (x y : ι) : Cursor → Tips ι × ℕ
  | .grow l r z =>
    (⟨x,y,shift t.next x (up l r z-l),shift t.prev y (r-down l r z)⟩,
      4*(up l r z-l)+4*(r-down l r z)+12)
  | .narrow l r =>
    let m := middle t.next x (r-l)
    (⟨x,y,m,m⟩,4*(r-l)+12)

def entryFee : Cursor → ℕ
  | .grow l r z => 4*(up l r z-l)+4*(r-down l r z)+12
  | .narrow l r => 4*(r-l)+12

def fringe : Cursor → ℕ × ℕ
  | .grow l r _ | .narrow l r => (l,r)

theorem configure_eq (ok : t.Maps n row) (c : Cursor)
    (ord : (fringe c).1≤(fringe c).2) (lim : (fringe c).2≤n) (pos : ∀l r z,c=.grow l r z → 0<z) :
    configure t (row (fringe c).1) (row (fringe c).2) c = (tips row c,entryFee c) := by
  cases c with
  | narrow l r =>
    simp only [fringe] at ord lim ⊢
    rw [configure,ok.middle l (r-l) (by omega)]
    rfl
  | grow l r z =>
    simp only [fringe] at ord lim ⊢
    have := pos l r z rfl
    rw [configure,ok.right (show l≤up l r z by unfold up;omega)
      (by unfold up;omega),ok.left (show down l r z≤r from min_le_left ..) lim]
    rfl

end DCH.OracleArray.ProbeTree.Junction
