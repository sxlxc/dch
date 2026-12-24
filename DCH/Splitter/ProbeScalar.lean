module

public import DCH.Splitter.ProbeStep
import Mathlib.Tactic

/-! Scalar control of the deterministic protected search. A replay uses the boundary keys and color ranges only. No scalar key is ever converted to a pointer. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Replay

inductive Cursor where
  | grow (lo hi stride : ℕ)
  | narrow (lo hi : ℕ)

def start (n : ℕ) : Cursor := .grow 0 n 1

def atPos : State c → Cursor
  | .grow lo hi z .. => .grow lo hi z
  | .narrow lo hi .. => .narrow lo hi

theorem shrink (s : State c) (h : c.Shrinks d) : atPos (s.shrink h)=atPos s := by
  cases s <;> rfl

inductive Choice where
  | found (i : ℕ)
  | pause
  | next (r : Cursor)

def step (read : Bits) : Cursor → Choice
  | .grow lo hi z =>
    let j := min hi (lo+z-1)
    match probe read j with
    | .found i => .found i
    | .suspend => .pause
    | .left => .next (.narrow lo (j-1))
    | .right =>
      let t := max (j+1) (hi+1-z)
      match probe read t with
      | .found i => .found i
      | .suspend => .pause
      | .left => .next (.grow (j+1) (t-1) (2*z))
      | .right => .next (.narrow (t+1) hi)
  | .narrow lo hi =>
    let j := lo+(hi-lo)/2
    match probe read j with
    | .found i => .found i
    | .suspend => .pause
    | .left => .next (.narrow lo (j-1))
    | .right => .next (.narrow (j+1) hi)

def erase {s : State c} : OracleArray.State.Step s → Choice
  | .found i .. => .found i
  | .pause _ => .pause
  | .next t .. => .next (atPos t)

theorem exact_step (s : State c) (f : Oracle c) :
    erase (OracleArray.State.step f s)=step c.inspect (atPos s) := by
  rw [←show f.read=c.inspect from funext f.correct]
  cases s with
  | grow =>
    unfold OracleArray.State.step
    simp only
    split <;> rename_i h <;> (conv_rhs => rw [atPos,step,h])
    all_goals first | rfl | split <;> rename_i h' <;> simp [h',erase,atPos]
  | narrow lo hi k rem valid left width budget =>
    unfold OracleArray.State.step
    simp only
    split <;> rename_i h <;> (conv_rhs => rw [atPos,step,h])
    all_goals try rfl
    all_goals
      have chk := f.test valid (j:=lo+(hi-lo)/2) (by omega) (by have := valid.ordered;omega)
      rw [h] at chk
      cases rem with
      | zero => rw [pow_zero] at width;have := chk.1;omega
      | succ => rfl

inductive Route (read : Bits) (first : Cursor) : Cursor → ℕ → Prop
  | initial : Route read first first 0
  | next {s t k} (prev : Route read first s k) (move : step read s=.next t) :
      Route read first t (k+1)

theorem Route.trans {read : Bits} {a b x : Cursor} {k j : ℕ}
    (p : Route read a b k) (q : Route read b x j) : Route read a x (k+j) := by
  induction q with
  | initial => exact p
  | next _ go ih => exact .next ih go

theorem Route.push {read : Bits} {a b x : Cursor} {k : ℕ} (move : step read a=.next b)
    (p : Route read b x k) : Route read a x (k+1) := by
  rw [Nat.add_comm]
  exact (Route.next Route.initial move).trans p

end Replay
end DCH.OracleArray.ProbeTree
