module

public import DCH.Splitter.ProbeFringeBits
import Mathlib.Tactic

/-! Recover the exact split key by progressively larger trials. Each trial performs eight finger searches for clipped red and blue thresholds. The lengths of failed trials form a geometric series. -/
@[expose] public section
namespace DCH.OracleArray.ProbeTree
open ProtectedSearch

variable {α : Type} {n : ℕ} {c d : ProtectedColoring n}


namespace Interval
open FingerTree
variable {ι : Type} {t : Links ι ℕ} {L : Layout t}


open Replay
variable {w : Span L} {col later : ProtectedColoring w.size}
  {prev now : Bits} {i need : ℕ}

def snapshot (e : Ends w) (test : Bits) (k : ℕ) : Bits × ℕ :=
  let red := caps e (fun j => (test j).1) k
  let blue := caps e (fun j => !(test j).2) k
  ((fun j => (red.read k j,!(blue.read k j))),red.work+blue.work)

theorem snapshot_spec (keys : Ranked L) (e : Ends w) (k : ℕ)
    (checks : ∀j,prev j=(w.pad col).inspect j) :
    let z := snapshot e prev k
    Agrees w.size (radius k) col.inspect z.1 ∧ z.2≤8*k+44 := by
  let r := fun j => (prev j).1
  let b := fun j => !(prev j).2
  have red : ∀j,r j=true ↔ j≤w.base+col.redEnd.val := by
    intro j
    rw [show r j=(prev j).1 from rfl,checks]
    change decide (j≤w.base+col.redEnd.val)=true ↔ _
    simp
  have blue : ∀j,b j=true ↔ j≤w.base+col.beforeBlue.val := by
    intro j
    rw [show b j=(!(prev j).2) from rfl,checks]
    change (!decide (w.base+col.beforeBlue.val<j))=true ↔ _
    simp
  obtain ⟨cr,hr⟩ := caps_spec keys e k red (Nat.le_of_lt_succ col.redEnd.isLt)
  obtain ⟨cb,hb⟩ := caps_spec keys e k blue (Nat.le_of_lt_succ col.beforeBlue.isLt)
  refine ⟨?_,by change (caps e r k).work+(caps e b k).work≤_;omega⟩
  intro j near
  change col.inspect j=((caps e r k).read k j,!(caps e b k).read k j)
  have colR := hr j near
  have colB := hb j near
  apply Prod.ext
  · apply Bool.eq_iff_iff.mpr
    simpa [ProtectedColoring.inspect] using colR.symm
  · apply Bool.eq_iff_iff.mpr
    simp only [ProtectedColoring.inspect,decide_eq_true_eq,Bool.not_eq_true',
      ←Bool.not_eq_true,colB,not_le]

/-- The allowance includes a linear pass in the trial budget to prepare
the power of two and maintain the bisection parity stack. -/
def attempt (e : Ends w) (prev now : Bits) (k : ℕ) : Option ℕ × ℕ :=
  let a := snapshot e prev k
  let b := snapshot e now k
  (trial a.1 b.1 k (.old (start w.size)),a.2+b.2+32*k+8)

theorem attempt_spec (keys : Ranked L) (e : Ends w) (k : ℕ)
    (before : ∀j,prev j=(w.pad col).inspect j)
    (after : ∀j,now j=(w.pad later).inspect j)
    (path : Replay.Path col.inspect later.inspect (.old (start w.size)) need i) :
    let z := attempt e prev now k
    z.1=(if need≤k then some i else none) ∧ z.2≤48*k+96 := by
  obtain ⟨old,fee⟩ := snapshot_spec keys e k before
  obtain ⟨new,fee'⟩ := snapshot_spec keys e k after
  refine ⟨?_,by unfold attempt;dsimp only;omega⟩
  exact path.try (n:=w.size) (j:=k) (m:=0) (by simp [Mode.position,start,Near])
    (by simpa using old) (by simpa using new)

/-- Fuel bounds the number of retries, independently of the unknown
answer. Each failure doubles the *number of stages* to simulate. -/
def retry (e : Ends w) (prev now : Bits) : ℕ → ℕ → Option ℕ × ℕ
  | 0,_ => (none,0)
  | fuel+1,k =>
    let z := attempt e prev now k
    match z.1 with
    | some i => (some i,z.2)
    | none =>
      let next := retry e prev now fuel (2*k)
      (next.1,z.2+next.2)

theorem retry_spec (keys : Ranked L) (e : Ends w)
    (before : ∀j,prev j=(w.pad col).inspect j)
    (after : ∀j,now j=(w.pad later).inspect j)
    (path : Replay.Path col.inspect later.inspect (.old (start w.size)) need i)
    (fuel k : ℕ) (pos : 0<k) (room : need<k+fuel) (nz : 0<fuel)
    (cap : k≤2*(need+1)) :
    let z := retry e prev now fuel k
    z.1=some i ∧ z.2+144*k≤576*(need+1) := by
  induction fuel generalizing k with
  | zero => omega
  | succ fuel ih =>
    obtain ⟨out,fee⟩ := attempt_spec keys e k before after path
    rw [retry]
    dsimp only
    rw [out]
    by_cases enough : need≤k
    · rw [ite_eq_left enough]
      exact ⟨rfl,by dsimp only;omega⟩
    · rw [ite_eq_right enough]
      obtain ⟨yes,paid⟩ := ih (2*k) (by omega) (by omega) (by omega) (by omega)
      exact ⟨yes,by dsimp only;omega⟩

end Interval
end DCH.OracleArray.ProbeTree
