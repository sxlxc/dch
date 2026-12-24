module

public import DCH.Splitter.ProbeDynamicClimb
public import DCH.Splitter.ProbeProgress
import Mathlib.Tactic

/-! At the leaf level, opposite orientations search the same linked tree. Two clipped counts recover all bits near either extremity. -/
@[expose] public section
noncomputable section
namespace DCH.OracleArray.ProbeTree.Junction
open Merger ProtectedSearch TreeSplitter
open scoped Classical

namespace Dynamic
variable {α : Type} {h : ℕ}

open Replay

def items (t : Tower α 0) := (view false t).map Block.lo

theorem values_zero (d : Bool) (t : Tower α 0) :
    values d t=(view d t).map Block.lo := by
  unfold values
  induction view d t with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,ih];rfl

theorem values_true (t : Tower α 0) : values true t=(items t).reverse := by
  rw [values_zero,show view true t=_ from view_flip false t,items,List.map_reverse]

variable {test : α → Bool} {xs : List α} {n b : ℕ} {t : Tower α 0}

theorem Prefix.flip (pre : Prefix test xs b) :
    Prefix (fun i => !(test i)) xs.reverse (xs.length-b) := by
  refine ⟨by simp,?_⟩
  intro i h
  have := pre.fits
  rw [List.getElem_reverse]
  rw [List.length_reverse] at h
  simp only [Bool.not_eq_true',←Bool.not_eq_true,pre.bit]
  omega

theorem Seen.clipped {z : Result} {len a h k : ℕ} (ok : Seen z n len a h k) (bound : n≤len) :
    z.index=n ∨ a≤z.index := by
  by_cases ready : z.done=true
  · have := ok.done ready
    have := ok.small
    omega
  · have := ok.stop ready
    omega

def double : ℕ → ℕ
  | 0 => 1
  | j+1 => let x := double j; x+x

theorem double_eq (j : ℕ) : double j=2^j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [double,ih,pow_succ,Nat.mul_two]

def clips (t : Tower α 0) (n : ℕ) (test : α → Bool) (k : ℕ) : (ℕ → Bool) × ℕ :=
  let a := climb false test (k+3) 1 t
  let b := climb true (fun i => !(test i)) (k+3) 1 t
  let side := double k+1
  ((fun j => decide (j ≤ if j ≤ side then a.index else n-b.index)),a.steps+b.steps+k+2)

theorem clips_spec (eq : (items t).length=n) (ok : Prefix test (items t) b) (k : ℕ) :
    let z := clips t n test k
    (∀j,j≤radius k ∨ n≤j+radius k → (z.1 j=true ↔ j≤b)) ∧ z.2≤25*k+84 := by
  have l : Prefix test (values false t) b := by rw [values_zero];exact ok
  have r : Prefix (fun i => !(test i)) (values true t) (n-b) := by rw [values_true,←eq];exact ok.flip
  have old := climb_spec l (k+3)
  have new := climb_spec r (k+3)
  have lo := old.clipped l.fits
  have hi := new.clipped r.fits
  have a := old.small
  have z := new.small
  have pay := old.work
  have fee := new.work
  have bound := ok.fits
  rw [eq] at bound
  have limit := cap_eq 1 (k+3)
  rw [Nat.one_mul,pow_add] at limit
  have pos : 0<2^k := by positivity
  rw [show 2^3=(8 : ℕ) by decide] at limit
  simp only [clips,pow_zero,double_eq,decide_eq_true_eq,radius,
    ite_self,Nat.add_zero] at lo hi a z pay fee ⊢
  refine ⟨?_,by omega⟩
  intro j _
  split <;> omega

end Dynamic

end DCH.OracleArray.ProbeTree.Junction
