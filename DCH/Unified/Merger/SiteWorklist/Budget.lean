module

public import DCH.Unified.Merger.SiteWorklist.Step
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

/-- The right child is pushed first. The left child is processed first,
so reversing the output stack gives the left-to-right leaf order. -/
inductive Refinement (base : Rows 10) : List Site → List Site → ℕ → Prop
  | done : Refinement base [] [] 0
  | step {x xs kids bands rest bill}
      (branch : Change base x kids bands) (more : Refinement base (kids++xs) rest bill) :
      Refinement base (x::xs) (bands++rest) (localFee x + 2 + bill)

variable {base : Rows 10} {s : State} {x : Site} {xs ys kids bands : List Site}

@[simp] theorem mass_append (xs ys : List Site) : mass (xs++ys) = mass xs + mass ys := by
  simp [mass]

@[simp] theorem reserve_append (xs ys : List Site) :
    reserve (xs++ys) = reserve xs + reserve ys := by simp [reserve]

@[simp] theorem fuel_append (xs ys : List Site) : fuel (xs++ys) = fuel xs + fuel ys := by
  simp [fuel]

theorem Refinement.closed {bill} (h : Refinement base xs ys bill) :
    ∀ y ∈ ys, y.cell.closed = true := by
  induction h with
  | done => simp
  | step b _ ih =>
    intro y m
    exact (List.mem_append.mp m).elim (b.progress.2.2 y) (ih y)

def volume (xs ys : List Site) := mass xs + mass ys + 2*fuel xs
def spaceRate := physSplitter.C+1+physSplitter.C
def limit (base : Rows 10) (xs ys : List Site) :=
  base.keys.card + spaceRate * volume xs ys + 2

theorem Change.smaller (h : Change base x kids bands) (xs ys : List Site) :
    fuel (kids++xs) < fuel (x::xs) ∧ limit base (kids++xs) (bands++ys) ≤ limit base (x::xs) ys := by
  obtain ⟨a,b,_⟩ := h.progress
  have size : volume (kids++xs) (bands++ys) ≤ volume (x::xs) ys := by
    simp only [volume,mass_append,fuel_append,show mass (x::xs) = weight x + mass xs from rfl,
      show fuel (x::xs) = rank x + fuel xs from rfl]
    omega
  rw [fuel_append,show fuel (x::xs) = rank x + fuel xs from rfl]
  have := Nat.mul_le_mul_left spaceRate size
  unfold limit;omega

theorem Stacks.peak (h : Stacks base s (x::xs) ys) :
    s.size + room x + 2 ≤ limit base (x::xs) ys := by
  obtain ⟨_,g,out,stack⟩ := h
  have pending := stack.space
  have archive := out.space
  have a : (physSplitter.C+1)*(mass (x::xs)+mass ys) ≤
      (physSplitter.C+1)*volume (x::xs) ys :=
    Nat.mul_le_mul_left _ (Nat.le_add_right ..)
  have b : room x ≤ physSplitter.C * volume (x::xs) ys :=
    Nat.mul_le_mul_left _ (show weight x ≤ _ by
      rw [volume,show mass (x::xs) = weight x + mass xs from rfl];omega)
  rw [Nat.mul_add] at a
  rw [limit,spaceRate,Nat.add_mul,Store.size]
  omega

theorem volume_le (xs : List Site) : volume xs [] ≤ 5*mass xs := by
  have h : fuel xs ≤ 2*mass xs := by
    induction xs with
    | nil => simp [fuel,mass]
    | cons x xs ih =>
      change rank x + fuel xs ≤ 2*(weight x + mass xs)
      unfold rank eligible weight;omega
  unfold volume
  rw [show mass [] = 0 from rfl]
  omega

theorem telescope {k w a p z tail kids bands fee bill : ℕ}
    (charge : k + rate*z ≤ rate*p + fee)
    (rest : w + rate*a ≤ rate*(kids+tail) + bill + 1)
    (sum : kids+bands = z) :
    k+2+w + rate*(bands+a) ≤ rate*(p+tail)+(fee+2+bill)+1 := by
  rw [← sum,Nat.mul_add] at charge
  rw [Nat.mul_add] at rest
  rw [Nat.mul_add,Nat.mul_add]
  omega

end DCH.Unified.Merger.SiteWorklist
