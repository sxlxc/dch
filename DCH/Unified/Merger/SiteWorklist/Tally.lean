module

public import DCH.Unified.Merger.SiteWorklist.Discipline
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

namespace Active
open Inversion FingerTree24Mut
variable {S T : Finset Point} {H : Finset Shortcut}
  {read : Decoder S T H} {owed : Word → Bool} {x : Site} {a : Action}
  {f h : Rows 10} {xs ys : List Site} {cost bill n m v : ℕ}

def overhead := 21+1+decideStep.depth+2
local notation "fixed" => (rate*(1+physSplitter.C)+projectCost+111+overhead)
local notation "countRate" => (rate*(physSplitter.C+10)+rate*K_split*5)
local notation "scanRate" => (Ray.fee+rate*K_split)

/-- The first counter records tree sizes actually counted. The second
counts ray steps and the amortized deletion and strip-scan work. -/
inductive Expense (f : Rows 10) (x : Site) : Action → ℕ → ℕ → ℕ → Prop
  | probe : Expense f x .probe (localFee x) (fresh x) 0
  | terminal : Expense f x .terminal 47 0 0
  | ray {e : Ray.Exit} (st : e.Stored f x) :
      Expense f x (.ray e.back) (Ray.fee*e.charge+67) 0 e.charge
  | reopen : Expense f x .reopen (rate*(1+physSplitter.C)+projectCost+111) 0 0
  | walk {b u is ds zs bill} (data : Inputs f x.inner b ds) (eq : values is = x.inner)
      (tr : Walked u .nil (order b is) ds zs bill) :
      Expense f x (.walk b) (walkFee x bill) x.inner.length (bill+38)

theorem Fee.expense (r : Fee f x a cost) : ∃ m v, Expense f x a cost m v := by
  cases r with
  | probe => exact ⟨_,_,.probe⟩
  | terminal => exact ⟨_,_,.terminal⟩
  | ray st => exact ⟨_,_,.ray st⟩
  | reopen => exact ⟨_,_,.reopen⟩
  | walk data eq tr => exact ⟨_,_,.walk data eq tr⟩

private theorem arith (a b c d e f g x m v : ℕ) :
    let z := a+b+111+c
    let p := d+e*5
    let q := f+e
    (x+2 = a+5+b+80+2+d*m → x+c ≤ z+p*m+q*0) ∧
    47+c ≤ z+p*0+q*0 ∧ a+b+111+c ≤ z+p*0+q*0 ∧
    f*v+67+c ≤ z+p*0+q*v ∧
    e*(g+5*m+38)+80+c ≤ z+p*m+q*(g+38) := by
  simp only [Nat.mul_zero,Nat.add_mul,Nat.mul_add,Nat.mul_assoc]
  omega

theorem Expense.bound (r : Expense f x a cost m v) :
    cost+overhead ≤ fixed+countRate*m+scanRate*v := by
  have h := arith (rate*(1+physSplitter.C)) projectCost overhead
    (rate*(physSplitter.C+10)) (rate*K_split) Ray.fee
  cases r with
  | probe => exact (h 0 _ _ 0).1 (local_eq x)
  | terminal => exact (h 0 0 0 0).2.1
  | reopen => exact (h 0 0 0 0).2.2.1
  | ray => exact (h 0 0 0 _).2.2.2.1
  | walk => exact (h _ 0 _ 0).2.2.2.2

inductive Tally (read : Decoder S T H) (owed : Word → Bool) :
    Rows 10 → List Site → Rows 10 → List Site → ℕ → ℕ → ℕ → ℕ → Prop
  | done {f : Rows 10} : Tally read owed f [] f [] 0 0 0 0
  | step {f g h : Rows 10} {x : Site} {act : Action} {kids bands xs rest : List Site}
      {cost bill n m v i j : ℕ}
      (move : Move (read f) f x act g kids bands) (charge : Charges owed f x act)
      (fee : Expense f x act cost i j)
      (more : Tally read owed g (kids++xs) h rest bill n m v) :
      Tally read owed f (x::xs) h (bands++rest) (cost+overhead+bill) (n+1) (m+i) (v+j)

private theorem linear {cost bill a b c i j n m v h : ℕ}
    (one : cost+h ≤ a+b*i+c*j) (rest : bill ≤ a*n+b*m+c*v) :
    cost+h+bill ≤ a*(n+1)+b*(m+i)+c*(v+j) := by
  rw [Nat.mul_succ,Nat.mul_add b,Nat.mul_add c];omega

theorem Tally.bound (r : Tally read owed f xs h ys bill n m v) :
    n ≤ budget owed xs ∧ bill ≤ fixed*n+countRate*m+scanRate*v := by
  induction r with
  | done => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | step mv charge fee _ ih =>
    refine ⟨?_,linear fee.bound ih.2⟩
    have le := ih.1
    obtain ⟨dec,_,_,_⟩ := descent mv charge
    rw [budget_append] at le
    exact le.trans_lt (Nat.add_lt_add_right dec _)

end Active

end DCH.Unified.Merger.SiteWorklist
