module

public import DCH.Unified.Merger.SiteWorklist.Loop
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

def credits (xs : List Site) := (xs.map eligible).sum
def fresh (x : Site) := if x.cell.closed then 0 else weight x
def opened (xs : List Site) := (xs.map fresh).sum
local notation "baseFee" => (rate*(1+physSplitter.C)+5+projectCost+80+2)
local notation "itemFee" => (rate*(physSplitter.C+10))

private theorem fee_arith (r c k f : ℕ) :
    r*((c+10)*f+1+c)+5+k+80+2 = r*(1+c)+5+k+80+2+r*(c+10)*f := by ring

theorem opening_eq (x : Site) : opening x = (physSplitter.C+10)*fresh x := by
    unfold opening fresh
    split
    · exact (Nat.mul_zero _).symm
    rfl

theorem local_eq (x : Site) : localFee x + 2 = baseFee + itemFee*fresh x := by
  rw [localFee,price,opening_eq]
  exact fee_arith rate physSplitter.C projectCost (fresh x)

variable {base : Rows 10} {x : Site} {xs ys kids bands : List Site} {bill : ℕ}

theorem Change.debit (h : Change base x kids bands) :
    credits kids + credits bands + bands.length + kids.length = eligible x + 1 ∧
    (∀ y ∈ kids, weight y ≤ weight x) ∧ opened kids ≤ kids.length * weight x := by
  cases h <;> simp [credits,eligible,childL,childR,weight,paused,opened,fresh]
  omega

/-- Every new leaf after the first corresponds to exactly one distinct
charge against an eligible pivot, even for a split at an end entry. -/
theorem Refinement.counts (r : Refinement base xs ys bill) :
    credits ys + ys.length = credits xs + xs.length ∧ xs.length ≤ ys.length := by
  induction r with
  | done => simp
  | @step x xs kids bands rest bill h _ ih =>
    have d := h.debit.1
    have count : 1 ≤ kids.length+bands.length := by cases h <;> simp
    simp only [credits,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.length_append,List.length_cons] at d ih ⊢
    omega

private theorem combine (a b k u v e : ℕ) :
    a+b*u+(a*k+b*(v+e)) = a*(1+k)+b*(u+(v+e)) := by ring
/-- Separate the cost of closing the initial open trees from the sum
of the sizes of the overlapping children passed back to close. -/
theorem Refinement.invoiceAt (A B : ℕ) (fees : ∀ x, localFee x+2 = A+B*fresh x) (r : Refinement base xs ys bill)
    (n : ℕ) (bound : ∀ x ∈ xs, weight x ≤ n) :
    ∃ extra, extra ≤ 2*(ys.length-xs.length)*n ∧
      bill = A*(ys.length+(ys.length-xs.length)) + B*(opened xs+extra) := by
  induction r with
  | done => exact ⟨0,by simp,by simp [opened]⟩
  | @step x xs kids bands rest bill h next ih =>
    have le := bound _ List.mem_cons_self
    obtain ⟨_,sizes,cost⟩ := h.debit
    obtain ⟨extra,small,eq⟩ := ih (fun y m => (List.mem_append.mp m).elim
      (fun t => (sizes _ t).trans le) (fun t => bound _ (.tail _ t)))
    have more := next.counts.2
    rw [List.length_append] at more
    have rate' : kids.length + 2*bands.length = 2 := by cases h <;> simp
    have even : kids.length = 0 ∨ kids.length = 2 := by cases h <;> simp
    have len : 2*((bands++rest).length-(x::xs).length) =
        kids.length + 2*(rest.length-(kids++xs).length) := by
      simp only [List.length_append,List.length_cons];omega
    have steps : (bands++rest).length + ((bands++rest).length-(x::xs).length) =
        1+(rest.length+(rest.length-(kids++xs).length)) := by
      simp only [List.length_append,List.length_cons];omega
    refine ⟨opened kids+extra,?_,?_⟩
    · rw [len,Nat.add_mul]
      exact Nat.add_le_add (cost.trans (Nat.mul_le_mul_left _ le)) small
    rw [steps,eq,fees x,show opened (kids++xs) = opened kids + opened xs by simp [opened],
      show opened (x::xs) = fresh x + opened xs from rfl,
      show fresh x + opened xs + (opened kids + extra) =
        fresh x + (opened kids + opened xs + extra) by omega]
    exact combine A B (rest.length+(rest.length-(kids++xs).length)) (fresh x)
      (opened kids + opened xs) extra

theorem Refinement.invoice (r : Refinement base xs ys bill)
    (n : ℕ) (bound : ∀ x ∈ xs, weight x ≤ n) :
    ∃ extra, extra ≤ 2*(ys.length-xs.length)*n ∧
      bill = baseFee*(ys.length+(ys.length-xs.length)) + itemFee*(opened xs+extra) :=
  r.invoiceAt baseFee itemFee local_eq n bound

end DCH.Unified.Merger.SiteWorklist
