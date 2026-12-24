module

public import DCH.Unified.Merger.SiteWorklist.Engine
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SiteWorklist
open PointerMachine HeapFrame DCH.Unified.JoinDelete CertRefine SplitterIO
open FingerTree24Mut (Step Item)
open FingerTree24SplitJoin (Rep)
open Splitter (physSplitter firstPtr lastPtr values)
open scoped Classical

open Active Inversion
open FingerTree24Mut (K_split)
variable {S T : Finset Point} {H : Finset Shortcut}
  {read : Decoder S T H} {owed : Word → Bool} {x : Site} {a : Action}
  {f h : Rows 10} {xs ys : List Site} {cost bill n m v : ℕ}

def vertical (kind : Word → Kind) (w : Word) := decide ((kind w).role.credit = 1)
def totalPotential (kind : Word → Kind) (outer : Site → ℕ) (xs : List Site) :=
  (xs.map fun x => sitePotential (eligible x) (outer x) (kind x.cell.leftBound)
    (kind x.cell.rightBound) x).sum

theorem balance (kind : Word → Kind) (outer : Site → ℕ) (xs : List Site) :
    totalPotential kind outer xs =
      budget (vertical kind) xs + (xs.map outer).sum + rate*reserve xs := by
  have unit (w : Word) : (vertical kind w).toNat = (kind w).role.credit := by
    unfold vertical
    cases (kind w).role <;> rfl
  induction xs with
  | nil => simp [totalPotential,budget,reserve]
  | cons x xs ih =>
    change sitePotential _ _ _ _ x + totalPotential kind outer xs =
      score _ x + budget _ xs + (outer x + (xs.map outer).sum) + rate*(x.phi + reserve xs)
    rw [ih,Nat.mul_add rate,score,unit,unit]
    change units _ _ _ _ _ + rate*x.phi + _ = _
    unfold units DCH.Merger.sitePotential
    omega

theorem Active.Move.weight_le {d : Atlas S T H} (mv : Move d f x a h xs ys)
    (ok : Charges owed f x a) : ∀ y ∈ xs, weight y ≤ weight x := by
  cases mv with
  | @ray e st => cases b : e.back <;> simp [Ray.Exit.update,b,weight]
  | terminal | far => simp
  | probe ch => exact ch.debit.2.1
  | reopen _ _ _ _ r =>
    cases r <;> simp [weight,survivor,childL,childR]
  | @hit b u is zs ds q k ctx data eq tr live fresh =>
    have := walk_length ok data eq tr
    simp [weight,Inversion.residual,Splitter.values];omega

theorem Active.Tally.counted (tr : Tally read owed f xs h ys bill n m v)
    (limit : ℕ) (maxSize : ∀ x ∈ xs, weight x ≤ limit) : m ≤ n*limit := by
  induction tr with
  | done => exact Nat.zero_le _
  | @step g k h x act kids bands xs rest cost bill n m v i j mv charge fee more ih =>
    have one := maxSize x List.mem_cons_self
    have le := ih fun y mem => (List.mem_append.mp mem).elim
      (fun hy => (mv.weight_le charge y hy).trans one) (fun hy => maxSize y (.tail _ hy))
    rw [Nat.succ_mul]
    apply Nat.add_le_add le
    apply le_trans _ one
    cases fee <;> simp [fresh,weight]
    split <;> omega

/-- Dispatches are paid by the initial site budget. This bound keeps
the extra traversals of open trees and the actual scan charges explicit. -/
theorem Active.Tally.paid {kind : Word → Kind} (outer : Site → ℕ)
    (tr : Tally read (vertical kind) f xs h ys bill n m v) {work : ℕ}
    (price : work + rate*reserve ys ≤ rate*reserve xs+bill+5) :
    n + (xs.map outer).sum + rate*reserve xs ≤ totalPotential kind outer xs ∧
    work + rate*reserve ys ≤ rate*reserve xs +
      ((rate*(1+physSplitter.C)+projectCost+111+overhead)*n +
      (rate*(physSplitter.C+10)+rate*K_split*5)*m + (Ray.fee+rate*K_split)*v) + 5 := by
  obtain ⟨le,charge⟩ := tr.bound
  rw [balance]
  exact ⟨Nat.add_le_add (Nat.add_le_add le le_rfl) le_rfl,
    price.trans (Nat.add_le_add (Nat.add_le_add le_rfl charge) le_rfl)⟩

end DCH.Unified.Merger.SiteWorklist
