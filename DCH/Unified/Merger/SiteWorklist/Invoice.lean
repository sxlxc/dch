module

public import DCH.Unified.Merger.SiteWorklist.Descent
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
open DCH.Merger Inversion
open FingerTree24Mut (C_pot_del)
variable {S T : Finset Point} {H : Finset Shortcut} {d : Atlas S T H}
    {base : Rows 10} {valid : Site → Prop} {s : Memory} {x : Site} {xs ys : List Site}

open FingerTree24Mut (K_del K_split)

def walkFee (x : Site) (bill : ℕ) :=
  rate*K_split*(bill+5*x.inner.length+38)+80

inductive Fee (f : Rows 10) (x : Site) : Action → ℕ → Prop
  | probe : Fee f x .probe (localFee x)
  | terminal : Fee f x .terminal 47
  | ray {e : Ray.Exit} (st : e.Stored f x) : Fee f x (.ray e.back) (Ray.fee*e.charge+67)
  | reopen : Fee f x .reopen (rate*(1+physSplitter.C)+projectCost+111)
  | walk {b u is ds zs bill} (data : Inputs f x.inner b ds) (eq : values is = x.inner)
      (tr : Walked u .nil (order b is) ds zs bill) : Fee f x (.walk b) (walkFee x bill)

private theorem chargeWalk {p q k bill : ℕ} (phi : x.phi = physSplitter.scale*p)
    (cost : k+C_pot_del*q ≤ C_pot_del*p+bill+5*x.inner.length+38) :
    k+1+79+rate*(physSplitter.scale*q) ≤ rate*x.phi + walkFee x bill := by
  have h : k+K_del*q ≤ K_del*p+(bill+5*x.inner.length+38) := by
    unfold C_pot_del at cost;omega
  have z := Nat.mul_le_mul_left (rate*K_split) h
  have pos : 0 < rate*K_split :=
    Nat.mul_pos (by unfold rate;omega) (by unfold K_split;omega)
  have := Nat.le_mul_of_pos_left k pos
  have e (i : ℕ) : rate*(physSplitter.scale*i) = rate*K_split*(K_del*i) := by
    change rate*(K_del*K_split*i) = _
    rw [Nat.mul_comm K_del K_split]
    simp only [Nat.mul_assoc]
  rw [phi,e,e,walkFee]
  rw [Nat.mul_add,Nat.mul_add (rate*K_split) (K_del*p)] at z
  omega

theorem Output.invoice {a : Action} {t : Memory} {w k}
    (r : Output d base valid x xs ys w t a k) :
    ∃ f kids bands cost, Move d base x a f kids bands ∧
      Stacks f (view t) (kids++xs) (bands++ys) ∧ Fee base x a cost ∧
      k+rate*(reserve kids+reserve bands) ≤ rate*x.phi+cost := by
  cases r with
  | ray ready post =>
    refine ⟨_,_,_,_,.ray ready,post,.ray ready,?_⟩
    rename_i e
    cases h : e.back <;> simp [reserve,Ray.Exit.update,h,Nat.add_comm]
  | terminal clear post =>
    exact ⟨_,_,_,_,.terminal (w:=w) clear,post,.terminal,by simp [reserve,archived,Nat.add_comm]⟩
  | reopen mode ready hit idx rel post fee =>
    exact ⟨_,_,_,_,.reopen mode ready hit idx rel,post,.reopen,by
      rw [show reserve [] = 0 from rfl,Nat.add_zero];simpa only [Nat.add_assoc] using fee⟩
  | probe post fee =>
    obtain ⟨_,_,ch,_,sum,st⟩ := post.step
    exact ⟨_,_,_,_,.probe ch,st,.probe,by rw [sum];exact fee⟩
  | @walk b ds k is zs p q a g f bill u data ctx _ _ _ eq tr phi em cost =>
    have pay := chargeWalk phi cost
    cases em with
    | far done_ post =>
      subst zs
      rw [show order b [] = [] by simp [order]] at tr
      refine ⟨_,_,_,_,.far ctx data eq tr,post,.walk data eq tr,?_⟩
      simp only [reserve,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,fragment,
        Nat.add_zero,Nat.mul_zero]
      omega
    | hit live fresh post =>
      refine ⟨_,_,_,_,.hit (q:=q) ctx data eq tr live fresh,post,.walk data eq tr,?_⟩
      simpa [reserve,Inversion.residual,fragment] using pay

end Active

end DCH.Unified.Merger.SiteWorklist
