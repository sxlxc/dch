module
public import DCH.Unified.Merger.DisjointCoreTwoPhase.Step
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreTwoPhase
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront CertRefine
open TieBookWrapper (Heap Row Split)
open SplitterFast (fastSplitter)
open scoped Classical

open Dispatch

namespace Phase

def debt : Kind → ℕ
  | .awaiting => 1
  | .inverted => 2
  | .established | .equality => 0

def weight (z : SiteData) := 1 + debt z.lo.kind + debt z.hi.kind
def rank (xs : List SiteData) := (xs.map weight).sum

theorem bounds (z : SiteData) : 1 ≤ weight z ∧ weight z ≤ 5 := by
  have small (k : Kind) : debt k ≤ 2 := by cases k <;> decide
  unfold weight
  have := small z.lo.kind
  have := small z.hi.kind
  omega

def archive (act : Action) (sites : List SiteData) : Bool :=
  match act with
  | .walk b => sites.any fun y => decide ((boundary y b).kind = .inverted)
  | .terminal => true
  | .probe _ => sites.length == 1
  | _ => false

def pending (act : Action) (sites : List SiteData) :=
  if archive act sites then [] else sites

def stored (act : Action) (sites : List SiteData) :=
  if archive act sites then sites else []

def selections (act : Action) (sites : List SiteData) :=
  match act with
  | .reopen => 1
  | .probe _ => if sites.length = 2 then 1 else 0
  | _ => 0

def rate := probeFee + 220

variable {s u t : State} {z : SiteData} {l r w : Word}
    {act : Action} {sites : List SiteData} {spent : ℕ}

theorem hit_pending {back c y} (res : Crossing.Result t z y back c l r w) :
    archive (.walk back) [y] = false := by
  simp [archive,res.changed,Crossing.Contact.bound]

theorem miss_stored {back} (inv : (boundary z back).kind = .inverted) :
    archive (.walk back) [Walk.fragment z] = true := by
  have eq : boundary (Walk.fragment z) back = boundary z back := by cases back <;> rfl
  simp [archive,eq,inv]

theorem progress (out : LocalOutput s u t z l r w act sites spent) :
    rate * rank (pending act sites) + (77 + branchFee act) + 11 ≤
      rate * weight z + rate * (10 * selections act sites) := by
  have base := bounds z
  have room : 220 ≤ rate := by unfold rate;omega
  have charge : rate ≤ rate * weight z := Nat.le_mul_of_pos_right _ base.1
  have step {x y : ℕ} (less : x < y) : rate * x + rate ≤ rate * y := by
    rw [← Nat.mul_succ];exact Nat.mul_le_mul_left _ less
  cases out with
  | @ray back y stop d a b rt S T G τ c _ _ eq was =>
    have less : weight y < weight z := by
      subst y
      cases back <;> simp [weight,Scan.finished,Scan.installHit,DisjointCoreFront.boundary] at was ⊢ <;>
        simp [was,debt]
    have le := step less
    change rate * (weight y + 0) + (77 + 71) + 11 ≤ _
    simp only [Nat.add_zero];omega
  | probe _ _ shape =>
    rcases shape with ⟨len,_⟩|⟨x,y,rfl,_⟩
    · simp only [pending,archive,len,beq_self_eq_true,ite_true,rank,List.map_nil,List.sum_nil,
        Nat.mul_zero,branchFee]
      unfold rate at *
      omega
    have cap : rank [x,y] ≤ 10 := by
      simp only [rank,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      have := bounds x;have := bounds y;omega
    have le := Nat.mul_le_mul_left rate cap
    change rate * rank [x,y] + (77 + (probeFee+129)) + 11 ≤ rate * weight z + rate * (10*1)
    unfold rate at *
    omega
  | @walk back c τ S T G e y result =>
    have less : weight y < weight z := by
      obtain ⟨inv,changed,other,_⟩ := result
      cases back <;>
        simp [DisjointCoreFront.boundary] at inv changed other <;>
        simp [weight,changed,other,Crossing.Contact.bound,inv,debt]
    have le := step less
    rw [pending,hit_pending result,ite_eq_right (by decide : ¬false = true)]
    change rate * (weight y + 0) + (77 + 55) + 11 ≤ rate * weight z + _
    simp only [Nat.add_zero];omega
  | reversed _ data =>
    rw [pending,miss_stored data.inverted,ite_eq_left rfl]
    change rate * 0 + (77 + 55) + 11 ≤ _
    omega
  | @reopen v c f n k x y =>
    have cap : rank [x,y] ≤ 10 := by
      simp only [rank,List.map_cons,List.sum_cons,List.map_nil,List.sum_nil]
      have := bounds x;have := bounds y;omega
    have le := Nat.mul_le_mul_left rate cap
    change rate * rank [x,y] + (77 + (probeFee+129)) + 11 ≤ rate * weight z + rate * (10*1)
    unfold rate at *
    omega
  | terminal =>
    change rate * 0 + (77 + 92) + 11 ≤ _
    omega

end Phase

end DCH.Unified.Merger.DisjointCoreTwoPhase
