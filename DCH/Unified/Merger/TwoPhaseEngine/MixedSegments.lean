module
public import DCH.Unified.Merger.TwoPhaseEngine.MixedPayment
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine.Mixed
open PointerMachine DCH.Merger DisjointCore DisjointCoreFront DisjointCoreTwoPhase
open MergerCharges

variable {xs ys zs tail : List SiteData} {tested picked a b k w overhead : ℕ}

/-- Leave one entry per input site for advancing the mixed queue. -/
structure Segment (xs ys : List SiteData) (tested picked work : ℕ) : Prop where
  paid : ∃ ops, TreeBill.Trace (archiveReserve xs) (archiveReserve ys) ops ∧
    (∀ op ∈ ops, op.2 = price) ∧ ops.length ≤ xs.length + 2*picked ∧
    work ≤ (ops.map Prod.fst).sum + C_slice*tested + 1

theorem Segment.ledger (s : Segment xs ys tested picked k) :
    Ledger xs ⟨[],ys,tested,picked⟩ k := by
  obtain ⟨ops,tr,fee,count,pay⟩ := s.paid
  exact ⟨ops,tr,fee,by dsimp;omega,pay⟩

private theorem frame {x y : ℕ} {ops} (h : TreeBill.Trace x y ops) (z : ℕ) :
    TreeBill.Trace (x+z) (y+z) ops := by
  induction h with
  | nil => exact .nil _
  | cons hd _ ih => exact .cons (hd.frame z) ih

private theorem append {x y z : ℕ} {ops more} (h : TreeBill.Trace x y ops)
    (r : TreeBill.Trace y z more) : TreeBill.Trace x z (ops ++ more) := by
  induction h with
  | nil => exact r
  | cons hd _ ih => exact .cons hd (ih r)

private theorem reserve_append (xs ys : List SiteData) :
    archiveReserve (xs ++ ys) = archiveReserve xs + archiveReserve ys := by
  simp [archiveReserve]

theorem Ledger.stop : Ledger [] ⟨[],[],0,0⟩ 1 :=
  ⟨[],.nil _,by simp,by simp,by simp⟩

/-- The second scan is charged with the first archive held in the frame.
Newly parked rows precede those from the earlier scan. -/
theorem Ledger.stationary (one : Segment xs ys tested picked k)
    (more : Ledger tail ⟨[],zs,a,b⟩ w) (ne : xs ≠ []) (cap : overhead + 1 ≤ price) :
    Ledger (xs ++ tail) ⟨[],zs ++ ys,tested+a,picked+b⟩ (k+overhead+w) := by
  obtain ⟨ops,tr,fee,count,pay⟩ := one.paid
  obtain ⟨rest,next,fees,num,price'⟩ := more.paid
  have seq := frame tr (archiveReserve tail)
  rw [Nat.add_comm (archiveReserve ys)] at seq
  have all := append seq (frame next (archiveReserve ys))
  rw [←reserve_append,←reserve_append] at all
  have step : TreeBill (archiveReserve (xs++tail)) (archiveReserve (xs++tail)) (overhead+1) price := by
    unfold TreeBill
    omega
  refine ⟨_,.cons step all,?_,?_,?_⟩
  · intro op m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    exact (List.mem_append.mp m).elim (fee op) (fees op)
  · have := List.length_pos_of_ne_nil ne
    simp only [List.length_cons,List.length_append] at num ⊢
    omega
  simp only [List.map_cons,List.sum_cons,List.map_append,List.sum_append,Nat.mul_add] at price' ⊢
  omega

theorem Ledger.reversed {z : SiteData} (more : Ledger tail ⟨[],zs,a,b⟩ w)
    (cap : overhead ≤ price) :
    Ledger (z::tail) ⟨[],zs,a,b⟩ (overhead+w) := by
  obtain ⟨ops,tr,fees,num,pay⟩ := more.paid
  have step : TreeBill (archiveReserve (z::tail)) (archiveReserve tail) overhead price := by
    have le : archiveReserve tail ≤ archiveReserve (z::tail) := by simp [archiveReserve]
    have := Nat.mul_le_mul_left (1+MergerReplace.oracleCost) le
    unfold TreeBill
    omega
  refine ⟨_,.cons step tr,?_,?_,?_⟩
  · intro op m
    rcases List.mem_cons.mp m with rfl|m
    · rfl
    exact fees _ m
  · simp only [List.length_cons] at num ⊢
    omega
  simp only [List.map_cons,List.sum_cons] at pay ⊢
  omega

end DCH.Unified.Merger.TwoPhaseEngine.Mixed
