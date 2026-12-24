module

public import DCH.Unified.Merger.MergerReplace.Query


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

open Splitter (physSplitter)
open FingerTree24Mut (K_del K_split C_del C_pot_del C_pot_ins)
open FingerTree24SplitJoin (C_join C_pot_join C_split C_pot_split)

/-- Reserves are in Forest units. A closed handle contributes its
contract potential, an open handle contributes scale times its tree potential. -/
def TreeBill (p q work fee : ℕ) : Prop :=
  work + (1+oracleCost)*q ≤ (1+oracleCost)*p + fee

namespace TreeBill
variable {p q r z w v b a : ℕ}

theorem idle (p : ℕ) : TreeBill p p 0 0 := by simp [TreeBill]

theorem seq (x : TreeBill p q w a) (y : TreeBill q r v b) :
    TreeBill p r (w+v) (a+b) := by
  unfold TreeBill at *
  omega

theorem parallel (x : TreeBill p q w a) (y : TreeBill r z v b) :
    TreeBill (p+r) (q+z) (w+v) (a+b) := by
  unfold TreeBill at *
  rw [Nat.mul_add, Nat.mul_add (1+oracleCost) p]
  omega

theorem frame (x : TreeBill p q w a) (rest : ℕ) :
    TreeBill (p+rest) (q+rest) w a := by
  simpa only [Nat.add_zero] using x.parallel (idle rest)

theorem weighted (h : w + q ≤ p + b) : TreeBill p q w ((1+oracleCost)*b) := by
  unfold TreeBill
  rw [← Nat.mul_add]
  exact Splitter.Full.weighted h

theorem query (h : w + (1+oracleCost)*q ≤ (1+oracleCost)*(p+physSplitter.C)) :
    TreeBill p q w ((1+oracleCost)*physSplitter.C) := by
  rw [Nat.mul_add] at h
  exact h

theorem partition (h : w + (1+oracleCost)*q ≤
    (1+oracleCost)*(p+physSplitter.C+Probe.trimCost+15)+1) :
    TreeBill p q w ((1+oracleCost)*(physSplitter.C+Probe.trimCost+15)+1) := by
  rwa [TreeBill, ← Nat.add_assoc, ← Nat.mul_add, ← Nat.add_assoc, ← Nat.add_assoc]

theorem close {n : ℕ} (h : w + q ≤ physSplitter.scale*p + physSplitter.C*(1+n)) :
    TreeBill (physSplitter.scale*p) q w ((1+oracleCost)*(physSplitter.C*(1+n))) :=
  weighted h

theorem join {n : ℕ} (h : w + z ≤ physSplitter.scale*(p+q) + physSplitter.C*(1+n)) :
    TreeBill (physSplitter.scale*p + physSplitter.scale*q) z w
      ((1+oracleCost)*(physSplitter.C*(1+n))) := by
  rw [← Nat.mul_add]
  exact weighted h

/-- Both closeQuery and joinQuery have this form. For joinQuery, n
is the middle packet length and p is the sum of the two open reserves. -/
theorem thenQuery {n : ℕ} (h : w + (1+oracleCost)*q ≤
    (1+oracleCost)*(physSplitter.scale*p+physSplitter.C*(1+n)+physSplitter.C)+5) :
    TreeBill (physSplitter.scale*p) q w ((1+oracleCost)*(physSplitter.C*(1+n)+physSplitter.C)+5) := by
  rwa [TreeBill, ← Nat.add_assoc, ← Nat.mul_add, ← Nat.add_assoc]

theorem extend (h : w + C_pot_ins*q ≤ C_pot_ins*p + Splitter.extendCost) :
    TreeBill (physSplitter.scale*p) (physSplitter.scale*q) w
      ((1+oracleCost)*(K_del*Splitter.extendCost)) :=
  weighted (Splitter.Full.scaled h)

theorem delete (h : w + C_pot_del*q ≤ C_pot_del*p + C_del + 16) :
    TreeBill (physSplitter.scale*p) (physSplitter.scale*q) w
      ((1+oracleCost)*(K_split*(C_del+16))) := by
  apply weighted
  rw [Nat.add_assoc] at h
  have scaled := Nat.mul_le_mul_left K_split h
  have le := Nat.le_mul_of_pos_left w (show 0 < K_split by unfold K_split; omega)
  change w + K_del*K_split*q ≤ K_del*K_split*p + K_split*(C_del+16)
  unfold C_pot_del at scaled
  rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc K_split K_del,
    ← Nat.mul_assoc K_split K_del, Nat.mul_comm K_split K_del] at scaled
  exact (Nat.add_le_add_right le _).trans scaled

theorem joinTrees {l m : ℕ} (h : w + C_pot_join*z ≤ C_pot_join*(p+q) +
    C_join*(1+Nat.log 2 (min l m + 1))) :
    TreeBill (physSplitter.scale*p + physSplitter.scale*q) (physSplitter.scale*z) w
      ((1+oracleCost)*(C_join*(1+Nat.log 2 (min l m + 1)))) := by
  rw [← Nat.mul_add]
  exact weighted h

theorem splitAt {l m : ℕ} (h : w + C_pot_split*(q+z) ≤ C_pot_split*p +
    C_split*(1+Nat.log 2 (min l m + 1))) :
    TreeBill (physSplitter.scale*p) (physSplitter.scale*q + physSplitter.scale*z) w
      ((1+oracleCost)*(C_split*(1+Nat.log 2 (min l m + 1)))) := by
  rw [← Nat.mul_add]
  exact weighted h

/-- A list of operations may have entirely different fees, including
the logarithmic short-side terms of open tree splits and joins. -/
inductive Trace : ℕ → ℕ → List (ℕ × ℕ) → Prop
  | nil (p : ℕ) : Trace p p []
  | cons {p q r w b xs} (head : TreeBill p q w b) (tail : Trace q r xs) :
      Trace p r ((w,b)::xs)

theorem Trace.sum {xs : List (ℕ × ℕ)} (trace : Trace p q xs) :
    TreeBill p q (xs.map Prod.fst).sum (xs.map Prod.snd).sum := by
  induction trace with
  | nil => exact idle _
  | cons h _ ih => simpa only [List.map_cons,List.sum_cons] using h.seq ih

theorem Trace.bounded {xs : List (ℕ × ℕ)} (trace : Trace p q xs)
    (cap : ∀ x ∈ xs, x.2 ≤ b) : TreeBill p q (xs.map Prod.fst).sum (b * xs.length) := by
  have le : (xs.map Prod.snd).sum ≤ b * xs.length := by
    clear trace
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
      exact Nat.add_le_add (ih fun z m => cap z (List.mem_cons_of_mem _ m))
        (cap x List.mem_cons_self)
  exact (show _ ≤ _ from trace.sum).trans (Nat.add_le_add_left le _)

end TreeBill

end DCH.Unified.Merger.MergerCharges
