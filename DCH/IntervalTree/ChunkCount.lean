module

public import DCH.IntervalTree.ChunkLifetime
public import DCH.Kinetic.Promote
import Mathlib.Tactic

/-! Chapter 3.6.4 chunk-birth count. Each carry initiates at most one
more lifetime than the number of roots it consumes. The smaller-sole-
chunk exception is therefore charged only linearly often. -/

@[expose] public section
namespace DCH.IntervalTree
open Kinetic

theorem birth_count {α : Type} (g : ℕ) (hg : 2 ≤ g) (join : List α → α) (x : α) (bs : Buckets α) :
    (births g join x bs).length + (push g join x bs).flatten.length ≤ bs.flatten.length + 2 := by
  induction bs generalizing x with
  | nil => simp [births,push]
  | cons b bs ih =>
    have smaller := ih (join (x::b))
    by_cases fit : b.length+1 < g
    · simp [births,push,fit]; omega
    · simp only [births,push,fit,ite_false,List.length_cons,List.flatten_cons,List.length_append,
        List.nil_append]
      omega

theorem history_count {α : Type} (g : ℕ) (hg : 2 ≤ g) (join : List α → α) (leaf : ℕ → α) (N : ℕ) :
    (history g join leaf N).length + (buildBuckets g join leaf N).flatten.length ≤ 2*N := by
  induction N with
  | zero => simp [history,buildBuckets]
  | succ n ih =>
    have step := birth_count g hg join (leaf n) (buildBuckets g join leaf n)
    simp only [history,buildBuckets,List.length_append,Nat.mul_add]; omega

structure Lifetime (h : ℕ) where
  live : Finset Point
  chunks : List (List Point)
  born : ℕ
  deletions : ℕ
  run : ChunkRun h live chunks born deletions

/-- Sum over the block lifetimes actually initiated by the logarithmic
method. Each lifetime carries its complete chunk-edit history, including
deletions after which the block becomes empty. -/
theorem historical_chunk_count {α : Type} (g : ℕ) (hg : 2 ≤ g)
    (weight : α → ℕ) (join : List α → α) (merge : ∀ xs, weight (join xs) = (xs.map weight).sum)
    (leaf : ℕ → α) (unit : ∀ j, weight (leaf j) = 1) (N h : ℕ) (pos : 0 < h)
    (height : Nat.log g N + 1 ≤ h)
    (trace : Fin (history g join leaf N).length → Lifetime h)
    (coverage : ∀ i, (trace i).live.card + (trace i).deletions ≤ weight ((history g join leaf N).get i))
    (deletes : (∑ i, (trace i).deletions) ≤ N) :
    (∑ i, (trace i).born) ≤ 10*N := by
  let H := history g join leaf N
  have charge (i : Fin H.length) : (trace i).born*h ≤ weight (H.get i)+h+7*(trace i).deletions*h := by
    have proof := (trace i).run.birth_budget pos
    have fits := coverage i
    change (trace i).live.card + (trace i).deletions ≤ weight (H.get i) at fits
    omega
  have sum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => charge i)
  have wh : (∑ i : Fin H.length, weight (H.get i)) = (H.map weight).sum := by
    rw [←List.sum_ofFn]
    exact congrArg List.sum (List.map_ofFn.symm.trans (congrArg (List.map weight) (List.ofFn_get H)))
  have mass : (H.map weight).sum ≤ N*h := by
    rw [show (H.map weight).sum = _ from history_sum g weight join leaf N]
    exact (build_credit _ hg weight join merge leaf unit N).trans (Nat.mul_le_mul_left N height)
  have count := history_count g hg join leaf N
  change H.length + _ ≤ 2*N at count
  have nh := Nat.mul_le_mul_right h (show H.length ≤ 2*N by omega)
  have dh := Nat.mul_le_mul_right h deletes
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,
    ←Finset.sum_mul,←Finset.mul_sum,wh] at sum
  apply Nat.le_of_mul_le_mul_right _ pos
  nlinarith [Nat.mul_assoc 7 (∑ i, (trace i).deletions) h]

end DCH.IntervalTree
