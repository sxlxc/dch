module

public import DCH.IntervalTree.Chunks
import Mathlib.Tactic

/-! Bounding the canonical and physical populations of an interval-tree
node (§3.6.2). A separator can belong to at most two positive-width
chunks of a single block, even when it is their shared boundary. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Finset
open scoped Classical

structure Chunk where
  range : Range
  lines : Finset Point

def Before (a b : Chunk) : Prop := a.range.hi ≤ b.range.lo

def hits (a : Chunk) (x : ℝ) : Prop := x ∈ a.range.points

/-- Touches count on both sides of a shared boundary. The proof does not
assume distinct numerical separator keys across different blocks. -/
theorem at_most_two (xs : List Chunk) (ordered : xs.Pairwise Before)
    (wide : ∀ a ∈ xs, a.range.lo < a.range.hi) (x : ℝ) :
    (xs.filter (fun c => decide (hits c x))).length ≤ 2 := by
  have atMost (cs : List Chunk) (ord : cs.Pairwise Before)
      (hit : ∀ c ∈ cs, hits c x) (pos : ∀ c ∈ cs, c.range.lo < c.range.hi) : cs.length ≤ 2 := by
    match cs with
    | [] | [_] | [_,_] => simp
    | a::b::c::cs =>
      have ab := (List.pairwise_cons.mp ord).1 b (by simp)
      have bc := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 c (by simp)
      exact ((pos b (by simp)).not_ge ((bc.trans (hit c (by simp)).1).trans ((hit a (by simp)).2.trans ab))).elim
  exact atMost _ (ordered.filter _) (fun _ hm => of_decide_eq_true (List.mem_filter.mp hm).2)
    (fun c hm => wide c (List.mem_filter.mp hm).1)

/-- Per block, all home chunks at one internal node meet one of its
routing separators. Taking a union gives at most twice the degree. -/
theorem block_chunk_count (xs : List Chunk) (ordered : xs.Pairwise Before)
    (wide : ∀ a ∈ xs, a.range.lo < a.range.hi) (keys : Finset ℝ)
    (crosses : ∀ c ∈ xs, ∃ k ∈ keys, hits c k) : xs.length ≤ 2*keys.card := by
  classical
  have count (cs : List Chunk) (sub : cs.Sublist xs) :
      cs.length ≤ ∑ k ∈ keys, (cs.filter fun c => decide (hits c k)).length := by
    induction cs with
    | nil => simp
    | cons c cs ih =>
      have htail := ih ((List.sublist_cons_self ..).trans sub)
      obtain ⟨k,hk,hc⟩ := crosses c (sub.mem List.mem_cons_self)
      have atleast := single_le_sum (fun (y : ℝ) (_ : y ∈ keys) => Nat.zero_le
        (if hits c y then 1 else 0)) hk
      have filterlen (x : ℝ) : ((c::cs).filter (fun a => decide (hits a x))).length =
          (cs.filter (fun a => decide (hits a x))).length + (if hits c x then 1 else 0) := by
        by_cases yes : hits c x <;> simp [yes]
      simp only [filterlen,sum_add_distrib,List.length_cons]
      simp only [hc,ite_true] at atleast
      omega
  have total := count xs (List.Sublist.refl _)
  have cap := Finset.sum_le_sum (s := keys) (fun k (_ : k ∈ keys) => at_most_two xs ordered wide k)
  simpa [Nat.mul_comm] using total.trans cap

/-- The span of an internal B-tree node separates its home chunks. The
capacity calculation includes lazy or superfluous lines and a factor of
two for the local secondary structure's insertion history. -/
theorem secondary_size {ν ι : Type*} [DecidableEq ν] (blocks : Finset ι)
    (chunks : ι → List Chunk) (keys : Finset ℝ) (h : ℕ) (S : Finset Point)
    (actual canonical : Owners ν) (u : ν)
    (ordered : ∀ i ∈ blocks, (chunks i).Pairwise Before)
    (wide : ∀ i ∈ blocks, ∀ c ∈ chunks i, c.range.lo < c.range.hi)
    (cut : ∀ i ∈ blocks, ∀ c ∈ chunks i, ∃ k ∈ keys, hits c k)
    (small : ∀ i ∈ blocks, ∀ c ∈ chunks i, c.lines.card ≤ h)
    (origin : ∀ p ∈ settled S actual canonical u, ∃ i ∈ blocks, ∃ c ∈ chunks i, p ∈ c.lines)
    (density : (occupants S actual u).card ≤ 2*(settled S actual canonical u).card)
    (history : ℕ) (retained : history ≤ 2*(occupants S actual u).card) :
    history ≤ 8*blocks.card*keys.card*h := by
  classical
  let members (xs : List Chunk) := (xs.map Chunk.lines).foldr (· ∪ ·) ∅
  have has {p : Point} {c : Chunk} {xs : List Chunk} (hc : c ∈ xs) (hp : p ∈ c.lines) : p ∈ members xs := by
    induction xs with
    | nil => simp at hc
    | cons a tail ih =>
      rcases List.mem_cons.mp hc with rfl | m
      · exact mem_union_left _ hp
      · exact mem_union_right _ (ih m)
  have card (xs : List Chunk) (sm : ∀ c ∈ xs, c.lines.card ≤ h) :
      (members xs).card ≤ xs.length*h := by
    induction xs with
    | nil => simp [members]
    | cons a xs ih =>
      change (a.lines ∪ members xs).card ≤ (xs.length+1)*h
      exact (card_union_le ..).trans (by
        rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
        exact Nat.add_le_add (ih (fun c hc => sm c (by simp [hc]))) (sm a (by simp)))
  have sub : settled S actual canonical u ⊆ blocks.biUnion (fun i => members (chunks i)) := by
    intro p hp; obtain ⟨i,hi,c,hc,hp⟩ := origin p hp
    exact mem_biUnion.mpr ⟨i,hi,has hc hp⟩
  have hi (i : ι) (hi : i ∈ blocks) : (members (chunks i)).card ≤ (2*keys.card)*h :=
    (card _ (small i hi)).trans (Nat.mul_le_mul_right _ (block_chunk_count _ (ordered i hi) (wide i hi) _ (cut i hi)))
  have bound := (card_le_card sub).trans ((card_biUnion_le ..).trans (sum_le_sum hi))
  simp only [sum_const,smul_eq_mul] at bound
  nlinarith

end DCH.IntervalTree
