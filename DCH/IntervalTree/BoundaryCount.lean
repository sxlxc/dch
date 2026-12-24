module

public import DCH.IntervalTree.FiniteBoundaries
import Mathlib.Tactic

/-! Count low-subtree canonical chunks by *finite endpoint* rather
than by interior coverage: other blocks crossing the same coordinate
without having an endpoint there contribute no charge. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open Finset
open scoped Classical

def endsAt (c : Chunk) (x : ℝ) := c.range.lo = x ∨ c.range.hi = x

def boundaryCount (cs : List Chunk) (x : ℝ) :=
  (cs.filter fun c => decide (endsAt c x)).length

theorem ends_hit {c : Chunk} {x : ℝ} (e : endsAt c x) : hits c x := by
  obtain left|right := e
  · exact ⟨left.le,left ▸ c.range.sorted⟩
  · exact ⟨right ▸ c.range.sorted,right.ge⟩

theorem same_block_count (B : Finset Point) (h : ℕ) (pos : 0 < h) (x : ℝ) :
    boundaryCount (blockChunks B h) x ≤ 2 := by
  have sub : ((blockChunks B h).filter fun c => decide (endsAt c x)).Sublist
      ((blockChunks B h).filter fun c => decide (hits c x)) :=
    by
      generalize blockChunks B h = xs
      induction xs with
      | nil => simp
      | cons c cs ih =>
        by_cases edge : endsAt c x
        · simp [edge,ends_hit edge,ih]
        · by_cases hit : hits c x
          · simpa [edge,hit] using List.Sublist.cons c ih
          · simpa [edge,hit] using ih
  exact sub.length_le.trans (at_most_two _ (blockChunks_valid B h pos).1
    (fun c hc => ((blockChunks_valid B h pos).2 c hc).1) x)

theorem boundary_implies_pair (B : Finset Point) (h : ℕ) (pos : 0 < h) (x : ℝ)
    (nonzero : boundaryCount (blockChunks B h) x ≠ 0) : IncidentKey B x := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero nonzero))
  obtain ⟨mem,edge⟩ := List.mem_filter.mp hc
  exact block_endpoint B h pos c mem x (@of_decide_eq_true (endsAt c x) (Classical.propDecidable _) edge)

theorem across_blocks_count (blocks : Finset (Finset Point)) (h : ℕ) (pos : 0 < h) (x : ℝ)
    (separate : PairSeparated (↑(blocks.biUnion id) : Set Point))
    (partition : (↑blocks : Set (Finset Point)).Pairwise Disjoint) :
    ∑ B ∈ blocks, boundaryCount (blockChunks B h) x ≤ 2 := by
  by_cases empty : ∀ B ∈ blocks, boundaryCount (blockChunks B h) x = 0
  · rw [Finset.sum_eq_zero empty]; decide
  · push Not at empty
    obtain ⟨B,hB,nonzero⟩ := empty
    have subset (C : Finset Point) (hc : C ∈ blocks) :
        (↑C : Set Point) ⊆ blocks.biUnion id := fun _ hq => Finset.mem_biUnion.mpr ⟨C,hc,hq⟩
    have eq : ∑ C ∈ blocks, boundaryCount (blockChunks C h) x = boundaryCount (blockChunks B h) x := by
      apply Finset.sum_eq_single B
      · intro C hc ne
        by_contra non
        exact shared_key_block separate (subset C hc) (subset B hB) (partition hc hB ne) x
          (boundary_implies_pair C h pos x non) (boundary_implies_pair B h pos x nonzero)
      · simp [hB]
    rw [eq]; exact same_block_count B h pos x

theorem chunk_ends_count (cs : List Chunk) (keys : Finset ℝ)
    (within : ∀ c ∈ cs, ∃ k ∈ keys, endsAt c k) :
    cs.length ≤ ∑ k ∈ keys, boundaryCount cs k := by
  induction cs with
  | nil => simp [boundaryCount]
  | cons c cs ih =>
    have tail := ih (fun z hz => within z (List.mem_cons_of_mem _ hz))
    obtain ⟨k,hk,he⟩ := within c List.mem_cons_self
    have contributes := Finset.single_le_sum (f := fun x => if endsAt c x then 1 else 0)
      (fun i (_ : i ∈ keys) => Nat.zero_le _) hk
    have eq (i : ℝ) : boundaryCount (c::cs) i = boundaryCount cs i + (if endsAt c i then 1 else 0) := by
      by_cases yes : endsAt c i <;> simp [boundaryCount,yes]
    simp only [eq,Finset.sum_add_distrib,List.length_cons]
    simp only [he,ite_true] at contributes
    omega

theorem low_population (blocks : Finset (Finset Point)) (h : ℕ) (pos : 0 < h) (keys : Finset ℝ)
    (sub : Finset Point → List Chunk)
    (old : ∀ B ∈ blocks, (sub B).Sublist (blockChunks B h))
    (charge : ∀ B ∈ blocks, ∀ c ∈ sub B, ∃ x ∈ keys, endsAt c x)
    (separate : PairSeparated (↑(blocks.biUnion id) : Set Point))
    (partition : (↑blocks : Set (Finset Point)).Pairwise Disjoint) :
    ∑ B ∈ blocks, ((sub B).map (fun c => c.lines.card)).sum ≤ 2*keys.card*(2*h) := by
  have bound (B : Finset Point) (hb : B ∈ blocks) :
      ((sub B).map (fun c => c.lines.card)).sum ≤ (sub B).length*(2*h) := by
    have le := List.sum_le_sum (l := sub B) (f := fun c => c.lines.card) (g := fun _ => 2*h)
      (fun c hc => (((blockChunks_valid B h pos).2 c ((old B hb).mem hc)).2.1).le)
    simpa using le
  have allCount (x : ℝ) : ∑ B ∈ blocks, boundaryCount (sub B) x ≤ 2 :=
    (Finset.sum_le_sum (fun B hb => ((old B hb).filter (fun c => decide (endsAt c x))).length_le)).trans
      (across_blocks_count blocks h pos x separate partition)
  have nr := Finset.sum_le_sum (s := blocks) (fun B hb => chunk_ends_count (sub B) keys (charge B hb))
  rw [Finset.sum_comm] at nr
  have cap := Finset.sum_le_sum (s := keys) (fun x _ => allCount x)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at cap
  have weighted := Finset.sum_le_sum bound
  rw [←Finset.sum_mul] at weighted
  exact weighted.trans (Nat.mul_le_mul_right _ (nr.trans (by simpa [Nat.mul_comm] using cap)))

end DCH.IntervalTree
