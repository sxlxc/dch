module

public import DCH.IntervalTree.BoundaryCount
public import DCH.IntervalTree.Rechunk
import Mathlib.Tactic

/-! Chunk geometry and endpoint multiplicities for an arbitrary locally
maintained partition of the reported chain, including deletion repairs. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Maintained
open Finset
open scoped Classical

def pieces (cs : List (List Point)) := ((labelChunks none cs).map EnvelopeChunk.asChunk).reverse

structure Partition (S : Finset Point) (h : ℕ) where
  chunks : List (List Point)
  sequence : chunks.flatten = UpperChain S
  packed : WellPacked h chunks

def Partition.seed (S : Finset Point) (h : ℕ) (pos : 0<h) : Partition S h :=
  ⟨packList h (UpperChain S),(packList_spec h pos _).1,(packList_spec h pos _).2⟩

def Partition.repair {S : Finset Point} {h : ℕ} (pos : 0<h) (s : Partition S h)
    (w : ChunkCursor Point) (located : w.old=s.chunks) (T : Finset Point) (fresh : List Point)
    (exposed : w.beforeRev.reverse.flatten ++ w.left ++ fresh ++ w.right ++ w.after.flatten = UpperChain T) : Partition T h :=
  ⟨w.repaired h fresh,(w.repair_flatten h pos fresh).trans exposed,w.well_repaired h pos (located ▸ s.packed) fresh⟩

theorem labeled {S h} (s : Partition S h) :
    (labelChunks none s.chunks).map EnvelopeChunk.lines = s.chunks ∧
    ∀ z ∈ labelChunks none s.chunks, CorrectChunk S z ∧ z.lines.length<2*h := by
  have spec := label_correct (S := S) [] s.chunks (by simpa using s.sequence.symm)
    (fun c hc => List.ne_nil_of_length_pos (s.packed c hc).1)
  refine ⟨spec.1,fun z hz => ⟨spec.2 _ hz,?_⟩⟩
  exact (s.packed _ (spec.1 ▸ List.mem_map_of_mem hz)).2.1

theorem valid {S h} (s : Partition S h) :
    (pieces s.chunks).Pairwise Before ∧ ∀ c ∈ pieces s.chunks,
      c.range.lo < c.range.hi ∧ c.lines.card < 2*h ∧
      ∀ x : ℝ, x ∈ c.range.points ↔ ∃ p ∈ c.lines, x ∈ Envelope.activity S p := by
  let out := labelChunks none s.chunks
  have packed := labeled s
  have widths : ∀ c ∈ out, c.lo ≤ c.hi := fun c hc => (packed.2 c hc).1.1.le
  have adj := label_adjacent none s.chunks (fun c hc => List.ne_nil_of_length_pos (s.packed c hc).1)
  have order := intervals_ordered _ widths adj
  constructor
  · change (out.map EnvelopeChunk.asChunk).reverse.Pairwise Before
    rw [List.pairwise_reverse,List.pairwise_map]
    apply order.imp_of_mem
    intro a b ha _ hab
    change b.hi ≤ min a.lo a.hi
    simpa [min_eq_left (widths a ha)] using hab
  · intro c hc
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hc)
    have valid := (packed.2 _ hz).1
    have sorted : min z.lo z.hi = z.lo := min_eq_left valid.1.le
    refine ⟨by simpa [EnvelopeChunk.asChunk,sorted] using valid.1,
      (List.toFinset_card_le _).trans_lt (packed.2 _ hz).2,?_⟩
    intro x
    simpa [EnvelopeChunk.asChunk,Range.points,sorted] using (valid.2 x).symm

theorem member_iff {S h} (s : Partition S h) (p : Point) :
    (∃ c ∈ pieces s.chunks, p ∈ c.lines) ↔ p ∈ UpperChain S := by
  have seq := (labeled s).1
  have flatten := (congrArg List.flatten seq).trans s.sequence
  rw [←flatten]
  simp [pieces,EnvelopeChunk.asChunk]

theorem endpoint {B h} (s : Partition B h) (c : Chunk) (member : c ∈ pieces s.chunks)
    (x : ℝ) (edge : endsAt c x) : IncidentKey B x := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
  have width := ((labeled s).2 z hz).1.1
  apply labeled_boundary (B := B) [] s.chunks (by simpa using s.sequence.symm)
    (fun c hc => List.ne_nil_of_length_pos (s.packed _ hc).1) x z hz
  simpa [endsAt,EnvelopeChunk.asChunk,min_eq_left width.le] using edge

theorem same_block_count {B h} (s : Partition B h) (x : ℝ) :
    boundaryCount (pieces s.chunks) x ≤ 2 := by
  have sub : ((pieces s.chunks).filter fun c => decide (endsAt c x)).Sublist
      ((pieces s.chunks).filter fun c => decide (hits c x)) :=
    by
      generalize pieces s.chunks = xs
      induction xs with
      | nil => simp
      | cons c cs ih =>
        by_cases edge : endsAt c x
        · simp [edge,ends_hit edge,ih]
        · by_cases hit : hits c x
          · simpa [edge,hit] using List.Sublist.cons c ih
          · simpa [edge,hit] using ih
  exact sub.length_le.trans (at_most_two _ (valid s).1
    (fun c hc => ((valid s).2 c hc).1) x)

theorem boundary_implies_pair {B h} (s : Partition B h) (x : ℝ)
    (nonzero : boundaryCount (pieces s.chunks) x ≠ 0) : IncidentKey B x := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos (Nat.pos_of_ne_zero nonzero))
  obtain ⟨mem,edge⟩ := List.mem_filter.mp hc
  exact endpoint s c mem x (@of_decide_eq_true (endsAt c x) (Classical.propDecidable _) edge)

theorem across_blocks_count (blocks : Finset (Finset Point)) {h : ℕ} (part : ∀ B, Partition B h) (x : ℝ)
    (separate : PairSeparated (↑(blocks.biUnion id) : Set Point))
    (partition : (↑blocks : Set (Finset Point)).Pairwise Disjoint) :
    ∑ B ∈ blocks, boundaryCount (pieces (part B).chunks) x ≤ 2 := by
  by_cases empty : ∀ B ∈ blocks, boundaryCount (pieces (part B).chunks) x = 0
  · rw [Finset.sum_eq_zero empty]; decide
  · push Not at empty
    obtain ⟨B,hB,nonzero⟩ := empty
    have subset (C : Finset Point) (hc : C ∈ blocks) :
        (↑C : Set Point) ⊆ blocks.biUnion id := fun _ hq => Finset.mem_biUnion.mpr ⟨C,hc,hq⟩
    have eq : ∑ C ∈ blocks, boundaryCount (pieces (part C).chunks) x = boundaryCount (pieces (part B).chunks) x := by
      apply Finset.sum_eq_single B
      · intro C hc ne
        by_contra non
        exact shared_key_block separate (subset C hc) (subset B hB) (partition hc hB ne) x
          (boundary_implies_pair (part C) x non) (boundary_implies_pair (part B) x nonzero)
      · simp [hB]
    rw [eq]; exact same_block_count (part B) x

theorem low_population (blocks : Finset (Finset Point)) {h : ℕ} (part : ∀ B, Partition B h) (keys : Finset ℝ)
    (sub : Finset Point → List Chunk)
    (old : ∀ B ∈ blocks, (sub B).Sublist (pieces (part B).chunks))
    (charge : ∀ B ∈ blocks, ∀ c ∈ sub B, ∃ x ∈ keys, endsAt c x)
    (separate : PairSeparated (↑(blocks.biUnion id) : Set Point))
    (partition : (↑blocks : Set (Finset Point)).Pairwise Disjoint) :
    ∑ B ∈ blocks, ((sub B).map (fun c => c.lines.card)).sum ≤ 2*keys.card*(2*h) := by
  have bound (B : Finset Point) (hb : B ∈ blocks) :
      ((sub B).map (fun c => c.lines.card)).sum ≤ (sub B).length*(2*h) := by
    have le := List.sum_le_sum (l := sub B) (f := fun c => c.lines.card) (g := fun _ => 2*h)
      (fun c hc => (((valid (part B)).2 c ((old B hb).mem hc)).2.1).le)
    simpa using le
  have allCount (x : ℝ) : ∑ B ∈ blocks, boundaryCount (sub B) x ≤ 2 :=
    (Finset.sum_le_sum (fun B hb => ((old B hb).filter (fun c => decide (endsAt c x))).length_le)).trans
      (across_blocks_count blocks part x separate partition)
  have nr := Finset.sum_le_sum (s := blocks) (fun B hb => chunk_ends_count (sub B) keys (charge B hb))
  rw [Finset.sum_comm] at nr
  have cap := Finset.sum_le_sum (s := keys) (fun x _ => allCount x)
  simp only [Finset.sum_const,Nat.nsmul_eq_mul] at cap
  have weighted := Finset.sum_le_sum bound
  rw [←Finset.sum_mul] at weighted
  exact weighted.trans (Nat.mul_le_mul_right _ (nr.trans (by simpa [Nat.mul_comm] using cap)))

end DCH.IntervalTree.Maintained
