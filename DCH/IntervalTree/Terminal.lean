module

public import DCH.IntervalTree.Saturation
public import DCH.IntervalTree.SnapshotQuery
import Mathlib.Tactic

/-! A terminal slot has at most two canonical chunks per block. Finite
chunk endpoints are installed as B-tree keys. Every such endpoint below
one terminal is its unique key. A doubly unbounded chunk meets that key
as well, including at the empty-tree root. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree
open BTree Snapshot Finset Set
open scoped Classical

private theorem terminal_record {g h} (t : Tree ℝ g h) (u : NodeName) (low : u.1 = 0)
    (ks : List ℝ) (rec : (u,ks) ∈ records t) (x : ℝ) (mem : x ∈ ks) : x = u.2 := by
  induction h with
  | zero =>
    obtain eq := List.mem_singleton.mp rec
    cases eq
    exact List.mem_singleton.mp mem
  | succ h ih =>
    rcases List.mem_cons.mp rec with eq|hr
    · have e := congrArg (fun p : NodeName × List ℝ => p.1.1) eq
      change u.1 = h+1 at e
      omega
    · obtain ⟨c,_,hm⟩ := List.mem_flatMap.mp hr
      exact ih c hm

private theorem root_terminal_record {g} (t : Root ℝ g) (u : NodeName) (low : u.1 = 0)
    (ks : List ℝ) (rec : (u,ks) ∈ t.records) (x : ℝ) (mem : x ∈ ks) : x = u.2 := by
  cases t with
  | empty => obtain eq := List.mem_singleton.mp rec; cases eq; contradiction
  | one z => obtain eq := List.mem_singleton.mp rec; cases eq; simpa using mem
  | node cs deg =>
    rename_i h
    rcases List.mem_cons.mp rec with eq|hr
    · have e := congrArg (fun p : NodeName × List ℝ => p.1.1) eq
      change u.1 = h+1 at e
      omega
    · obtain ⟨c,_,hm⟩ := List.mem_flatMap.mp hr
      exact terminal_record c u low ks hm x mem

theorem terminal_hit {g} (hg : 2 ≤ g) (t : Root ℝ g) (ord : t.keys.Pairwise (· < ·))
    (c : Chunk) (u : NodeName) (terminal : u.1 = 0)
    (selected : ((t.layout hg).canonical c.range).ret = some u) (wide : c.range.lo < c.range.hi)
    (installed : ∀ x, endsAt c x → x ∈ t.keys) : hits c u.2 := by
  by_cases finite : ∃ x, endsAt c x
  · obtain ⟨x,hx⟩ := finite
    obtain ⟨ks,rec,hm⟩ := t.home_key hg ord _ x (ends_hit hx) (installed x hx) u selected
    exact root_terminal_record t u terminal ks rec x hm ▸ ends_hit hx
  · have left : c.range.lo = ⊥ := by
      by_contra ne
      exact finite ⟨_,Or.inl (EReal.coe_toReal (ne_top_of_lt wide) ne).symm⟩
    have right : c.range.hi = ⊤ := by
      by_contra ne
      exact finite ⟨_,Or.inr (EReal.coe_toReal ne (ne_bot_of_gt wide)).symm⟩
    exact ⟨left ▸ bot_le,right ▸ le_top⟩

/-- Uniform historical capacity of a secondary at any node of an endpoint
B-tree. The bound applies to lazy ownership after cleanup as well as to
a freshly canonicalized snapshot. -/
theorem all_secondary_capacity {g} (hg : 2 ≤ g) (t : Root ℝ g) (ord : t.keys.Pairwise (· < ·))
    (bs : Finset (Finset Point)) (h : ℕ) (pos : 0 < h) (u : NodeName)
    (installed : ∀ B ∈ bs, ∀ c ∈ blockChunks B h, ∀ x, endsAt c x → x ∈ t.keys)
    (S : Finset Point) (actual canonical : Owners NodeName)
    (origin : ∀ p ∈ settled S actual canonical u, ∃ B ∈ bs, ∃ c ∈ assigned hg t B h u, p ∈ c.lines)
    (half : (occupants S actual u).card ≤ 2*(settled S actual canonical u).card)
    (count : ℕ) (history : count ≤ 2*(occupants S actual u).card) :
    count ≤ 8*bs.card*(2*g)*(2*h) := by
  by_cases higher : 0 < u.1
  · exact actual_secondary_capacity hg t ord bs h pos u higher S actual canonical origin half count history
  suffices cap : count ≤ 8*bs.card*({u.2} : Finset ℝ).card*(2*h) by
    apply cap.trans
    apply Nat.mul_le_mul_right
    apply Nat.mul_le_mul_left
    simp; omega
  apply secondary_size bs (fun B => assigned hg t B h u) {u.2} (2*h) S actual canonical u
    (fun B _ => (blockChunks_valid B h pos).1.filter _) _ _ _ origin half count history
  · intro B _ c hc
    exact ((blockChunks_valid B h pos).2 c (List.mem_filter.mp hc).1).1
  · intro B hb c hc
    obtain ⟨mem,sel⟩ := List.mem_filter.mp hc
    refine ⟨u.2,by simp,terminal_hit hg t ord c u (by omega) (beq_iff_eq.mp sel) ?_ (installed B hb c mem)⟩
    exact ((blockChunks_valid B h pos).2 c mem).1
  · intro B _ c hc
    exact ((blockChunks_valid B h pos).2 c (List.mem_filter.mp hc).1).2.1.le

end DCH.IntervalTree
