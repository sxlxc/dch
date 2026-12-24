module

public import DCH.IntervalTree.ChunkPacking
public import DCH.IntervalTree.OrderedInsert
import Mathlib.Tactic

/-! Reference construction from block snapshots. All secondary owners are
computed from actual chunk endpoints by canonical search in the materialized
B-tree. Query correctness needs no externally supplied coverage proof. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Snapshot
open Envelope Set BTree
open scoped Classical

theorem chunk_member_iff (S : Finset Point) (h : ℕ) (pos : 0 < h) (p : Point) :
    (∃ c ∈ blockChunks S h, p ∈ c.lines) ↔ p ∈ UpperChain S := by
  let out := labelChunks none (((UpperChain S).foldl (Chunks.push h) Chunks.empty).finish)
  have eq : (out.map EnvelopeChunk.lines).flatten = UpperChain S := (packed_envelope S h pos).1
  rw [← eq]
  change (∃ c ∈ (out.map EnvelopeChunk.asChunk).reverse, p ∈ c.lines) ↔ _
  simp only [List.mem_reverse,List.mem_map,List.mem_flatten]
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,hp⟩
    exact ⟨z.lines,⟨z,hz,rfl⟩,List.mem_toFinset.mp hp⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,hp⟩
    exact ⟨z.asChunk,⟨z,hz,rfl⟩,List.mem_toFinset.mpr hp⟩

def endpoint (x : EReal) : List ℝ := if x = ⊥ ∨ x = ⊤ then [] else [x.toReal]

def addresses (blocks : Finset (Finset Point)) (h : ℕ) : List ℝ :=
  blocks.toList.flatMap fun S => (blockChunks S h).flatMap fun c => endpoint c.range.lo ++ endpoint c.range.hi

def tree {g} (hg : 2 ≤ g) (blocks : Finset (Finset Point)) (h : ℕ) : Root ℝ g :=
  (runKeys hg (addresses blocks h)).1

/-- Bucket contents at a freshly built epoch when all placements are
canonical. Subsequent lazy moves are covered by the separate owner invariant. -/
def bucket (t : Layout NodeName) (blocks : Finset (Finset Point)) (h : ℕ) (u : NodeName) : Finset Point :=
  blocks.biUnion fun S => ((blockChunks S h).filter
    (fun c => (t.canonical c.range).ret == some u)).toFinset.biUnion Chunk.lines

theorem bucket_mem (t : Layout NodeName) (blocks : Finset (Finset Point)) (h : ℕ) (u : NodeName) (p : Point) :
    p ∈ bucket t blocks h u ↔ ∃ S ∈ blocks, ∃ c ∈ blockChunks S h,
      (t.canonical c.range).ret = some u ∧ p ∈ c.lines := by
  simp [bucket,and_assoc]

def index {g} (hg : 2 ≤ g) (blocks : Finset (Finset Point)) (h : ℕ) : Index :=
  let t := (tree hg blocks h).layout hg
  t.materialize (bucket t blocks h)

theorem Root.home {g} (hg : 2 ≤ g) (t : Root ℝ g) (R : Range) :
    ∃ u, ((t.layout hg).canonical R).ret = some u := by
  cases t with
  | empty | one | node => exact Layout.rooted_canonical _ _ _

theorem index_correct {g} (hg : 2 ≤ g) (blocks : Finset (Finset Point)) (h : ℕ) (pos : 0 < h) :
    let S := blocks.biUnion id
    (index hg blocks h).Ordered S univ ∧ (S.Nonempty → (index hg blocks h).Covers S ∅ univ) := by
  let t := tree hg blocks h
  let T := t.layout hg
  let buckets := bucket T blocks h
  have live : ∀ u, buckets u ⊆ blocks.biUnion id := by
    intro u p hp
    obtain ⟨B,hB,c,hc,_,mem⟩ := (bucket_mem ..).mp hp
    exact Finset.mem_biUnion.mpr ⟨B,hB,upperVertices_subset _ (mem_upperChain.mp
      ((chunk_member_iff B h pos p).mp ⟨c,hc,mem⟩))⟩
  refine ⟨t.ordered_layout hg buckets _ live (runKeys_correct hg _).2.1,?_⟩
  intro hn
  apply covers_blocks hn rfl
  intro B hB hne x
  obtain ⟨r⟩ := Kinetic.rightAnswer_exists B hne x
  obtain ⟨c,hc,member⟩ := (chunk_member_iff B h pos r.line).mpr (mem_upperChain.mpr (r.rightActive.vertex r.stored))
  have cover := (blockChunks_valid B h pos).2 c hc
  have inside : x ∈ c.range.points := (cover.2.2 x).mpr ⟨r.line,member,r.active⟩
  obtain ⟨u,home⟩ := Root.home hg t c.range
  obtain ⟨D,address,span⟩ := Layout.canonical_span c.range T (Set.subset_univ _) home
  have mem : r.line ∈ buckets u := (bucket_mem ..).mpr ⟨B,hB,c,hc,home,member⟩
  exact ⟨r.line,r.stored,r.active,c.range.points,inside,T.placed_of_slot buckets address mem span⟩

end DCH.IntervalTree.Snapshot
