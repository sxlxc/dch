module

public import DCH.IntervalTree.CachedPacking
public import DCH.IntervalTree.EpochCapacity
import Mathlib.Tactic

/-! The actual separator population of the cached sentinel tree bounds
every bucket installed at a fresh epoch. This uses the two-per-separator
chunk packing lemma on the cuts found by the physical home lookup. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels
open BTree Set
open scoped Classical

theorem ends_installed {g : ℕ} (hg : 2≤g) (xs : List ℝ) (c : Chunk)
    (installed : ∀ x, endsAt c x → x ∈ xs) :
    encode c.range.lo ∈ (tree g xs).ret.keys ∧ encode c.range.hi ∈ (tree g xs).ret.keys := by
  have key (a : EReal) (endpoint : a = c.range.lo ∨ a = c.range.hi) : encode a ∈ (tree g xs).ret.keys := by
    apply ((tree_keys hg xs).2 a).mpr
    induction a with
    | bot => simp
    | top => simp
    | coe x => exact Or.inr (Or.inr ⟨x,installed x (endpoint.imp Eq.symm Eq.symm),rfl⟩)
  exact ⟨key _ (Or.inl rfl),key _ (Or.inr rfl)⟩

theorem recorded_address (bs : Finset (Finset Point)) (h : ℕ) {B : Finset Point} (hb : B ∈ bs)
    {c : Chunk} (hc : c ∈ blockChunks B h) (x : ℝ) (e : endsAt c x) : x ∈ Snapshot.addresses bs h := by
  refine List.mem_flatMap.mpr ⟨B,Finset.mem_toList.mpr hb,List.mem_flatMap.mpr ⟨c,hc,?_⟩⟩
  rcases e with eq|eq <;> simp [eq,Snapshot.endpoint]

/-- A uniform set of fewer than 2g separating coordinates witnesses every
positive-width interval assigned to this one physical node. -/
theorem separating_cuts {g : ℕ} (hg : 2≤g) (xs : List ℝ) (u : NodeName) :
    let t := (tree g xs).ret
    ∃ cuts : Finset ℝ, cuts.card ≤ 2*g ∧ ∀ I : Range, I.lo < I.hi →
      encode I.lo ∈ t.keys → encode I.hi ∈ t.keys →
      ((decoded t.layout).canonical I).ret = some u → ∃ k ∈ cuts, k ∈ I.points := by
  let t := (tree g xs).ret
  have ok : t.Valid g := (tree_keys hg xs).1
  have bounds : ∀ x ∈ t.keys, x ∈ Icc (-1) 1 := tree_bounded hg xs
  have inside := tree_inside hg xs
  change Inside t.layout at inside
  change ∃ cuts : Finset ℝ, cuts.card ≤ 2*g ∧ ∀ I : Range, I.lo < I.hi →
    encode I.lo ∈ t.keys → encode I.hi ∈ t.keys →
    ((decoded t.layout).canonical I).ret = some u → ∃ k ∈ cuts, k ∈ I.points
  generalize eq : t = s at ok bounds inside ⊢
  cases s with
  | empty => exact ⟨∅,Nat.zero_le _,fun _ _ impossible => (List.not_mem_nil impossible).elim⟩
  | live d s =>
    change Inside (Cached.route d s).layout at inside
    let rs := Cached.records d s
    have unique : (rs.map Prod.fst).Nodup := by rw [Cached.records_names]; exact Cached.route_unique s ok
    have find (I : Range) (ab : I.lo < I.hi) (lf : encode I.lo ∈ Cached.keys d s)
        (rt : encode I.hi ∈ Cached.keys d s)
        (home : ((decoded (Cached.route d s).layout).canonical I).ret = some u) :
        ∃ ks : Finset ℝ, (u,ks) ∈ rs ∧ ∃ k ∈ ks, encode I.lo ≤ k ∧ k ≤ encode I.hi := by
      have actual := (Cached.locate_correct s ok (encode I.lo) (encode I.hi) (strict ab).le lf rt).1
      change ((Cached.route d s).layout.canonical (encodeRange I)).ret = _ at actual
      rw [←canonical _ inside I,home] at actual
      obtain ⟨ks,node,hit⟩ := Cached.owner_cut s ok _ _ (strict ab) lf rt
      exact ⟨ks,Option.some.inj actual ▸ node,hit⟩
    by_cases found : ∃ ks : Finset ℝ, (u,ks) ∈ rs
    · obtain ⟨ks,rec⟩ := found
      obtain ⟨size,finiteKeys⟩ := Cached.record_size hg s ok bounds u ks rec
      refine ⟨ks.image decode,Finset.card_image_le.trans size.le,?_⟩
      intro I ab lf rt home
      obtain ⟨ls,rec',k,hk,a,b⟩ := find I ab lf rt home
      have same := unique_fields rs unique rec' rec
      have kstored : k ∈ ks := same ▸ hk
      refine ⟨decode k,Finset.mem_image_of_mem _ kstored,?_⟩
      rw [←range_correct I (decode k),finite_decode (finiteKeys k kstored)]
      exact ⟨EReal.coe_le_coe_iff.mpr a,EReal.coe_le_coe_iff.mpr b⟩
    · exact ⟨∅,Nat.zero_le _,fun I ab lf rt home => by
        obtain ⟨ks,rec,_⟩ := find I ab lf rt home; exact (found ⟨ks,rec⟩).elim⟩

theorem bucket_count {g : ℕ} (hg : 2≤g) (bs : Finset (Finset Point)) (h : ℕ) (pos : 0<h)
    (xs : List ℝ) (installed : ∀ B ∈ bs, ∀ c ∈ blockChunks B h, ∀ x, endsAt c x → x ∈ xs)
    (u : NodeName) :
    let l := decoded (tree g xs).ret.layout
    (Snapshot.bucket l bs h u).card ≤ bs.card*(2*(2*g)*(2*h)) := by
  let l := decoded (tree g xs).ret.layout
  obtain ⟨cuts,size,hit⟩ := separating_cuts hg xs u
  let residents B := (blockChunks B h).filter fun c => (l.canonical c.range).ret == some u
  have block (B) (hb : B ∈ bs) : ((residents B).toFinset.biUnion Chunk.lines).card ≤ 2*(2*g)*(2*h) := by
    have sub : (residents B).Sublist (blockChunks B h) := List.filter_sublist
    have specs := blockChunks_valid B h pos
    have n := block_chunk_count (residents B) (specs.1.sublist sub) (fun c hc => (specs.2 c (sub.mem hc)).1)
      cuts (fun c hc => by
        obtain ⟨a,b⟩ := ends_installed hg xs c (installed B hb c (sub.mem hc))
        exact hit c.range (specs.2 c (sub.mem hc)).1 a b (beq_iff_eq.mp (List.mem_filter.mp hc).2))
    have card : ((residents B).toFinset.biUnion Chunk.lines).card ≤ _ := Finset.card_biUnion_le
    have bound := Finset.sum_le_sum (s := (residents B).toFinset) (fun c hc =>
      ((specs.2 c (sub.mem (List.mem_toFinset.mp hc))).2.1).le)
    simp only [Finset.sum_const,smul_eq_mul] at bound
    exact (card.trans bound).trans (Nat.mul_le_mul_right _
      ((List.toFinset_card_le _).trans (n.trans (Nat.mul_le_mul_left 2 size))))
  have card : (bs.biUnion (fun B => (residents B).toFinset.biUnion Chunk.lines)).card ≤ _ := Finset.card_biUnion_le
  have bound := card.trans (Finset.sum_le_sum block)
  simpa [Snapshot.bucket,residents,l] using bound

end DCH.IntervalTree.Sentinels
