module

public import DCH.IntervalTree.CachedNames
import Mathlib.Tactic

/-! Translate the actual cached separator coordinates back to query-line
coordinates. Ordering, canonical placement, path budgets and depth refer
to the very same directory topology in both coordinate systems. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels
open Set BTree BTree.Cached Envelope
open scoped Classical

theorem finite_lt {k : ℝ} (inside : k ∈ Ioo (-1) 1) (x : ℝ) : finite x < k ↔ x < decode k := by
  have eq := strict.lt_iff_lt (a := (x : EReal)) (b := (decode k : EReal))
  simpa [inside] using eq

theorem lt_finite {k : ℝ} (inside : k ∈ Ioo (-1) 1) (x : ℝ) : k < finite x ↔ decode k < x := by
  have eq := strict.lt_iff_lt (a := (decode k : EReal)) (b := (x : EReal))
  simpa [inside] using eq

theorem decode_order {ν : Type*} (l : Layout ν) (interior : Inside l) (bucket : ν → Finset Point)
    (S : Finset Point) (D : Set ℝ) (ord : (l.materialize bucket).Ordered S D) :
    ((decoded l).materialize bucket).Ordered S (finite ⁻¹' D) := by
  induction l generalizing D with
  | stop => trivial
  | slot k l ih => exact ⟨ord.1,ih interior _ ord.2⟩
  | cut k l r il ir =>
    have left : finite ⁻¹' (D ∩ Iio k) = (finite ⁻¹' D) ∩ Iio (decode k) := by ext; simp [finite_lt interior.1]
    have right : finite ⁻¹' (D ∩ Ici k) = (finite ⁻¹' D) ∩ Ici (decode k) := by
      ext x; simp [←not_lt,finite_lt interior.1]
    refine ⟨by change finite (decode k) ∈ D; rw [finite_decode interior.1]; exact ord.1,?_,?_⟩
    · exact left ▸ il interior.2.1 _ ord.2.1
    · exact right ▸ ir interior.2.2 _ ord.2.2

@[simp] theorem decoded_names {ν} (l : Layout ν) : (decoded l).names = l.names := by
  induction l <;> simp_all [decoded,Layout.names]

@[simp] theorem decoded_budget {ν} (l : Layout ν) (B : ν → Finset Point) (k : ℕ) :
    ((decoded l).materialize B).queryBudget k = (l.materialize B).queryBudget k := by
  induction l <;> simp_all [decoded,Layout.materialize,Index.queryBudget]

@[simp] theorem decoded_depth {ν} (l : Layout ν) : (decoded l).depth = l.depth := by
  induction l <;> simp_all [decoded,Layout.depth]

theorem pages_inside {α ν} (p : Page ℝ α) (lo hi : α → ℝ) (r : α → Route ν) (sorted : p.Divides lo hi)
    (bounds : ∀ a ∈ p.entries, -1 ≤ hi a ∧ lo a ≤ 1)
    (children : ∀ a ∈ p.entries, Inside (r a).layout) : Inside (p.route r).layout := by
  induction p with
  | tip a => exact children a List.mem_cons_self
  | fork k l t il ir =>
    obtain ⟨left,right,ls,rs⟩ := sorted
    have lb (a) (mem : a ∈ l.entries) := bounds a (List.mem_append_left _ mem)
    have rb (a) (mem : a ∈ t.entries) := bounds a (List.mem_append_right _ mem)
    have low := List.head_mem l.entries_nonempty
    have high := List.head_mem t.entries_nonempty
    exact ⟨⟨(lb _ low).1.trans_lt (left _ low),(right _ high).trans_le (rb _ high).2⟩,
      il ls lb (fun a ha => children a (List.mem_append_left _ ha)),
      ir rs rb (fun a ha => children a (List.mem_append_right _ ha))⟩

theorem subtree_inside {g h min} (t : Cached.Tree h) (v : Cached.Valid g min h t)
    (within : ∀ x ∈ Cached.keys h t, x ∈ Icc (-1) 1) : Inside (Cached.route h t).layout := by
  induction h generalizing min with
  | zero => trivial
  | succ h ih =>
    apply pages_inside t.dir.page Child.lo Child.hi (fun e => Cached.route h e.data) (Directory.fields v.1.fields).1
    · intro e he
      have ext := good_extrema (v.2 _ he)
      exact ⟨(within _ (List.mem_flatMap.mpr ⟨e,he,ext.last⟩)).1,(within _ (List.mem_flatMap.mpr ⟨e,he,ext.first⟩)).2⟩
    · intro e he; exact ih e.data (v.2 _ he).2 (fun x hx => within x (List.mem_flatMap.mpr ⟨e,he,hx⟩))

theorem tree_bounded {g} (hg : 2≤g) (xs : List ℝ) (x : ℝ) (hx : x ∈ (tree g xs).ret.keys) : x ∈ Icc (-1) 1 := by
  obtain ⟨_,eq⟩ := Cached.Root.run_correct hg ((xs.map finite)++[-1,1])
  change (tree g xs).ret.keys.toFinset = _ at eq
  have mem := eq ▸ List.mem_toFinset.mpr hx
  rcases List.mem_append.mp (List.mem_toFinset.mp mem) with p|ends
  · obtain ⟨y,_,rfl⟩ := List.mem_map.mp p
    exact ⟨(finite_range y).1.le,(finite_range y).2.le⟩
  · rcases List.mem_cons.mp ends with rfl|last
    · norm_num
    · obtain rfl := List.mem_singleton.mp last; norm_num

theorem tree_inside {g} (hg : 2≤g) (xs : List ℝ) : Inside (tree g xs).ret.layout := by
  let t := (tree g xs).ret
  have ok : t.Valid g := (tree_keys hg xs).1
  have bounds := tree_bounded hg xs
  change ∀ x ∈ t.keys, x ∈ Icc (-1) 1 at bounds
  change Inside t.layout
  generalize e : t = u at ok bounds ⊢
  cases u with
  | empty => trivial
  | live h t => exact subtree_inside t ok bounds

/-- Generalize the canonical snapshot proof to a decoded layout built
with both sentinels and an arbitrary population of cached endpoint keys. -/
theorem canonical_index {g : ℕ} (hg : 2 ≤ g) (xs : List ℝ) (bs : Finset (Finset Point)) (c : ℕ) (hc : 0<c) :
    let l := decoded (tree g xs).ret.layout
    let S := bs.biUnion id
    let I := l.materialize (Snapshot.bucket l bs c)
    I.Ordered S univ ∧ (S.Nonempty → I.Covers S ∅ univ) := by
  let t := (tree g xs).ret
  let l := decoded t.layout
  let buckets := Snapshot.bucket l bs c
  have inside : ∀ u, buckets u ⊆ bs.biUnion id := by
    intro u p hp
    obtain ⟨B,hB,v,hv,_,mem⟩ := (Snapshot.bucket_mem ..).mp hp
    exact Finset.mem_biUnion.mpr ⟨_,hB,upperVertices_subset _ (mem_upperChain.mp ((Snapshot.chunk_member_iff B c hc p).mp ⟨v,hv,mem⟩))⟩
  have valid := (tree_keys hg xs).1
  have ord := decode_order t.layout (tree_inside hg xs) buckets _ univ (t.ordered_layout valid buckets _ inside)
  refine ⟨ord,?_⟩
  intro nonempty; apply covers_blocks nonempty rfl
  intro B hB ne x
  obtain ⟨p⟩ := Kinetic.rightAnswer_exists B ne x
  obtain ⟨v,hv,mem⟩ := (Snapshot.chunk_member_iff B c hc p.line).mpr (mem_upperChain.mpr (p.rightActive.vertex p.stored))
  have meets := ((blockChunks_valid B c hc).2 v hv).2.2 x |>.mpr ⟨p.line,mem,p.active⟩
  obtain ⟨u,original⟩ := t.home (encodeRange v.range)
  have home : (l.canonical v.range).ret = some u := (congrArg Cslib.Algorithms.Lean.TimeM.ret
    (canonical t.layout (tree_inside hg xs) v.range)).trans original
  obtain ⟨D,site,span⟩ := l.canonical_span v.range (Set.subset_univ _) home
  have stored : p.line ∈ buckets u := (Snapshot.bucket_mem ..).mpr ⟨B,hB,v,hv,home,mem⟩
  exact ⟨p.line,p.stored,p.active,v.range.points,meets,l.placed_of_slot buckets site stored span⟩

end DCH.IntervalTree.Sentinels
