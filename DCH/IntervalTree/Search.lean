module

public import DCH.IntervalTree.Bounds
import Mathlib.Tactic

/-! Search in the interval tree of §§3.6–3.7. A bucket is one secondary
structure. Several binary key comparisons can route between adjacent levels
of the multiway tree without performing another secondary query. -/

@[expose] public section
noncomputable section

namespace DCH.IntervalTree
open Set Envelope Parametric

inductive Index
  | stop
  | bucket (lines : Finset Point) (next : Index)
  | cut (c : ℝ) (left right : Index)

/-- An occurrence above the point at which routing separates the interval's
ends is sufficient. A bucket can therefore contain a lazily moved line. -/
def Index.Placed (a : Point) (I : Set ℝ) : Index → Prop
  | .stop => False
  | .bucket B t => a ∈ B ∨ t.Placed a I
  | .cut c l r => (I ⊆ Iio c ∧ l.Placed a I) ∨ (I ⊆ Ioi c ∧ r.Placed a I)

/-- Key order within the current slab, and liveness of all stored lines.
Inactive lines are allowed in the secondary structures. -/
def Index.Ordered (S : Finset Point) (D : Set ℝ) : Index → Prop
  | .stop => True
  | .bucket B t => B ⊆ S ∧ t.Ordered S D
  | .cut c l r => c ∈ D ∧ l.Ordered S (D ∩ Iio c) ∧ r.Ordered S (D ∩ Ici c)

/-- The geometric invariant for recursive descent. An attaining segment is
in an ancestor or has an interval that fits the physical span of its owner. -/
def Index.Covers (t : Index) (S above : Finset Point) (D : Set ℝ) : Prop :=
  ∀ x ∈ D, ∃ a ∈ S, x ∈ activity S a ∧
    (a ∈ above ∨ ∃ I : Set ℝ, x ∈ I ∧ t.Placed a I)

/-- From the block representation, select the minimum of the union, then a
placed segment in its own block at the same ordinate. The block cover may
choose either incident segment at a tied ordinate. -/
theorem covers_blocks {blocks : Finset (Finset Point)} {S : Finset Point} (hS : S.Nonempty)
    (parts : S = blocks.biUnion id) {t : Index}
    (stored : ∀ B ∈ blocks, B.Nonempty → ∀ x, ∃ a ∈ B, x ∈ activity B a ∧
      ∃ I : Set ℝ, x ∈ I ∧ t.Placed a I) : t.Covers S ∅ univ := by
  intro x _
  obtain ⟨p,hp,he⟩ := envelope_attained S hS x
  obtain ⟨B,hB,hpB⟩ := Finset.mem_biUnion.mp (parts ▸ hp)
  obtain ⟨a,ha,ham,I,hI,hplace⟩ := stored B hB ⟨p,hpB⟩ x
  refine ⟨a, parts ▸ Finset.mem_biUnion.mpr ⟨B,hB,ha⟩, ?_, Or.inr ⟨I,hI,hplace⟩⟩
  intro b hb
  exact (ham p hpB).trans (he.trans_le (envelope_le hb x))

private theorem cover_bucket {S A B D t} (h : (Index.bucket B t).Covers S A D) :
    t.Covers S (A ∪ B) D := by
  intro x hx
  obtain ⟨a,ha,hm,hp⟩ := h x hx
  refine ⟨a,ha,hm,?_⟩
  rcases hp with hA | ⟨I,hI,hB | ht⟩
  · exact Or.inl (Finset.mem_union_left _ hA)
  · exact Or.inl (Finset.mem_union_right _ hB)
  · exact Or.inr ⟨I,hI,ht⟩

private theorem cover_left {S A D c l r} (h : (Index.cut c l r).Covers S A D) :
    l.Covers S A (D ∩ Iio c) := by
  intro x hx
  obtain ⟨a,ha,hm,hp⟩ := h x hx.1
  refine ⟨a,ha,hm,hp.imp_right ?_⟩
  rintro ⟨I,hi,⟨_,hl⟩ | ⟨hs,_⟩⟩
  · exact ⟨I,hi,hl⟩
  · exact (hx.2.asymm (hs hi)).elim

private theorem cover_right {S A D c l r} (h : (Index.cut c l r).Covers S A D) :
    r.Covers S A (D ∩ Ici c) := by
  intro x hx
  obtain ⟨a,ha,hm,hp⟩ := h x hx.1
  refine ⟨a,ha,hm,hp.imp_right ?_⟩
  rintro ⟨I,hi,⟨hs,_⟩ | ⟨_,hr⟩⟩
  · exact (hx.2.not_gt (hs hi)).elim
  · exact ⟨I,hi,hr⟩

/-- At a separator the ancestor buckets alone contain an attaining line,
since no interval covering the cut can fit strictly in a descendant span. -/
theorem separator_value {S A D c l r} (hc : c ∈ D) (h : (Index.cut c l r).Covers S A D) :
    ∃ a ∈ A, a ∈ S ∧ c ∈ activity S a := by
  obtain ⟨a,ha,hm,hp⟩ := h c hc
  refine ⟨a,?_,ha,hm⟩
  rcases hp with hA | ⟨I,hi,⟨hI,_⟩ | ⟨hI,_⟩⟩
  · exact hA
  all_goals exact (lt_irrefl c (hI hi)).elim

/-- The union of the buckets visited by a vertical query. It is mathematical
notation for taking the minimum of their individual answers. -/
def Index.path (x : ℝ) : Index → Finset Point
  | .stop => ∅
  | .bucket B t => B ∪ t.path x
  | .cut c l r => if x < c then l.path x else r.path x

private theorem path_attains {S A : Finset Point} {D : Set ℝ} {x : ℝ} (t : Index)
    (h : t.Covers S A D) (hx : x ∈ D) :
    ∃ a ∈ A ∪ t.path x, a ∈ S ∧ x ∈ activity S a := by
  induction t generalizing A D with
  | stop =>
    obtain ⟨a,ha,hm,hA | ⟨_,_,hbad⟩⟩ := h x hx
    · exact ⟨a,Finset.mem_union_left _ hA,ha,hm⟩
    · contradiction
  | bucket B t ih =>
    simpa [Index.path, Finset.union_assoc] using ih (cover_bucket h) hx
  | cut c l r il ir =>
    by_cases hxc : x < c
    · simpa [Index.path,hxc] using il (cover_left h) ⟨hx,hxc⟩
    · simpa [Index.path,hxc] using ir (cover_right h) ⟨hx,le_of_not_gt hxc⟩

theorem Index.path_subset {S D} (t : Index) (ord : t.Ordered S D) (x : ℝ) : t.path x ⊆ S := by
  induction t generalizing D with
  | stop => simp [path]
  | bucket B t ih => exact Finset.union_subset ord.1 (ih ord.2)
  | cut c l r il ir =>
    simp only [path]
    split
    · exact il ord.2.1
    · exact ir ord.2.2

theorem path_min {S D} (t : Index) (ord : t.Ordered S D) (h : t.Covers S ∅ D) {x : ℝ}
    (hx : x ∈ D) :
    ∃ hP : (t.path x).Nonempty, ∃ hS : S.Nonempty, envelope (t.path x) hP x = envelope S hS x := by
  obtain ⟨a,ha,has,hm⟩ := path_attains t h hx
  have ha' : a ∈ t.path x := by simpa using ha
  exact ⟨⟨a,ha'⟩, ⟨a,has⟩, le_antisymm ((envelope_le ha' x).trans ((mem_activity _ a x).mp hm))
    (le_envelope_iff.mpr fun b hb => envelope_le (t.path_subset ord x hb) x)⟩

/-- Descend with the smallest bound reported by all visited secondary structures. -/
def Index.search (q : Point) (bound : WithTop ℝ) : Index → WithTop ℝ
  | .stop => bound
  | .bucket B t => t.search q (min bound (rightBound B q))
  | .cut c l r => if bound < ↑c then l.search q bound else r.search q bound

private theorem active_transfer {S A : Finset Point} {x : ℝ} {q : Point}
    (h : ∃ a ∈ A, a ∈ S ∧ x ∈ activity S a) (hq : x ∈ activity A q) :
    x ∈ activity S q := by
  obtain ⟨a,ha,_,hm⟩ := h
  exact fun b hb => (hq a ha).trans (hm b hb)

/-- Finite right-contact case. Keeping a small interval to the right of the
contact covers both the exact-separator and last unbounded slab cases. -/
theorem search_finite {S : Finset Point} {q : Point} {t : ℝ}
    (ht : IsGreatest (activity S q) t) (tree : Index) {A D}
    (sub : A ⊆ S) (ord : tree.Ordered S D) (cover : tree.Covers S A D)
    (room : ∃ z > t, Icc t z ⊆ D) : tree.search q (rightBound A q) = ↑t := by
  have hb := (rightBound_eq_iff ⟨t,ht.1⟩).mpr ht
  induction tree generalizing A D with
  | stop =>
    change rightBound A q = ↑t
    have hlow := le_bound_of_active (activity_antitone sub q ht.1)
    apply le_antisymm _ hlow
    by_contra! hlt
    obtain ⟨z,hzt,hD⟩ := room
    obtain ⟨w,htw,hw⟩ : ∃ w : ℝ, t < w ∧ ↑w ≤ rightBound A q := by
      rcases eq_or_ne (rightBound A q) ⊤ with H | H
      · exact ⟨t+1,by linarith, H ▸ le_top⟩
      obtain ⟨w,hw⟩ := WithTop.ne_top_iff_exists.mp H
      exact ⟨w,WithTop.coe_lt_coe.mp (hw ▸ hlt), hw.le⟩
    let y := min z w
    have hty : t < y := lt_min hzt htw
    obtain ⟨a,ha,hm,hA | ⟨_,_,hbad⟩⟩ := cover y (hD ⟨hty.le,min_le_left ..⟩)
    · exact hty.not_ge (ht.2 (active_transfer ⟨a,hA,ha,hm⟩
        ((active_after (activity_antitone sub q ht.1) hty.le).mpr
          ((WithTop.coe_le_coe.mpr (min_le_right ..)).trans hw))))
    · contradiction
  | bucket B tree ih =>
    simpa only [Index.search, ← rightBound_union] using
      ih (Finset.union_subset sub ord.1) ord.2 (cover_bucket cover) room
  | cut c l r il ir =>
    have cmp := separator_comparison sub ⟨t,ht.1⟩ (active_transfer (separator_value ord.1 cover))
    rw [hb, WithTop.coe_le_coe] at cmp
    obtain ⟨z,hzt,hD⟩ := room
    simp only [Index.search]
    split
    next hl =>
      have htc : t < c := lt_of_not_ge (fun h => hl.not_ge (cmp.mpr h))
      obtain ⟨u,htu,huc⟩ := exists_between htc
      apply il sub ord.2.1 (cover_left cover)
      refine ⟨min z u,lt_min hzt htu, fun x hx => ⟨hD ⟨hx.1,hx.2.trans (min_le_left ..)⟩,?_⟩⟩
      exact (hx.2.trans (min_le_right ..)).trans_lt huc
    next hr =>
      have hct := cmp.mp (le_of_not_gt hr)
      exact ir sub ord.2.2 (cover_right cover) ⟨z,hzt,fun x hx => ⟨hD hx,hct.trans hx.1⟩⟩

theorem Index.bound_anti_search {S : Finset Point} (q : Point) {tree : Index} {D b}
    (ord : tree.Ordered S D) (hb : rightBound S q ≤ b) : rightBound S q ≤ tree.search q b := by
  induction tree generalizing b D with
  | stop => exact hb
  | bucket B t ih => exact ih ord.2 (le_min hb (rightBound_anti ord.1 q))
  | cut c l r il ir =>
    simp only [Index.search]
    split
    · exact il ord.2.1 hb
    · exact ir ord.2.2 hb

/-- A finite candidate passing a vertical verification is exactly the greatest
feasible time. This equivalence also rejects all finite candidates for
infeasible queries and never calls a data-set-wide contact oracle. -/
theorem search_verify {S : Finset Point} {q : Point} {y : ℝ} (tree : Index)
    (ord : tree.Ordered S univ) (cov : tree.Covers S ∅ univ) :
    (tree.search q ⊤ = ↑y ∧ y ∈ activity S q) ↔ IsGreatest (activity S q) y := by
  constructor
  · rintro ⟨hy,hm⟩
    exact ⟨hm,fun x hx => WithTop.coe_le_coe.mp (hy ▸
      ((le_bound_of_active hx).trans (tree.bound_anti_search q ord le_top)))⟩
  · intro hy
    refine ⟨?_,hy.1⟩
    simpa [rightBound] using search_finite hy tree (Finset.empty_subset S) ord cov
      ⟨y+1,by linarith,Set.subset_univ _⟩

/-- A missing upper bound on a feasible query is returned as infinity.
For infeasible queries the two directional searches also need feasibility
verification. -/
theorem search_unbounded {S : Finset Point} {q : Point} (tree : Index)
    (ord : tree.Ordered S univ) (cov : tree.Covers S ∅ univ)
    (hne : (activity S q).Nonempty) :
    tree.search q ⊤ = ⊤ ↔ rightBound S q = ⊤ := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hn
    have hv := (search_verify tree ord cov).mpr ((rightBound_eq_iff hne).mp ht.symm)
    exact WithTop.coe_ne_top (a := t) (hv.1.symm.trans h)
  · intro h
    have hb := tree.bound_anti_search (b := ⊤) q ord le_top
    rw [h] at hb
    exact top_unique hb

end DCH.IntervalTree
