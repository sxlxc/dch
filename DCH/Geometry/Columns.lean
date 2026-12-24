module

public import DCH.Geometry.Chain
import Mathlib.Tactic

/-! Vertical columns for the unrestricted hull. Each nonempty column contributes
its two endpoints. Only one column changes during an update. -/

@[expose] public section

noncomputable section
namespace DCH.Columns

/-- The points maximizing a score within their own column. Use the ordinate
for upper representatives and its negative for lower representatives. -/
def representatives (score : Point → ℝ) (S : Finset Point) : Finset Point :=
  S.filter fun p => ∀ q ∈ S, q.1 = p.1 → score q ≤ score p

abbrev tops := representatives Prod.snd
abbrev bottoms := representatives (fun p => -p.2)

@[simp] theorem mem_representatives {score : Point → ℝ} {S : Finset Point} {p : Point} :
    p ∈ representatives score S ↔ p ∈ S ∧ ∀ q ∈ S, q.1 = p.1 → score q ≤ score p :=
  Finset.mem_filter

theorem exists_representative {S : Finset Point} {p : Point} (hp : p ∈ S) (score : Point → ℝ) :
    ∃ q ∈ representatives score S, q.1 = p.1 ∧ score p ≤ score q := by
  classical
  let col := S.filter (fun q => q.1 = p.1)
  have mem : p ∈ col := Finset.mem_filter.mpr ⟨hp, rfl⟩
  obtain ⟨q,hq,hm⟩ := col.exists_max_image score ⟨p,mem⟩
  obtain ⟨hqS,hx⟩ := Finset.mem_filter.mp hq
  exact ⟨q, mem_representatives.mpr ⟨hqS,fun r hr eq => hm r
    (Finset.mem_filter.mpr ⟨hr,eq.trans hx⟩)⟩,hx,hm p mem⟩

theorem representatives_injOn {score : Point → ℝ}
    (strict : ∀ p q : Point, p.1 = q.1 → score p = score q → p = q) (S : Finset Point) :
    Set.InjOn Prod.fst (representatives score S : Set Point) := by
  intro p hp q hq eq
  obtain ⟨hpS,hu⟩ := mem_representatives.mp hp
  obtain ⟨hqS,hv⟩ := mem_representatives.mp hq
  exact strict p q eq (le_antisymm (hv p hpS eq) (hu q hqS eq.symm))

theorem tops_injOn (S : Finset Point) : Set.InjOn Prod.fst (tops S : Set Point) :=
  representatives_injOn (fun _ _ hx hy => Prod.ext hx hy) S

theorem bottoms_injOn (S : Finset Point) : Set.InjOn Prod.fst (bottoms S : Set Point) :=
  representatives_injOn (fun _ _ hx hy => Prod.ext hx (neg_inj.mp hy)) S

theorem upperClosure_tops (S : Finset Point) : upperClosure (tops S) = upperClosure S := by
  refine (upperClosure_mono (fun p hp => (mem_representatives.mp hp).1)).antisymm
    (upperClosure_min ?_)
  intro p hp
  obtain ⟨q,hq,hx,hy⟩ := exists_representative hp Prod.snd
  exact ⟨q.2,hy,by simpa [← hx] using subset_convexHull ℝ (tops S : Set Point) hq⟩

/-- This covers the whole hull, including the vertical sides and the case of
a single nonempty column. -/
theorem convexHull_endpoints (S : Finset Point) :
    convexHull ℝ (↑(tops S ∪ bottoms S) : Set Point) = convexHull ℝ (S : Set Point) := by
  refine (convexHull_mono ?_).antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
  · intro p hp
    rcases Finset.mem_union.mp hp with h | h <;> exact (mem_representatives.mp h).1
  intro p hp
  obtain ⟨u,hu,hux,huy⟩ := exists_representative hp Prod.snd
  obtain ⟨l,hl,hlx,hly⟩ := exists_representative hp (fun a => -a.2)
  have le₁ : l.2 ≤ p.2 := neg_le_neg_iff.mp hly
  have le₂ : p.2 ≤ u.2 := huy
  have lower := subset_convexHull ℝ (↑(tops S ∪ bottoms S) : Set Point) (Finset.mem_union_right _ hl)
  have upper := subset_convexHull ℝ (↑(tops S ∪ bottoms S) : Set Point) (Finset.mem_union_left _ hu)
  by_cases eq : u.2 = l.2
  · exact (Prod.ext hlx (le_antisymm le₁ (eq ▸ le₂)) ▸ lower)
  have pos : 0 < u.2-l.2 := sub_pos.mpr (lt_of_le_of_ne (le₁.trans le₂) (Ne.symm eq))
  let a := (u.2-p.2)/(u.2-l.2)
  let b := (p.2-l.2)/(u.2-l.2)
  have sum : a+b=1 := by dsimp [a,b]; field_simp; ring
  have blend : a • l + b • u = p := by
    apply Prod.ext
    · change a*l.1 + b*u.1 = p.1
      rw [hlx,hux,← add_mul,sum,one_mul]
    · change a*l.2 + b*u.2 = p.2
      dsimp [a,b]; field_simp; ring
  rw [← blend]
  exact convex_convexHull ℝ _ lower upper (div_nonneg (sub_nonneg.mpr le₂) pos.le)
    (div_nonneg (sub_nonneg.mpr le₁) pos.le) sum

/-- A change confined to column x leaves the representative of every other
column unchanged, including updates that create or empty a column. -/
theorem unchanged_off_column {S T : Finset Point} {x : ℝ}
    (update : ∀ p : Point, p.1 ≠ x → (p ∈ S ↔ p ∈ T)) (score : Point → ℝ)
    {p : Point} (off : p.1 ≠ x) :
    p ∈ representatives score S ↔ p ∈ representatives score T := by
  simp only [mem_representatives]
  rw [update p off]
  exact and_congr_right fun _ => ⟨fun h q hq hx =>
    h q ((update q (hx ▸ off)).mpr hq) hx, fun h q hq hx =>
    h q ((update q (hx ▸ off)).mp hq) hx⟩

/-- At most one old representative leaves and at most one new one enters. -/
theorem update_difference {S T : Finset Point} {x : ℝ}
    (update : ∀ p : Point, p.1 ≠ x → (p ∈ S ↔ p ∈ T)) (score : Point → ℝ)
    (strict : ∀ p q : Point, p.1 = q.1 → score p = score q → p = q) :
    (representatives score S \ representatives score T).card ≤ 1 ∧
    (representatives score T \ representatives score S).card ≤ 1 := by
  have one {A B : Finset Point} (up : ∀ p : Point, p.1 ≠ x → (p ∈ A ↔ p ∈ B)) :
      (representatives score A \ representatives score B).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp,hnp⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hq,hnq⟩ := Finset.mem_sdiff.mp hq
    have hx {r : Point} (hr : r ∈ representatives score A) (hn : r ∉ representatives score B) :
        r.1 = x := by
      by_contra off
      exact hn ((unchanged_off_column up score off).mp hr)
    exact representatives_injOn strict A hp hq ((hx hp hnp).trans (hx hq hnq).symm)
  exact ⟨one update, one (fun p h => (update p h).symm)⟩

end DCH.Columns
