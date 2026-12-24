module

public import DCH.Merger.SpliceSlabBudget
import Mathlib.Tactic

/-! Quantitative aggressive spacing when several markers lie in a wing.
Every five consecutive clipped vertices consume a distinct marker. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
open scoped Classical
variable {S : Finset Point} {H : Finset Shortcut} {E : Finset Point}

def markerCount (E : Finset Point) (lo hi : ℝ) : ℕ := (E.filter fun z => z.1∈Ioo lo hi).card

/-- The four-edge requirement on a locally outer streak. Points at the
two ends of a streak may themselves be equality markers. -/
def SpacedOn (S : Finset Point) (H : Finset Shortcut) (E : Finset Point) (zone : Set ℝ) : Prop :=
  ∀ a∈ClippedChain S H, ∀ b∈ClippedChain S H, ∀ c∈ClippedChain S H, ∀ d∈ClippedChain S H, ∀ e∈ClippedChain S H,
    a.1<b.1 → b.1<c.1 → c.1<d.1 → d.1<e.1 → Icc a.1 e.1 ⊆ zone →
    (∃ z∈E, z.1≤a.1) → (∃ z∈E, e.1≤z.1) → ∃ z∈E, z.1∈Icc a.1 e.1

theorem Spaced.on {A : Set ℝ} (h : Spaced S H E) : SpacedOn S H E A :=
  fun a va b vb c vc d vd e ve ab bc cd de _ => h a va b vb c vc d vd e ve ab bc cd de

theorem marker_density_on {A : Set ℝ} (spacing : SpacedOn S H E A) (xs : List Point) {lo hi : ℝ}
    (region : Ioo lo hi ⊆ A) (sorted : xs.Pairwise fun a b => a.1<b.1) (range : ∀ v∈xs, v.1∈Ioo lo hi)
    (points : ∀ v∈xs, v∈ClippedChain S H)
    (left : ∃ z∈E, z.1≤lo) (right : ∃ z∈E, hi≤z.1) :
    xs.length ≤ 5*markerCount E lo hi+4 := by
  match xs with
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] => simp
  | a::b::c::d::e::tail =>
    have vals (i : ℕ) (hx : i≤4) : i<(a::b::c::d::e::tail).length := by simp only [List.length_cons]; omega
    have inc (i j : ℕ) (hij : i<j) (hj : j≤4) :=
      List.pairwise_iff_getElem.mp sorted i j (vals i (by omega)) (vals j hj) hij
    have al := range a (by simp)
    have eh := range e (by simp)
    obtain ⟨x,hx,le,ge⟩ := spacing a (points a (by simp)) b (points b (by simp)) c (points c (by simp))
      d (points d (by simp)) e (points e (by simp)) (inc 0 1 (by decide) (by decide))
      (inc 1 2 (by decide) (by decide)) (inc 2 3 (by decide) (by decide)) (inc 3 4 (by decide) (by decide))
      (fun _ hz => region ⟨al.1.trans_le hz.1,hz.2.trans_lt eh.2⟩)
      (let ⟨z,h,w⟩ := left; ⟨z,h,w.trans al.1.le⟩) (let ⟨z,h,w⟩ := right; ⟨z,h,eh.2.le.trans w⟩)
    have lastSort : (e::tail).Pairwise (fun a b => a.1<b.1) := sorted.tail.tail.tail.tail
    have inFull {z : Point} (h : z∈tail) : z∈a::b::c::d::e::tail := by simp [h]
    have recurse := marker_density_on spacing tail (fun _ hz => region ⟨eh.1.trans hz.1,hz.2⟩) lastSort.tail
      (fun z hz => ⟨(List.pairwise_cons.mp lastSort).1 z hz,(range z (inFull hz)).2⟩)
      (fun z hz => points z (inFull hz)) ⟨x,hx,ge⟩ right
    have before := (range e (by simp)).1
    have strict : markerCount E e.1 hi<markerCount E lo hi := by
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨fun z hz => ?_,fun same => ?_⟩
      · obtain ⟨m,l,h⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨m,before.trans l,h⟩
      · have contains : x∈E.filter (fun z => z.1∈Ioo lo hi) :=
          Finset.mem_filter.mpr ⟨hx,al.1.trans_le le,ge.trans_lt eh.2⟩
        rw [←same] at contains
        exact ge.not_gt (Finset.mem_filter.mp contains).2.1
    simp only [List.length_cons]
    omega
termination_by xs.length

theorem marker_density (spacing : Spaced S H E) (xs : List Point) {lo hi : ℝ}
    (sorted : xs.Pairwise fun a b => a.1<b.1) (range : ∀ v∈xs, v.1∈Ioo lo hi)
    (points : ∀ v∈xs, v∈ClippedChain S H)
    (left : ∃ z∈E, z.1≤lo) (right : ∃ z∈E, hi≤z.1) :
    xs.length ≤ 5*markerCount E lo hi+4 :=
  marker_density_on (A:=Set.univ) spacing.on xs (Set.subset_univ _) sorted range points left right

theorem density_columns_on {A : Set ℝ} (spacing : SpacedOn S H E A) (lo hi : ℝ) (region : Ioo lo hi ⊆ A) (left : ∃ z∈E, z.1≤lo) (right : ∃ z∈E, hi≤z.1) :
    openColumns (UpperChain (discretize S H)) lo hi ≤ 5*markerCount E lo hi+4 := by
  let xs := (UpperChain (discretize S H)).filter (fun v => decide (v.1∈Ioo lo hi))
  have info (v : Point) (hv : v∈xs) : v∈UpperChain (discretize S H) ∧ v.1∈Ioo lo hi := by simpa [xs] using hv
  rw [openColumns,List.countP_eq_length_filter]
  apply marker_density_on spacing xs region ((upperChain_increasing _).filter _) (fun z hz => (info z hz).2) _ left right
  intro z hz
  simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp (info z hz).1

theorem density_columns (spacing : Spaced S H E) (lo hi : ℝ) (left : ∃ z∈E, z.1≤lo) (right : ∃ z∈E, hi≤z.1) :
    openColumns (UpperChain (discretize S H)) lo hi ≤ 5*markerCount E lo hi+4 :=
  density_columns_on (A:=Set.univ) spacing.on lo hi (Set.subset_univ _) left right

end DCH.Merger.SpliceView
