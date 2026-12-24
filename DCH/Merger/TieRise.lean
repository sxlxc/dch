module

public import DCH.Merger.TieVertical
import Mathlib.Tactic

/-! Choose the same vertical perturbation for every subfamily. The upper-vertex test then identifies each strict winner before horizontal separation. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

structure Vertical (U : Finset Mark) (u : ℝ) : Prop where
  above : ∀a∈U,∀b∈U,Better a b → (up u a).2<(up u b).2
  positive : ∀l∈U,∀a∈U,∀r∈U,l.x<a.x → a.x<r.x → 0<margin l.pt a.pt r.pt →
    0<margin (up u l) (up u a) (up u r)
  negative : ∀l∈U,∀a∈U,∀r∈U,l.x<a.x → a.x<r.x → margin l.pt a.pt r.pt≤0 →
    margin (up u l) (up u a) (up u r)<0

theorem vertical (U : Finset Mark) : ∀ᶠ u in PositiveLimit,Vertical U u := by
  have pairs : ∀ᶠ u in PositiveLimit,∀a∈U,∀b∈U,Better a b → (up u a).2<(up u b).2 := by
    refine (eventually_all_finset U).mpr fun a _ => (eventually_all_finset U).mpr fun b _ => ?_
    by_cases h : Better a b
    · exact (higher h).mono fun _ good _ => good
    · simp [h]
  have turns : ∀ᶠ u in PositiveLimit,∀l∈U,∀a∈U,∀r∈U,l.x<a.x → a.x<r.x →
      (0<margin l.pt a.pt r.pt → 0<margin (up u l) (up u a) (up u r)) ∧
      (margin l.pt a.pt r.pt≤0 → margin (up u l) (up u a) (up u r)<0) := by
    refine (eventually_all_finset U).mpr fun l _ => (eventually_all_finset U).mpr fun a _ =>
      (eventually_all_finset U).mpr fun r _ => ?_
    by_cases left : l.x<a.x
    · by_cases right : a.x<r.x
      · rcases lt_or_ge 0 (margin l.pt a.pt r.pt) with pos|neg
        · filter_upwards [(turn_limit l a r).eventually_const_lt pos] with u h _ _
          exact ⟨fun _ => h,fun bad => absurd bad pos.not_ge⟩
        · filter_upwards [falling left right neg] with u h _ _
          exact ⟨fun bad => absurd bad neg.not_gt,fun _ => h⟩
      · simp [right]
    · simp [left]
  filter_upwards [pairs,turns] with u above turn
  exact ⟨above,fun _ i _ j _ k x y => (turn _ i _ j _ k x y).1,
    fun _ i _ j _ k x y => (turn _ i _ j _ k x y).2⟩

theorem Exposed.prefer (shown : Exposed B a) (hb : b∈B) (eq : b.x=a.x) (ne : b≠a) :
    Better b a := by
  by_cases same : b.pt=a.pt
  · exact .inr ⟨same,shown.2.lt hb same ne⟩
  exact .inl (upperVertex_column shown.1 (Finset.mem_image_of_mem _ hb) eq same)

theorem Vertical.rise (ok : Vertical U u) (sub : B⊆U) (m : a∈B) (shown : Exposed B a) :
    up u a∈upperVertices (B.image (up u)) := by
  refine upperVertex_iff_slopes.mpr ⟨Finset.mem_image_of_mem _ m,?_,?_⟩
  · intro q hq eq ne
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hq
    exact ok.above _ (sub hb) _ (sub m) (shown.prefer hb eq (fun h => ne (congrArg _ h)))
  · intro p hp q hq x y
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hq
    have tilt := upperVertex_slopes shown.1 (Finset.mem_image_of_mem _ hl) (Finset.mem_image_of_mem _ hr)
      (show l.pt.1<a.pt.1 from x) (show a.pt.1<r.pt.1 from y)
    exact (slope_iff_margin x y).mpr
      (ok.positive _ (sub hl) _ (sub m) _ (sub hr) x y ((slope_iff_margin (show l.pt.1<a.pt.1 from x) (show a.pt.1<r.pt.1 from y)).mp tilt))

end DCH.Merger.Tie
