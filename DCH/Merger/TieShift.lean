module

public import DCH.Merger.TieRise
import Mathlib.Tactic

/-! Translate the entire right input a smaller distance to the right. The shift preserves strict left-to-right order and keeps each strict winner exposed. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

def shift (u v : ℝ) (a : Mark) : Point :=
  (a.x+(if a.side then v else 0),(up u a).2)

@[simp] theorem shift_zero (u : ℝ) (a : Mark) : shift u 0 a=up u a := by simp [shift,up]

theorem Vertical.inj (ok : Vertical U u) : Set.InjOn (up u) U := by
  intro a ma b mb eq
  have x : a.x=b.x := (congrArg Prod.fst eq : (up u a).1=(up u b).1)
  have y := congrArg Prod.snd eq
  have no : ¬Better a b := fun h => (ok.above _ ma _ mb h).ne y
  have rev : ¬Better b a := fun h => (ok.above _ mb _ ma h).ne y.symm
  have same : a.pt=b.pt := Prod.ext x
    (le_antisymm (le_of_not_gt fun h => rev (.inl h)) (le_of_not_gt fun h => no (.inl h)))
  exact Mark.ext_score same (le_antisymm (le_of_not_gt fun h => rev (.inr ⟨same.symm,h⟩))
    (le_of_not_gt fun h => no (.inr ⟨same,h⟩)))

theorem cont_shift (u : ℝ) (a : Mark) : Continuous (fun v => shift u v a) := by
  unfold shift
  split <;> fun_prop

theorem shift_order (u : ℝ) (lt : a.x<b.x) :
    ∀ᶠ v in PositiveLimit,(shift u v a).1<(shift u v b).1 := by
  have limit (z : Mark) : Tendsto (fun v => (shift u v z).1) PositiveLimit (𝓝 (up u z).1) := by
    simpa only [Function.comp_def,shift_zero] using
      (cont_shift u z).fst.continuousAt.tendsto.comp small_parameter
  exact (limit a).eventually_lt (limit b) lt

theorem shift_fall (neg : margin (up u l) (up u a) (up u r)<0) :
    ∀ᶠ v in PositiveLimit,margin (shift u v l) (shift u v a) (shift u v r)<0 := by
  have ct : Continuous (fun v => margin (shift u v l) (shift u v a) (shift u v r)) := by
    unfold margin
    have cl := cont_shift u l
    have ca := cont_shift u a
    have cr := cont_shift u r
    exact ((ca.snd.sub cl.snd).mul (cr.fst.sub ca.fst)).sub
      ((cr.snd.sub ca.snd).mul (ca.fst.sub cl.fst))
  exact (ct.continuousAt.tendsto.comp small_parameter).eventually_lt_const (by
    simp only [shift_zero];exact neg)

theorem Vertical.shift_rise (ok : Vertical U u) (sub : B⊆U) (m : a∈B) (shown : Exposed B a) :
    ∀ᶠ v in PositiveLimit,shift u v a∈upperVertices (B.image (shift u v)) := by
  obtain ⟨l,r,lt,final⟩ := upperVertex_exposed_interval (ok.rise sub m shown)
  obtain ⟨s,ls,sr⟩ := exists_between lt
  obtain ⟨t,st,tr⟩ := exists_between sr
  have limit (z : Mark) (x : ℝ) :
      Tendsto (fun v => dual (shift u v z) x) PositiveLimit (𝓝 (dual (up u z) x)) := by
    have ct : Continuous (fun v => dual (shift u v z) x) := by
      have h := cont_shift u z
      exact (h.fst.mul continuous_const).sub h.snd
    simpa only [Function.comp_def,shift_zero] using ct.continuousAt.tendsto.comp small_parameter
  have holds (x : ℝ) (hx : x∈Set.Ioo l r) : ∀ᶠ v in PositiveLimit,
      ∀q∈B.image (shift u v),dual (shift u v a) x≤dual q x := by
    simp only [Finset.forall_mem_image]
    refine (eventually_all_finset _).mpr fun b mb => ?_
    rcases eq_or_ne b a with rfl|ne
    · simp
    have strict := final x hx _ (Finset.mem_image_of_mem _ mb)
      (fun eq => ne (ok.inj (sub mb) (sub m) eq))
    exact ((limit a x).eventually_lt (limit b x) strict).mono fun _ h => h.le
  filter_upwards [holds s ⟨ls,sr⟩,holds t ⟨ls.trans st,tr⟩] with v hs ht
  exact upperVertex_of_two_supports (subset_upperClosure _ (Finset.mem_image_of_mem _ m)) st.ne hs ht

end DCH.Merger.Tie
