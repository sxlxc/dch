module

public import DCH.Merger.TieShift
import Mathlib.Tactic

/-! A single horizontal displacement works for all subsets, including temporary states while an occurrence is being lowered. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Tie
open Filter Perturb
open scoped Topology Classical


variable {U B E : Finset Mark} {a b c l r : Mark} {u v : ℝ}
  {p q : Point} {R : Finset Point}

structure Horizontal (U : Finset Mark) (u v : ℝ) : Prop where
  rise : Vertical U u
  pos : 0<v
  order : ∀a∈U,∀b∈U,a.x<b.x → (shift u v a).1<(shift u v b).1
  fall : ∀l∈U,∀a∈U,∀r∈U,margin (up u l) (up u a) (up u r)<0 →
    margin (shift u v l) (shift u v a) (shift u v r)<0
  shows : ∀B⊆U,∀a∈B,Exposed B a → shift u v a∈upperVertices (B.image (shift u v))

theorem horizontal (ok : Vertical U u) :
    ∀ᶠ v in PositiveLimit,Horizontal U u v := by
  have order : ∀ᶠ v in PositiveLimit,∀a∈U,∀b∈U,a.x<b.x → (shift u v a).1<(shift u v b).1 := by
    refine (eventually_all_finset U).mpr fun a _ => (eventually_all_finset U).mpr fun b _ => ?_
    by_cases h : a.x<b.x
    · exact (shift_order u h).mono fun _ good _ => good
    · simp [h]
  have turns : ∀ᶠ v in PositiveLimit,∀l∈U,∀a∈U,∀r∈U,margin (up u l) (up u a) (up u r)<0 →
      margin (shift u v l) (shift u v a) (shift u v r)<0 := by
    refine (eventually_all_finset U).mpr fun l _ => (eventually_all_finset U).mpr fun a _ =>
      (eventually_all_finset U).mpr fun r _ => ?_
    by_cases h : margin (up u l) (up u a) (up u r)<0
    · exact (shift_fall h).mono fun _ good _ => good
    · simp [h]
  have show_ : ∀ᶠ v in PositiveLimit,∀B∈U.powerset,∀a∈B,Exposed B a →
      shift u v a∈upperVertices (B.image (shift u v)) := by
    refine (eventually_all_finset _).mpr fun B sub => (eventually_all_finset _).mpr fun a ha => ?_
    by_cases h : Exposed B a
    · exact (ok.shift_rise (Finset.mem_powerset.mp sub) ha h).mono fun _ good _ => good
    · simp [h]
  filter_upwards [pos_parameter,order,turns,show_] with v h o t s
  exact ⟨ok,h,o,t,fun B sub => s _ (Finset.mem_powerset.mpr sub)⟩

theorem Horizontal.column (h : Horizontal U u v) (ma : a∈U) (mb : b∈U)
    (eq : (shift u v b).1=(shift u v a).1) : b.x=a.x ∧ b.side=a.side := by
  have x : b.x=a.x := le_antisymm (le_of_not_gt fun lt => (h.order _ ma _ mb lt).ne eq.symm)
    (le_of_not_gt fun lt => (h.order _ mb _ ma lt).ne eq)
  refine ⟨x,?_⟩
  have pos := h.pos.ne'
  simp only [shift,x,add_right_inj] at eq
  cases ha : a.side <;> cases hb : b.side <;> simp_all only [Bool.false_eq_true,↓reduceIte,
    Ne.symm pos]

theorem Horizontal.inj (h : Horizontal U u v) : Set.InjOn (shift u v) U := by
  intro a ma b mb eq
  have same := h.column mb ma (congrArg Prod.fst eq)
  exact h.rise.inj ma mb (Prod.ext same.1 (show (shift u v a).2=(shift u v b).2 from congrArg Prod.snd eq))

theorem Horizontal.columns (h : Horizontal U u v) (sub : B⊆U) (sep : Separate B) :
    Set.InjOn Prod.fst (↑(B.image (shift u v)) : Set Point) := by
  intro p hp q hq eq
  obtain ⟨a,ma,rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨b,mb,rfl⟩ := Finset.mem_image.mp hq
  have same := h.column (sub mb) (sub ma) eq
  exact congrArg _ (sep b mb a ma same.1 same.2)

end DCH.Merger.Tie
