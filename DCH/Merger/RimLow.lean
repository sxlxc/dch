module

public import DCH.Merger.RimPosition
import Mathlib.Tactic

/-! A sufficiently low point at any fixed column preserves every
old exposed vertex. The thresholds below are uniform over every subset
of a fixed finite history. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay Historical GuardIndex Seeding Exchange
open scoped Classical

namespace Rim
variable {S T : Finset Point} {l r p q x y : Point} {t : ℝ}

variable {a b c z u v : Point} {R : Finset Point}

open Filter

structure Low (R : Finset Point) (p : Point) : Prop where
  clean : Avoids R p
  retain : ∀S⊆R,upperVertices S ⊆ upperVertices (insert p S : Finset Point)
  below : ∀S⊆R,InnerSpan (UpperChain S) p.1 → p∈interior (upperClosure S)

theorem below_dual (p : Point) (x t : ℝ) :
    ∀ᶠ y in atBot,dual p t≤dual (x,y) t := by
  filter_upwards [eventually_lt_atBot (x*t-dual p t)] with y hy
  exact le_sub_comm.mp (le_of_lt hy)

theorem survives (hp : p∈upperVertices S) (x : ℝ) :
    ∀ᶠ y in atBot,p∈upperVertices (insert (x,y) S : Finset Point) := by
  obtain ⟨lo,hi,lt,support⟩ := upperVertex_exposed_interval hp
  obtain ⟨s,ls,sh⟩ := exists_between lt
  obtain ⟨t,st,th⟩ := exists_between sh
  have one (u : ℝ) (hu : u∈Ioo lo hi) :
      ∀ᶠ y in atBot,∀q∈(insert (x,y) S : Finset Point),dual p u≤dual q u := by
    filter_upwards [below_dual p x u] with y h
    intro q mq
    rcases Finset.mem_insert.mp mq with rfl|mq
    · exact h
    rcases eq_or_ne q p with rfl|ne
    · exact le_rfl
    · exact (support u hu q mq ne).le
  filter_upwards [one s ⟨ls,sh⟩,one t ⟨ls.trans st,th⟩] with y hs ht
  exact upperVertex_of_two_supports
    (subset_upperClosure _ (Finset.mem_insert_of_mem (upperVertices_subset _ hp))) st.ne hs ht

theorem low (R : Finset Point) (x : ℝ) : ∀ᶠ y in atBot,Low R (x,y) := by
  have avoid : ∀ᶠ y in atBot,Avoids R (x,y) := by
    refine (eventually_all_finset (obstacles R)).mpr fun a _ => ?_
    filter_upwards [eventually_lt_atBot (dual a x)] with y h
    exact h.ne'
  have keep : ∀ᶠ y in atBot,∀S∈R.powerset,upperVertices S ⊆
      upperVertices (insert (x,y) S : Finset Point) := by
    refine (eventually_all_finset R.powerset).mpr fun U _ => ?_
    exact (eventually_all_finite ((Finset.finite_toSet U).subset (upperVertices_subset _))).mpr
      (fun _ m => survives m x)
  have lower : ∀ᶠ y in atBot,∀S∈R.powerset,y<roof (UpperChain S) x :=
    (eventually_all_finset _).mpr (fun _ _ => eventually_lt_atBot _)
  filter_upwards [avoid,keep,lower] with y hy ky ly
  exact ⟨hy,fun _ sub => ky _ (Finset.mem_powerset.mpr sub),
    fun _ sub h => interior_iff_roof.mpr ⟨h,ly _ (Finset.mem_powerset.mpr sub)⟩⟩

end Rim

end DCH.Merger
