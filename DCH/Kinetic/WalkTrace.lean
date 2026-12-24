module

public import DCH.Kinetic.Neighbor

/-! Aggregate actual predecessor-link visits, including a target exactly
at an expiration. Each newly entered line is charged once over a
deletion-only block lifetime. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

theorem walk_arrives_later {B : Finset Point} (prev : ∀ p ∈ upperVertices B, Previous B p)
    {s : ℝ} (a : RightAnswer B s) (t : ℝ) (forward : s ≤ t) :
    ∀ x ∈ (walk prev a t forward).arrivals, s < x.2 := by
  rw [walk]
  split
  · simp
  · rename_i h
    split
    next least _ => exact False.elim (h (by simp [forever_of_first a least]))
    next q adj _ =>
      have old := a.later
      rw [expires_edge adj a rfl,WithTop.coe_lt_coe] at old
      intro x hx
      rcases List.mem_cons.mp hx with he|hm
      · exact he ▸ old
      · exact old.trans (walk_arrives_later prev _ t _ x hm)
termination_by leftCount B a.line
decreasing_by apply leftCount_lt; assumption

theorem walk_total_hops {N : ℕ} (initial : Finset Point) (B : Fin N → Finset Point)
    (start finish : Fin N → ℝ) (a : ∀ j, RightAnswer (B j) (start j))
    (prev : ∀ j, ∀ p ∈ upperVertices (B j), Previous (B j) p)
    (forward : ∀ j, start j ≤ finish j) (first : ∀ j, B j ⊆ initial)
    (shrink : ∀ i j, i < j → B j ⊆ B i)
    (order : ∀ i j, i < j → finish i ≤ start j) :
    ∑ j, (walk (prev j) (a j) (finish j) (forward j)).arrivals.length ≤ initial.card := by
  let W (j : Fin N) := walk (prev j) (a j) (finish j) (forward j)
  let visits := Σ j : Fin N, Fin (W j).arrivals.length
  let ent (v : visits) := (W v.1).arrivals.get v.2
  have mem (v : visits) : ent v ∈ (W v.1).arrivals := List.get_mem _ _
  have spec (v : visits) := (W v.1).evidence (ent v) (mem v)
  let line (v : visits) : initial := ⟨(ent v).1,first _ (spec v).1⟩
  have distinct {i j : Fin N} (h : i < j) (p : Fin (W i).arrivals.length) (q : Fin (W j).arrivals.length) :
      line ⟨i,p⟩ ≠ line ⟨j,q⟩ := by
    intro he
    have hr : (ent ⟨i,p⟩).1 = (ent ⟨j,q⟩).1 := congrArg Subtype.val he
    have ha := (W i).times _ (mem ⟨i,p⟩)
    have hb := walk_arrives_later (prev j) (a j) _ (forward j) _ (mem ⟨j,q⟩)
    have hne : (a j).line ≠ (ent ⟨j,q⟩).1 := fun he =>
      ((W j).begins _ (mem ⟨j,q⟩)).ne (congrArg Prod.fst he.symm)
    exact changed_ne_previous (shrink _ _ h) (ha.trans (order _ _ h)) hb.le (spec ⟨i,p⟩).2
      (a j).rightActive (spec ⟨j,q⟩).2 (a j).stored (spec ⟨j,q⟩).1 hne hr
  have hi : Function.Injective line := by
    rintro ⟨i,p⟩ ⟨j,q⟩ he
    have hij : i = j := le_antisymm (le_of_not_gt (fun h => distinct h q p he.symm))
      (le_of_not_gt (fun h => distinct h p q he))
    subst j
    have hval : (ent ⟨i,p⟩).1.1 = (ent ⟨i,q⟩).1.1 := congrArg (fun x : initial => x.val.1) he
    have ne (u v : Fin (W i).arrivals.length) (h : u < v) :
        (ent ⟨i,v⟩).1.1 < (ent ⟨i,u⟩).1.1 :=
      List.pairwise_iff_getElem.mp (W i).ordered _ _ u.isLt v.isLt h
    have hpq : p = q := le_antisymm (le_of_not_gt (fun h => (ne q p h).ne hval))
      (le_of_not_gt (fun h => (ne p q h).ne hval.symm))
    subst q; rfl
  simpa [visits,W,Fintype.card_sigma] using Fintype.card_le_of_injective line hi

end DCH.Kinetic
