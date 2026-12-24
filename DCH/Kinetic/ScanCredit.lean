module

public import DCH.Kinetic.Forced

/-! A state potential for the public query bound. A line which has ever
been right-active up to the current time has no remaining scan credit.
Deletion only enlarges past activity, so never replenishes this reserve. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Envelope

def unseen (B : Finset Point) (t : ℝ) : Finset Point := by
  classical
  exact B.filter (fun p => ∀ v ≤ t, ¬RightActive B p v)

theorem mem_unseen {B t p} : p ∈ unseen B t ↔ p ∈ B ∧ ∀ v ≤ t, ¬RightActive B p v := by
  classical
  exact Finset.mem_filter

theorem unseen_mono {A B : Finset Point} (sub : B ⊆ A) {t u} (hu : t ≤ u) : unseen B u ⊆ unseen A t := by
  intro p hp
  obtain ⟨hb,hp⟩ := mem_unseen.mp hp
  refine mem_unseen.mpr ⟨sub hb,fun v hv ha => hp v (hv.trans hu) ?_⟩
  obtain ⟨h,z,hz,hs⟩ := ha
  exact ⟨activity_antitone sub p h,z,hz,activity_antitone sub p hs⟩

theorem walk_credit {B : Finset Point} (prev : ∀ p ∈ upperVertices B, Previous B p) {t u}
    (a : RightAnswer B t) (hu : t ≤ u) :
    let w := walk prev a u hu
    w.arrivals.length + (unseen B u).card ≤ (unseen B t).card := by
  let w := walk prev a u hu
  let f (i : Fin w.arrivals.length) := (w.arrivals.get i).1
  have spec (i) := w.evidence (w.arrivals.get i) (List.get_mem _ i)
  have fresh (i : Fin w.arrivals.length) : f i ∈ unseen B t \ unseen B u := by
    have hm := List.get_mem w.arrivals i
    have hne : a.line ≠ f i := fun e => (w.begins _ hm).ne (congrArg Prod.fst e.symm)
    refine Finset.mem_sdiff.mpr ⟨mem_unseen.mpr ⟨(spec i).1,?_⟩,?_⟩
    · intro z hz active
      exact (changed_ne_previous (show B ⊆ B from fun _ h => h) hz (walk_arrives_later prev a _ hu _ hm).le active
        a.rightActive (spec i).2 a.stored (spec i).1 hne) rfl
    · intro mem; exact (mem_unseen.mp mem).2 _ (w.times _ hm) (spec i).2
  have inj : Function.Injective f := by
    intro i j he
    have same : (f i).1 = (f j).1 := congrArg Prod.fst he
    have ord (k l : Fin w.arrivals.length) (lt : k < l) : (f l).1 < (f k).1 :=
      List.pairwise_iff_getElem.mp w.ordered _ _ k.isLt l.isLt lt
    exact le_antisymm (le_of_not_gt (fun h => (ord j i h).ne same))
      (le_of_not_gt (fun h => (ord i j h).ne same.symm))
  let target := unseen B t \ unseen B u
  let map (i : Fin w.arrivals.length) : target := ⟨f i,fresh i⟩
  have card := Fintype.card_le_of_injective map (fun i j h => inj (congrArg Subtype.val h))
  have sub := unseen_mono (show B ⊆ B from fun _ h => h) hu
  have hh : w.arrivals.length ≤ (unseen B t).card - (unseen B u).card := by
    simpa [target,Finset.card_sdiff_of_subset sub] using card
  have := Finset.card_le_card sub
  change w.arrivals.length + (unseen B u).card ≤ (unseen B t).card
  omega

theorem expired_hop {B : Finset Point} (prev : ∀ p ∈ upperVertices B, Previous B p) {t u}
    (a : RightAnswer B t) (hu : t ≤ u) (expired : a.expires ≤ ↑u) :
    1 ≤ (walk prev a u hu).arrivals.length := by
  rw [walk,dite_eq_right (not_lt_of_ge expired)]
  split
  next least _ => simp [forever_of_first a least] at expired
  next q adj _ => simp [Walk.step]

end DCH.Kinetic
