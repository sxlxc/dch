module

public import DCH.Unified.Merger.MergerReplace.Ledger
public import DCH.Merger.HistoricalCredit
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerCharges
open DCH.Merger DCH.Merger.Physical BridgeCode MergerReplace CertRefine
open scoped Classical

variable {I : Inputs} {side : Bool} {p : Point} {L : List Point} {old new : Finset Point}
local notation "J" => I.replace side p L


/-- The full support of strict, non-packet decreases for one source. -/
def drops (I K : Inputs) (L : List Point) (old new : Finset Point) (g : Bool) :=
  (I.side g).toFinset.filter fun x => x ∉ L ∧ departureCredit I K g old new factor x

variable {K : Inputs} {g : Bool} {x : Point}

theorem mem_drops : x ∈ drops I K L old new g ↔
    x ∉ L ∧ departureCredit I K g old new factor x := by
  rw [drops, Finset.mem_filter]
  refine and_iff_right_of_imp fun h => ?_
  by_contra absent
  have fall := h.2
  unfold departureCredit at fall
  rw [phase, phase, ite_eq_left absent] at fall
  exact Nat.not_succ_le_zero _ fall

theorem drops_charges : Ledger.Charges I K L old new g (drops I K L old new g) :=
  fun _ h => mem_drops.mp h

/-- Also support clients requiring disjoint *coordinates*. The left
occurrence gets priority if both tags decrease at the same point. -/
theorem disjoint_charges :
    ∃ A B, Ledger.Charges I K L old new false A ∧ Ledger.Charges I K L old new true B ∧
      Disjoint A B ∧ A.card + B.card =
        (drops I K L old new false ∪ drops I K L old new true).card := by
  let a := drops I K L old new false
  let b := drops I K L old new true
  have sep : Disjoint a (b \ a) := Finset.disjoint_left.mpr fun _ m n =>
    (Finset.mem_sdiff.mp n).2 m
  refine ⟨a,b \ a,drops_charges,fun _ m => drops_charges _ (Finset.mem_sdiff.mp m).1,sep,?_⟩
  rw [← Finset.card_union_of_disjoint sep, Finset.union_sdiff_self_eq_union]

theorem fixed (I : Inputs) (side : Bool) (p : Point) (L : List Point) :
    (I.replace side p L).side (!side) = I.side (!side) := by cases side <;> rfl

theorem preserves_of_passes
    (stationary : ∀ x ∈ (I.side (!side)).toFinset, x ∈ old →
      x ∈ interior (upperClosure ((J).side side).toFinset) → x ∈ new)
    (edited : ∀ x ∈ ((J).side side).toFinset, x ∈ old → x ∈ new) :
    PreservesSelections I J old new := by
  intro g x before after_ prior inside
  by_cases eq : g = side
  · subst g
    exact edited _ (List.mem_toFinset.mpr after_) prior
  have flip : g = !side := by cases g <;> cases side <;> simp_all
  subst g
  rw [Bool.not_not] at inside
  exact stationary _ (List.mem_toFinset.mpr before) prior inside

private theorem visible_credit {P : Inputs} (sel : Finset Point)
    (m : x ∈ P.side g) (v : x ∈ upperVertices P.points) :
    ownerCredit P g sel factor x = 1 := by
  have out : x ∉ interior (upperClosure (P.side (!g)).toFinset) := by
    intro h
    have sub : ((P.side (!g)).toFinset : Set Point) ⊆ P.points :=
      fun _ a => Tie.side_in (List.mem_toFinset.mp a)
    have ht := (Overlay.interior_iff_roof.mp (interior_mono (upperClosure_mono sub) h)).2
    exact ht.ne (RoofSite.vertex_height v)
  unfold ownerCredit phase
  rw [ite_eq_right (not_not.mpr (List.mem_toFinset.mpr m)),ite_eq_right out,side_union,ite_eq_left v]
  rfl

/-- The surviving copy of a shared exposed pivot is still visible and
has exactly one unit, independently of either selection set. -/
theorem shared_credit (edit : LegalReplace I side p L) (shared : p ∈ I.left ∧ p ∈ I.right)
    (old new : Finset Point) :
    ownerCredit J (!side) new factor p = 1 ∧ ownerCredit I (!side) old factor p = 1 := by
  have was : p ∈ I.side (!side) := by cases side; exacts [shared.2,shared.1]
  have now : p ∈ (J).side (!side) := by rw [fixed]; exact was
  have v := mem_upperChain.mp edit.exposed
  exact ⟨visible_credit new now (upperVertex_persists edit.union_shrinks v (Tie.side_in now)),
    visible_credit old was v⟩

def bank (I : Inputs) (old : Finset Point) (g : Bool) :=
  ∑ x ∈ (I.side g).toFinset, ownerCredit I g old factor x

/-- The converse estimate to ledger payment. A phase sum can lose at
most 40 per decreasing occurrence or packet point. -/
theorem drop_bound (I K : Inputs) (L : List Point) (old new : Finset Point) (g : Bool) :
    (∑ x ∈ (I.side g).toFinset, (ownerCredit I g old factor x - ownerCredit K g new factor x))
      ≤ 40 * ((drops I K L old new g).card + L.length) := by
  let U := drops I K L old new g ∪ L.toFinset
  have comparison (x : Point) (_ : x ∈ (I.side g).toFinset) :
      ownerCredit I g old factor x - ownerCredit K g new factor x ≤
        if x ∈ U then 40 else 0 := by
    split
    · apply (Nat.sub_le ..).trans
      unfold ownerCredit
      cases phase (I.side g).toFinset (I.side (!g)).toFinset old x <;> decide
    next out =>
      apply Nat.le_of_eq
      apply Nat.sub_eq_zero_of_le
      by_contra! lt
      have prior : x ∉ L := fun m => out (Finset.mem_union_right _ (List.mem_toFinset.mpr m))
      exact out (Finset.mem_union_left _ (mem_drops.mpr ⟨prior,lt⟩))
  apply (Finset.sum_le_sum comparison).trans
  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
  apply Nat.mul_le_mul_left
  have sub : (I.side g).toFinset.filter (· ∈ U) ⊆ U := fun _ m => (Finset.mem_filter.mp m).2
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le ..).trans
    (Nat.add_le_add_left (List.toFinset_card_le _) _))

theorem bank_bound (I K : Inputs) (L : List Point) (old new : Finset Point) (g : Bool) :
    bank I old g ≤ bank K new g + 40 * ((drops I K L old new g).card + L.length) := by
  let s := (I.side g).toFinset
  let t := (K.side g).toFinset
  have total : (∑ x ∈ s, ownerCredit K g new factor x) ≤ bank K new g := by
    have eq : (∑ x ∈ t, ownerCredit K g new factor x) =
        ∑ x ∈ s ∪ t, ownerCredit K g new factor x := by
      apply Finset.sum_subset Finset.subset_union_right
      intro x _ out
      simp [ownerCredit,phase,show x ∉ (K.side g).toFinset from out,Phase.credit]
    unfold bank
    rw [eq]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (by intros; omega)
  apply le_trans _ (Nat.add_le_add total (drop_bound I K L old new g))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => by omega

/-- In particular this consumes the interval term in Historical.Sites.cut_columns. -/
theorem outer_weight
    (old new : Finset Point) (l r : ℝ) :
    Historical.intervalWeight (I.side (!side)).toFinset
      (Historical.phaseDrop (I.side (!side)).toFinset (I.side side).toFinset
        ((J).side side).toFinset old new factor) l r ≤
      40 * ((drops I J L old new (!side)).card + L.length) := by
  apply le_trans _ (drop_bound I J L old new (!side))
  unfold Historical.intervalWeight Historical.phaseDrop ownerCredit
  rw [fixed, Bool.not_not]
  exact Finset.sum_le_sum fun _ _ => by split <;> omega

end DCH.Unified.Merger.MergerCharges
