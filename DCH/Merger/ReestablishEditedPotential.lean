module

public import DCH.Merger.ReestablishOpenCredit
import Mathlib.Tactic

/-! Settle the edited chain's per-input credit when the source hull
changes and the opposite hull is stationary. All fresh input charges
belong to the actual packet. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set
open scoped Classical
variable {S V T : Finset Point} {v : SpliceView}

theorem SpliceView.Valid.new_inputs (edit : v.Valid V T) : T \ V ⊆ v.fresh.toFinset := by
  intro z m
  obtain ⟨now,old⟩ := Finset.mem_sdiff.mp m
  have after := (edit.after.inputs z).mpr now
  have before := mt (edit.before.inputs z).mp old
  simp only [SpliceView.newList,SpliceView.oldList,List.mem_append,List.mem_singleton] at after before
  apply List.mem_toFinset.mpr
  tauto

theorem edited_phase_le (old new : Finset Point) (csp : ℕ) (shrunk : upperClosure T⊆upperClosure V)
    (retained : ∀ z∈T, z∈old → z∈interior (upperClosure S) → z∈new) (z : Point) (oldMem : z∈V) :
    (phase T S new z).credit csp≤(phase V S old z).credit csp := by
  by_cases now : z∈T
  swap
  · simp only [phase,now,not_false_eq_true,↓reduceIte,Phase.credit,Nat.zero_le]
  by_cases inside : z∈interior (upperClosure S)
  · simp only [phase,oldMem,now,inside,not_true_eq_false,↓reduceIte]
    by_cases was : z∈old
    · simp only [was,retained z now was inside,↓reduceIte,le_rfl]
    · simp only [was,↓reduceIte]; split <;> simp [Phase.credit]
  · by_cases vis : z∈upperVertices (V∪S : Finset Point)
    · have next := upperVertex_persists (upperClosure_union_mono shrunk (Subset.rfl : upperClosure S⊆_)) vis (Finset.mem_union_left S now)
      simp only [phase,oldMem,now,inside,not_true_eq_false,↓reduceIte,vis,next,le_rfl]
    · simp only [phase,oldMem,now,inside,not_true_eq_false,↓reduceIte,vis]; split <;> simp [Phase.credit]

theorem settle_edited (edit : v.Valid V T) (shrunk : upperClosure T⊆upperClosure V) (old new selected : Finset Point) (csp : ℕ)
    (retained : ∀ z∈T, z∈old → z∈interior (upperClosure S) → z∈new) :
    (∑ z∈T, (phase T S new z).credit csp)+
      (∑ z∈selected∩V, ((phase V S old z).credit csp-(phase T S new z).credit csp)) ≤
      (∑ z∈V, (phase V S old z).credit csp)+(csp+3)*v.fresh.length := by
  let n z := (phase T S new z).credit csp
  let before z := (phase V S old z).credit csp
  let drop z := before z-n z
  have subset : selected∩V⊆V := Finset.inter_subset_right
  have oldBank : (∑ z∈V, n z)+(∑ z∈selected∩V,drop z)≤∑ z∈V, before z := calc
    _ ≤ (∑ z∈V,n z)+(∑ z∈V,drop z) := Nat.add_le_add_left (Finset.sum_le_sum_of_subset_of_nonneg subset (by intros; omega)) _
    _ = ∑ z∈V,before z := by
      rw [←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl (fun z hz => by have h := edited_phase_le old new csp shrunk retained z hz; dsimp [n,before,drop]; omega)
  have incr : (∑ z∈T \ V,n z)≤(csp+3)*v.fresh.length := calc
    _ ≤ ∑ _z∈T \ V,(csp+3) := Finset.sum_le_sum (fun z _ => by dsimp only [n]; cases phase T S new z <;> simp [Phase.credit])
    _ = (csp+3)*(T \ V).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ ((Finset.card_le_card (SpliceView.Valid.new_inputs edit)).trans (List.toFinset_card_le _))
  have sub : T ⊆ V ∪ (T \ V) := by intro z h; by_cases old : z∈V <;> simp [old,h]
  have add := Finset.sum_le_sum_of_subset_of_nonneg (f:=n) sub (by intros; omega)
  have apart : Disjoint V (T \ V) := Finset.disjoint_left.mpr (fun z h m => (Finset.mem_sdiff.mp m).2 h)
  rw [Finset.sum_union apart] at add
  change (∑ z∈T,n z)+(∑ z∈selected∩V,drop z)≤(∑ z∈V,before z)+(csp+3)*v.fresh.length
  omega

end DCH.Merger.Historical
