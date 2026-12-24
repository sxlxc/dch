module

public import DCH.Merger.SecondPhaseExpenses
import Mathlib.Tactic

/-! Distinguish previously outside clipped columns from fresh exposures
in the actual reversed streaks. Below the former outer boundary every
clipped extreme point is a true input vertex, and a fresh exposure releases
at least one unit of its input phase potential. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
open scoped Classical
variable {S T U V : Finset Point} {H K : Finset Shortcut}
local notation "D" => discretize S K

theorem inside_original {z : Point} (cuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (clip : z∈upperVertices D) (prior : z∈interior (upperClosure V)) : z∈upperVertices S := by
  have eq (p : Point) (hp : p∈interior (upperClosure V)) : p∈clippedRegion (upperClosure S) K ↔ p∈upperClosure S :=
    (clipped_classification cuts (interior_subset hp)).1
  unfold upperVertices at clip ⊢
  rw [discretize_exact] at clip
  exact SpliceView.convex_local_extreme (convex_upperClosure S) isOpen_interior prior eq clip

theorem exposed_credit (old new : Finset Point) (csp : ℕ) {z : Point} (mem : z∈S) (prior : z∈interior (upperClosure V))
    (now : z∉interior (upperClosure T)) : 1≤phaseDrop S V T old new csp z := by
  simp only [phaseDrop,phase,mem,prior,now,↓reduceIte,not_true_eq_false]
  split_ifs <;> simp [Phase.credit]

def formerlyOutside (L : List Point) (V : Finset Point) (l r : ℝ) : ℕ :=
  L.countP fun z => decide (z.1∈Ioo l r ∧ z∉interior (upperClosure V))

def reverseOutside (L : List Point) (V : Finset Point) : SiteBand S T H → ℕ
  | .reversed a b => formerlyOutside L V a.column b.column
  | .ordinary _ => 0

theorem reserve_columns (cuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S)) (l r : ℝ)
    (polarity : ∀ x∈Ioo l r, roof (UpperChain T) x<roof (UpperChain D) x) (old new : Finset Point) (csp : ℕ) :
    openColumns (UpperChain D) l r ≤ formerlyOutside (UpperChain D) V l r+
      intervalWeight S (phaseDrop S V T old new csp) l r := by
  let L := UpperChain D
  let fresh := L.filter fun z => decide (z.1∈Ioo l r ∧ z∈interior (upperClosure V))
  have split (xs : List Point) : openColumns xs l r = formerlyOutside xs V l r+
      (xs.filter fun z => decide (z.1∈Ioo l r ∧ z∈interior (upperClosure V))).length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold openColumns formerlyOutside at ih ⊢
      simp only [List.countP_cons,List.filter_cons,decide_eq_true_eq]
      split_ifs
      all_goals try simp only [List.length_cons]
      all_goals first | omega | grind
  have info {z : Point} (mem : z∈fresh) : z∈upperVertices D ∧ z.1∈Ioo l r ∧ z∈interior (upperClosure V) := by
    obtain ⟨a,b⟩ := List.mem_filter.mp mem
    exact ⟨mem_upperChain.mp a,of_decide_eq_true b⟩
  have nd : fresh.Nodup := ((upperChain_increasing D).imp (fun h eq => h.ne (congrArg Prod.fst eq))).filter _
  have sub : fresh.toFinset⊆S := by
    intro z hz
    obtain ⟨vertex,_,prior⟩ := info (List.mem_toFinset.mp hz)
    exact upperVertices_subset _ (inside_original cuts vertex prior)
  have pay {z : Point} (mem : z∈fresh.toFinset) : 1≤(if z.1∈Ioo l r then phaseDrop S V T old new csp z else 0) := by
    obtain ⟨vertex,range,prior⟩ := info (List.mem_toFinset.mp mem)
    have upper := RoofSite.vertex_height vertex
    have pol := polarity z.1 range
    have now : z∉interior (upperClosure T) := fun h => (interior_iff_roof.mp h).2.not_ge (upper.trans_gt pol).le
    simp only [range,↓reduceIte]
    exact exposed_credit old new csp (sub mem) prior now
  let w (v : Point) := if v.1∈Ioo l r then phaseDrop S V T old new csp v else 0
  have budget : fresh.toFinset.card ≤ intervalWeight S (phaseDrop S V T old new csp) l r := calc
    _ = ∑ _ ∈ fresh.toFinset, 1 := by simp
    _ ≤ ∑ v ∈ fresh.toFinset, w v := Finset.sum_le_sum (fun _ hv => pay hv)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg sub (by intros; omega)
  have size : fresh.toFinset.card=fresh.length := List.toFinset_card_of_nodup nd
  change openColumns L l r≤formerlyOutside L V l r+_
  have actual : openColumns L l r=formerlyOutside L V l r+fresh.length := split L
  omega

theorem second_reserve {l r : ℝ} {F : List (SiteBand S T H)} (tile : SiteBand.Tiling U l r F)
    (forward : RoofSite S T U H l r) (reverse : RoofSite T S D K l r)
    (cuts : ∀ h∈H, h.Local (upperClosure S) (upperClosure T)) (revCuts : ∀ k∈K, k.Local (upperClosure T) (upperClosure S))
    (oldCuts : ∀ k∈K, k.Local (upperClosure V) (upperClosure S))
    (span : ∀ x∈Icc l r, InnerSpan (UpperChain S) x)
    (old new : Finset Point) (csp : ℕ) :
    (F.map (SiteBand.reverseColumns (UpperChain D))).sum ≤ (F.map (reverseOutside (UpperChain D) V)).sum+
      intervalWeight S (phaseDrop S V T old new csp) l r := by
  induction tile with
  | nil => simp
  | @cons b r F sound width rest ih =>
    have back := ih (forward.restrict width.le le_rfl) (reverse.restrict width.le le_rfl)
      (fun x hx => span x ⟨width.le.trans hx.1,hx.2⟩)
    have head : b.reverseColumns (UpperChain D)≤reverseOutside (UpperChain D) V b+intervalWeight S (phaseDrop S V T old new csp) b.lo b.hi := by
      cases b with
      | ordinary => simp [SiteBand.reverseColumns,reverseOutside]
      | reversed a b =>
        apply reserve_columns oldCuts a.column b.column _ old new csp
        intro x hx
        have range : x∈Icc a.column r := ⟨hx.1.le,hx.2.le.trans rest.span⟩
        exact reverse_polarity forward reverse cuts revCuts (span x range) range (sound.2.2 x hx)
    have budget := weight_split S (phaseDrop S V T old new csp) width.le rest.span
    simp only [List.map_cons,List.sum_cons]
    omega

end DCH.Merger.Historical
