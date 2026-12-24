module

public import DCH.Merger.MarkerDensity
public import DCH.Merger.HistoricalShape
public import DCH.Merger.SecondPhaseReserve
import Mathlib.Tactic

/-! Bound the part of the phase-II outer array that was outside even
before the edit. A former forward cell contributes no such open column.
A former reversed streak has genuine equality markers at both ends, so
aggressive spacing bounds its columns by its old markers. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
open scoped Classical
variable {S V : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "Prior" => discretize V G
local notation "D" => discretize S K

theorem span_between {R : Finset Point} {p q : Point} (first : p∈upperClosure R) (last : q∈upperClosure R) {x : ℝ}
    (range : x∈Icc p.1 q.1) : Spans (UpperChain R) x := by
  obtain ⟨a,ha,le⟩ := (closure_iff_roof.mp first).1.1
  obtain ⟨b,hb,ge⟩ := (closure_iff_roof.mp last).1.2
  exact ⟨⟨a,ha,le.trans range.1⟩,⟨b,hb,range.2.trans ge⟩⟩

theorem inner_between {R : Finset Point} {p q : Point} (first : p∈upperClosure R) (last : q∈upperClosure R) {x : ℝ}
    (range : x∈Ioo p.1 q.1) : InnerSpan (UpperChain R) x := by
  obtain ⟨a,ha,le⟩ := (closure_iff_roof.mp first).1.1
  obtain ⟨b,hb,ge⟩ := (closure_iff_roof.mp last).1.2
  exact ⟨⟨a,ha,le.trans_lt range.1⟩,⟨b,hb,range.2.trans_le ge⟩⟩

theorem endpoint_inner (p : Old) : p.point∈upperClosure S := by
  cases p with
  | equality e => exact e.inner
  | selected c => exact c.rays.vertex.1

theorem endpoint_outer (p : Old) : p.point∈upperClosure V := by
  have h := endpoint_mem p
  rw [discretize_exact] at h
  exact (mem_clippedRegion.mp h).1

theorem forward_below {p q : Old} (sound : (Band.normal p q).Sound Prior)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) {v : Point} (inside : v∈upperClosure S)
    (pos : v.1∈Ioo p.point.1 q.point.1) : v∈interior (upperClosure V) := by
  have below (x : ℝ) (range : x∈Icc p.point.1 q.point.1) : roof (UpperChain S) x≤roof (UpperChain V) x := by
    have r : (x,roof (UpperChain Prior) x)∈upperClosure Prior :=
      closure_iff_roof.mpr ⟨span_between (endpoint_mem p) (endpoint_mem q) range,le_rfl⟩
    rw [discretize_exact] at r
    exact (sound.2 x range).trans (closure_iff_roof.mp (mem_clippedRegion.mp r).1).2
  have spS := inner_between (endpoint_inner p) (endpoint_inner q) pos
  have spV := inner_between (endpoint_outer p) (endpoint_outer q) pos
  have less := below _ (Ioo_subset_Icc_self pos)
  have low := (closure_iff_roof.mp inside).2
  by_contra out
  have ge : roof (UpperChain V) v.1≤v.2 := le_of_not_gt (fun h => out (interior_iff_roof.mpr ⟨spV,h⟩))
  have mem : v∈upperClosure V := closure_iff_roof.mpr
    ⟨span_between (endpoint_outer p) (endpoint_outer q) (Ioo_subset_Icc_self pos),low.trans less⟩
  exact no_interior_meeting gp dis below pos spS spV
    ⟨subset_closure inside,fun h => (interior_iff_roof.mp h).2.not_ge (less.trans ge)⟩ ⟨subset_closure mem,out⟩

theorem old_forward_zero {p q : Old} (sound : (Band.normal p q).Sound Prior)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) :
    formerlyOutside (UpperChain D) V p.point.1 q.point.1=0 := by
  apply List.countP_eq_zero.mpr
  intro z hz yes
  have both : z.1∈Ioo p.point.1 q.point.1 ∧ z∉interior (upperClosure V) := of_decide_eq_true yes
  have vert := (mem_upperChain.mp hz).1
  rw [discretize_exact] at vert
  exact both.2 (forward_below sound gp dis (mem_clippedRegion.mp vert).1 both.1)

theorem outside_mono (L : List Point) (V : Finset Point) {l m r : ℝ} (left : l≤m) (right : m≤r) :
    formerlyOutside L V l m+formerlyOutside L V m r ≤ formerlyOutside L V l r :=
  by
    induction L with
    | nil => rfl
    | cons x xs ih =>
      unfold formerlyOutside at ih ⊢
      simp only [List.countP_cons,decide_eq_true_eq]
      split_ifs <;> first | omega | grind

theorem outside_cut (L : List Point) (sort : L.Pairwise fun a b => a.1<b.1) (V : Finset Point) (l m r : ℝ) :
    formerlyOutside L V l r≤formerlyOutside L V l m+formerlyOutside L V m r+1 := by
  let exactCol (z : Point) := decide (z.1=m)
  have one : L.countP exactCol≤1 := by
    rw [List.countP_eq_length_filter]
    have nd : (L.filter exactCol).Pairwise (fun a b => a.1<b.1) := sort.filter _
    generalize heq : L.filter exactCol=xs at nd ⊢
    cases xs with
    | nil => simp
    | cons x xs =>
      cases xs with
      | nil => simp
      | cons y ys =>
        have eq (z : Point) (mem : z∈x::y::ys) : z.1=m := by
          have hit : z∈L.filter exactCol := heq ▸ mem
          exact of_decide_eq_true (show decide (z.1=m)=true from (List.mem_filter.mp hit).2)
        exact ((List.pairwise_cons.mp nd).1 y (by simp)).ne ((eq x (by simp)).trans (eq y (by simp)).symm) |>.elim
  have count (xs : List Point) : formerlyOutside xs V l r≤formerlyOutside xs V l m+formerlyOutside xs V m r+xs.countP exactCol := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold formerlyOutside at ih ⊢
      simp only [List.countP_cons,exactCol,decide_eq_true_eq]
      split_ifs <;> first | omega | grind
  have := count L
  omega

def Sites.reverseMarkers {p q : Old} (E : Finset Point) : Sites table p q → ℕ
  | .done _ => 0
  | .step (.forward ..) s => s.reverseMarkers E
  | .step (.reverse e f ..) s => SpliceView.markerCount E e.point.1 f.point.1+s.reverseMarkers E

def forwardZone (S V : Finset Point) (G : Finset Shortcut) : Set ℝ :=
  {x | roof (UpperChain S) x ≤ roof (UpperChain (discretize V G)) x}

def reverseZone (S V : Finset Point) (G : Finset Shortcut) : Set ℝ :=
  {x | roof (UpperChain (discretize V G)) x < roof (UpperChain S) x}

/-- The density charge ever needs markers only at the two ends of a
strict reversed interval. A forward-only boundary need not have a
resident reverse record. -/
def ReverseMarks (S V : Finset Point) (G : Finset Shortcut) (E : Finset Point) : Prop :=
  ∀ e f : EdgeEquality S V G, e.point.1<f.point.1 →
    (∀x∈Ioo e.point.1 f.point.1, roof (UpperChain (discretize V G)) x < roof (UpperChain S) x) →
    e.point∈E ∧ f.point∈E

theorem Sites.old_columns {p q : Old} (s : Sites table p q) {E : Finset Point} (spacing : SpliceView.SpacedOn S K E (reverseZone S V G))
    (marks : ReverseMarks S V G E)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V) :
    formerlyOutside (UpperChain D) V p.point.1 q.point.1 ≤ 5*s.reverseMarkers E+5*s.cuts.length := by
  induction s with
  | done p =>
    simp [formerlyOutside,Sites.reverseMarkers,Sites.cuts]
  | @step p q r c tail ih =>
    have bound := outside_cut (UpperChain D) (upperChain_increasing D) V p.point.1 q.point.1 r.point.1
    cases c with
    | forward p q a sound width =>
      have zero := old_forward_zero (K:=K) sound gp dis
      simp only [Sites.reverseMarkers,Sites.cuts,List.length_cons]
      omega
    | reverse e f width old =>
      obtain ⟨left,right⟩ := marks e f width old
      have n := SpliceView.density_columns_on spacing e.point.1 f.point.1 (fun x hx => old x hx) ⟨e.point,left,le_rfl⟩ ⟨f.point,right,le_rfl⟩
      have sub : formerlyOutside (UpperChain D) V e.point.1 f.point.1 ≤ openColumns (UpperChain D) e.point.1 f.point.1 := by
        apply List.countP_mono_left
        simp only [decide_eq_true_eq]; exact fun _ _ h => h.1
      simp only [Sites.reverseMarkers,Sites.cuts,List.length_cons,SiteEnd.point] at bound ih ⊢
      omega

end DCH.Merger.Historical
