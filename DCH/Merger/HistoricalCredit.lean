module

public import DCH.Merger.HistoricalRestoration
public import DCH.Merger.SpliceRepairCost
import Mathlib.Tactic

/-! Localize the unchanged chain's phase decrease to actual historical
forward cells. The skipped reverse streaks contain vertices that may
already have been exposed before this call and yield no new charge. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay
open scoped Classical
variable {S T U V : Finset Point} {H G : Finset Shortcut} {table : CandidateTable S}
local notation "Old" => SiteEnd S V G
local notation "Prior" => discretize V G

def intervalWeight (S : Finset Point) (weight : Point → ℕ) (l r : ℝ) : ℕ :=
  ∑ v∈S, if v.1∈Ioo l r then weight v else 0

theorem weight_split (S : Finset Point) (weight : Point → ℕ) {l m r : ℝ} (left : l≤m) (right : m≤r) :
    intervalWeight S weight l m+intervalWeight S weight m r ≤ intervalWeight S weight l r := by
  unfold intervalWeight
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v _
  simp only [mem_Ioo]
  split_ifs <;> first | omega | grind

def phaseDrop (S V T old new : Finset Point) (csp : ℕ) (v : Point) : ℕ :=
  (phase S V old v).credit csp-(phase S T new v).credit csp

theorem settle (S T V old new : Finset Point) (csp : ℕ) (l r : ℝ)
    (shrink : upperClosure T⊆upperClosure V)
    (survive : ∀ v∈S, v∈old → v∈interior (upperClosure T) → v∈new) :
    (∑ v∈S, (phase S T new v).credit csp)+intervalWeight S (phaseDrop S V T old new csp) l r ≤
      ∑ v∈S, (phase S V old v).credit csp := by
  unfold intervalWeight
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro v hv
  have base := phase_not_increased old new csp shrink survive v hv
  unfold phaseDrop
  split <;> omega

theorem column_split (L : List Point) {l m r : ℝ} (left : l≤m) (right : m≤r) :
    openColumns L l m+openColumns L m r≤openColumns L l r := by
  simpa only [openColumns,and_true] using split_count L Prod.fst (fun _ => True) l m r left right

theorem endpoint_mem (p : Old) : p.point∈upperClosure Prior := by
  rw [discretize_exact]
  cases p with
  | selected c => exact interior_subset c.inside
  | equality e =>
    rw [←discretize_exact]
    have face := e.facing
    rw [←discretize_exact] at face
    exact (isClosed_upperClosure Prior).closure_eq ▸ face.1

theorem former_interior {p q : Old} (sound : (Band.normal p q).Sound Prior)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (v : Point) (vertex : v∈upperVertices S) (range : v.1∈Ioo p.point.1 q.point.1) :
    v∈interior (upperClosure V) := by
  have ls := (closure_iff_roof.mp (endpoint_mem p)).1.1
  have rs := (closure_iff_roof.mp (endpoint_mem q)).1.2
  obtain ⟨a,ha,al⟩ := ls
  obtain ⟨b,hb,rb⟩ := rs
  have sp : Spans (UpperChain Prior) v.1 :=
    ⟨⟨a,ha,al.trans range.1.le⟩,⟨b,hb,range.2.le.trans rb⟩⟩
  have inside : v∈upperClosure Prior := closure_iff_roof.mpr ⟨sp,(RoofSite.vertex_height vertex).le.trans (sound.2 _ (Ioo_subset_Icc_self range))⟩
  rw [discretize_exact] at inside
  have member := (mem_clippedRegion.mp inside).1
  have avoid := no_partner_boundary gp (upperVertices_subset _ vertex) (Finset.disjoint_left.mp dis (upperVertices_subset _ vertex))
  exact not_not.mp (fun outside => avoid ⟨subset_closure member,outside⟩)

theorem local_bank {W : EdgeWindows S U} {p q : Old} {F : List (PhaseEvent S T H)}
    (log : DispatchLog W p.point.1 q.point.1 F) (model : RoofSite S T U H p.point.1 q.point.1)
    (cuts : ∀ h∈H, h.Local (upperClosure S) (upperClosure T)) (old new : Finset Point) (csp : ℕ)
    (sound : (Band.normal p q).Sound Prior) (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (none_ : ∀ v∈upperVertices S, v.1∈Ioo p.point.1 q.point.1 → v∉old)
    (keep : PhaseEvent.selections F⊆new) :
    (dispatchReserve S U p.point.1 q.point.1 F).card*csp ≤ intervalWeight S (phaseDrop S V T old new csp) p.point.1 q.point.1 := by
  let R := dispatchReserve S U p.point.1 q.point.1 F
  have sub (v : Point) (mem : v∈R) := mem_vertexFinset.mp (Finset.mem_filter.mp mem).1
  have pay (v : Point) (mem : v∈R) : csp≤phaseDrop S V T old new csp v := by
    have vt := sub v mem
    have hv := Finset.mem_sdiff.mpr ⟨mem,none_ v vt (Finset.mem_filter.mp mem).2.1⟩
    have := log.charge_vertex model cuts old new csp (former_interior sound gp dis) keep v hv
    unfold phaseDrop
    omega
  have amount : (∑ v∈S, (if v∈R then csp else 0))=R.card*csp := by
    rw [←Finset.sum_filter]
    have eq : S.filter (fun v => v∈R)=R := Finset.ext (fun z => by simp; exact fun hz => upperVertices_subset _ (sub z hz))
    simp [eq]
  change R.card*csp ≤ _
  rw [←amount]
  apply Finset.sum_le_sum
  intro v _
  by_cases mem : v∈R
  · simp only [mem,(Finset.mem_filter.mp mem).2.1,↓reduceIte]; exact pay v mem
  · simp [mem]

end DCH.Merger.Historical
