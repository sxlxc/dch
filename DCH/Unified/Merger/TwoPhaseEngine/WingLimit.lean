module
public import DCH.Unified.Merger.TwoPhaseEngine.WingMarkers
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


open Set SpliceView
variable {V T E : Finset Point} {H : Finset Shortcut} {A : Set ℝ} {lo hi : ℝ}

theorem project_spacing (sp : SpacedOn V H E A) : SpacedOn V H (E.image projectX) A := by
  intro a ha b hb c hc d hd e he ab bc cd de inside left right
  obtain ⟨l,ml,le⟩ := left
  obtain ⟨u,mu,rfl⟩ := Finset.mem_image.mp ml
  obtain ⟨r,mr,ge⟩ := right
  obtain ⟨v,mv,rfl⟩ := Finset.mem_image.mp mr
  obtain ⟨z,mz,bound⟩ := sp a ha b hb c hc d hd e he ab bc cd de inside
    ⟨u,mu,le⟩ ⟨v,mv,ge⟩
  exact ⟨_,Finset.mem_image_of_mem _ mz,bound⟩

def WingLimit (T : Finset Point) (H : Finset Shortcut) (lo hi : ℝ) :=
  ∀ ys : List Point, ys.Pairwise (fun a b => a.1 < b.1) →
    (∀ z ∈ ys, z ∈ ClippedChain T H ∧ z.1 ∈ Icc lo hi) → ys.length ≤ 16

private theorem one_column {ys : List Point} (ord : ys.Pairwise (fun a b => a.1 < b.1))
    (x : ℝ) : (ys.filter fun a => decide (a.1 = x)).length ≤ 1 := by
  have nd : ys.Nodup := ord.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  rw [←List.toFinset_card_of_nodup (nd.filter _)]
  apply Finset.card_le_one.mpr
  intro a ha b hb
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq] at ha hb
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp ha.1
  obtain ⟨j,hj,ej⟩ := List.mem_iff_getElem.mp hb.1
  have eq := ha.2.trans hb.2.symm
  rw [←ei,←ej] at eq ⊢
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ((List.pairwise_iff_getElem.mp ord i j hi hj lt).ne eq).elim
  · rfl
  exact ((List.pairwise_iff_getElem.mp ord j i hj hi gt).ne eq.symm).elim

/-- The two extra columns account for both endpoints of the closed wing. -/
theorem wing_limit {v : SpliceView} (edit : v.Valid V T) (sp : SpacedOn V H E A)
    (region : Ioo lo hi ⊆ A) (off : ∀ x ∈ Ioo lo hi, v.Outside x)
    (left : ∃ z ∈ E, z.1 ≤ lo) (right : ∃ z ∈ E, hi ≤ z.1)
    (marks : markerCount (E.image projectX) lo hi ≤ 2) : WingLimit T H lo hi := by
  intro ys ord points
  let mid := ys.filter fun z => decide (z.1 ∈ Ioo lo hi)
  have info (z) (m : z ∈ mid) : z ∈ ys ∧ z.1 ∈ Ioo lo hi := by simpa [mid] using m
  obtain ⟨l,ml,le⟩ := left
  obtain ⟨r,mr,ge⟩ := right
  have inside := marker_density_on (project_spacing sp) mid region (ord.filter _)
    (fun z m => (info z m).2)
    (fun z m => (edit.outside_vertex H (off _ (info z m).2)).mpr (points z (info z m).1).1)
    ⟨_,Finset.mem_image_of_mem _ ml,le⟩ ⟨_,Finset.mem_image_of_mem _ mr,ge⟩
  have nd : ys.Nodup := ord.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  have n := list_size (ys:=(ys.filter fun z => decide (z.1 = lo)) ++ mid ++
    (ys.filter fun z => decide (z.1 = hi))) nd (by
      intro z m
      obtain ⟨_,a,b⟩ := points z m
      rcases a.eq_or_lt with eq|lt
      · simp [m,eq.symm]
      rcases b.eq_or_lt with eq|gt
      · simp [m,eq]
      simp [mid,m,lt,gt])
  simp only [List.length_append] at n
  have := one_column ord lo
  have := one_column ord hi
  omega

end DCH.Unified.Merger.TwoPhaseEngine
