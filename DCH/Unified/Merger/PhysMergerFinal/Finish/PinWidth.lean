module
public import DCH.Unified.Merger.TwoPhaseEngine.Wings
public import DCH.Unified.Merger.TwoPhaseEngine.Zones
public import DCH.Unified.Merger.PhysMergerFinal.Selective.Density
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.PinUndo
open TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical

variable {D : Directory} {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {f : Heap} {s : Opening.Mem} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f}

open Set SpliceView
variable {V T E : Finset Point} {H : Finset Shortcut} {A : Set ℝ} {lo hi : ℝ}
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
theorem old_limit (sp : SpacedOn V H E A)
    (region : Ioo lo hi ⊆ A)
    (left : ∃ z ∈ E, z.1 ≤ lo) (right : ∃ z ∈ E, hi ≤ z.1)
    (marks : markerCount (E.image projectX) lo hi ≤ 2) : WingLimit V H lo hi := by
  intro ys ord points
  let mid := ys.filter fun z => decide (z.1 ∈ Ioo lo hi)
  have info (z) (m : z ∈ mid) : z ∈ ys ∧ z.1 ∈ Ioo lo hi := by simpa [mid] using m
  obtain ⟨l,ml,le⟩ := left
  obtain ⟨r,mr,ge⟩ := right
  have inside := marker_density_on (project_spacing sp) mid region (ord.filter _)
    (fun z m => (info z m).2)
    (fun z m => (points z (info z m).1).1)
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

open Set GuardIndex SpliceView
variable {S : Finset Point} {L : Finset Shortcut} {view : SpliceView}
  {l y : Point} {tab : CandidateTable V} {src : CandidateTable S}
  {a c i j : SiteEnd S V H} {all : Sites src a c} {part : all.Local i j}
  {back : Opposite (K:=L) tab all.bands}

theorem original_wings (fr : FringeInput part back view l y T) :
    WingLimit V H i.point.1 l.1 ∧ WingLimit V H y.1 j.point.1 := by
  have lo := (fr.edit.old_left_link fr.left).2.2.1
  have hi := (fr.edit.old_right_link fr.right).2.2.1
  have west : i.point.1 < view.old.1 := fr.first.bound lo
  have east : view.old.1 < j.point.1 := neg_lt_neg_iff.mp (fr.last.bound (neg_lt_neg hi))
  have wings := Sites.choice_wings part fr.left fr.right fr.first fr.last
  obtain ⟨⟨u,mu,ule⟩,_⟩ := brackets fr.first.record
  obtain ⟨_,⟨w,mw,wle⟩⟩ := brackets fr.last.record
  constructor
  · apply old_limit fr.spaced _
      ⟨u,mu,ule⟩ ⟨w,mw,(lo.trans east).le.trans wle⟩
      (wing_markers fr.first fr.apart)
    exact fun x hx => wings x ⟨hx.1,hx.2.trans (lo.trans east)⟩ (.inl ⟨_,fr.left,hx.2⟩)
  refine old_limit fr.spaced ?_
    ⟨u,mu,ule.trans (west.trans hi).le⟩ ⟨w,mw,wle⟩ ?_
  · exact fun x hx => wings x ⟨(west.trans hi).trans hx.1,hx.2⟩ (.inr ⟨_,fr.right,hx.1⟩)
  simpa only [markerCount,GuardIndex.key,↓reduceIte,mem_Ioo,neg_lt_neg_iff,and_comm]
    using wing_markers fr.last fr.apart


end DCH.Unified.Merger.PhysMergerFinal.Finish.PinUndo
