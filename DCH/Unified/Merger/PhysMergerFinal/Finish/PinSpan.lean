module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinWidth
public import DCH.Unified.Merger.PhysMergerFinal.Open
public import DCH.Unified.Merger.TwoPhaseEngine.Contiguous
import Mathlib.Tactic

/-! An enabled vertex of the affected lane is at bounded distance from the pivot. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open SpineCore.Init TwoPhaseEngine Overlay Historical PhysMergerStep Set
namespace PinUndo
variable {d : Bool} {z : SiteData} {τ : Params}

theorem wing_count {L R : ℝ} {c : Columns} {x : Data}
    (g : Graph x root h) (m : Cross.Model τ J I x c)
    (bound : WingLimit (J.side b).toFinset (x.family τ b) L R) :
    ((x.lane b).filter fun v => decide (Enabled x v ∧ (v.eval τ).1 ∈ Icc L R)).length ≤ 39 := by
  have n := bound.columns
  rw [TwoPhaseEngine.closedColumns,← List.countP_eq_length_filter] at n
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_left 2 n) 1)
  apply Selective.visible_count g m List.filter_sublist
  exact fun v mv => of_decide_eq_true (List.mem_filter.mp mv).2

theorem span_count {c : Columns} {x : Data} {L R : ℝ} {lo pivot hi v : Loc}
    {pre post : List Loc}
    (g : Graph x root h) (m : Cross.Model τ J I x c)
    (span : x.lane b = pre ++ lo :: pivot :: hi :: post)
    (west : WingLimit (J.side b).toFinset (x.family τ b) L (lo.eval τ).1)
    (east : WingLimit (J.side b).toFinset (x.family τ b) (hi.eval τ).1 R)
    (pos : (v.eval τ).1 ∈ Ico L R) :
    ((x.lane b).filter fun w => decide (Enabled x w ∧
      min (v.eval τ).1 (pivot.eval τ).1 ≤ (w.eval τ).1 ∧
      (w.eval τ).1 ≤ max (v.eval τ).1 (pivot.eval τ).1)).length ≤ 1072 := by
  let seen (p q : ℝ) := (x.lane b).filter fun u =>
    decide (Enabled x u ∧ (u.eval τ).1 ∈ Icc p q)
  have n : (seen L (lo.eval τ).1 ++ [pivot] ++ seen (hi.eval τ).1 R).length ≤ 1072 := by
    rw [List.length_append,List.length_append,List.length_singleton]
    have l : (seen L (lo.eval τ).1).length ≤ 39 := wing_count g m west
    have r : (seen (hi.eval τ).1 R).length ≤ 39 := wing_count g m east
    omega
  have ord := Selective.increasing m b
  have nd : (x.lane b).Nodup := ord.imp fun lt eq => lt.ne (by rw [eq])
  apply le_trans _ n
  apply List.Nodup.length_le_of_subset (nd.filter _)
  intro w mw
  obtain ⟨mem,ok⟩ := List.mem_filter.mp mw
  obtain ⟨en,left,right⟩ := of_decide_eq_true ok
  have transfer : w ∈ x.lane b := mem
  rw [span] at ord mem
  obtain ⟨_,rest,start⟩ := List.pairwise_append.mp ord
  obtain ⟨first,rest⟩ := List.pairwise_cons.mp rest
  obtain ⟨middle,rest⟩ := List.pairwise_cons.mp rest
  have below : (lo.eval τ).1 < (pivot.eval τ).1 := first _ List.mem_cons_self
  have above : (pivot.eval τ).1 < (hi.eval τ).1 := middle _ List.mem_cons_self
  simp only [List.mem_append,List.mem_singleton,seen,List.mem_filter,decide_eq_true_eq]
  have low (h : (w.eval τ).1 ≤ (lo.eval τ).1) : (w.eval τ).1 ∈ Icc L (lo.eval τ).1 :=
    ⟨pos.1.trans ((min_le_iff.mp left).resolve_right (h.trans_lt below).not_ge),h⟩
  have high (h : (hi.eval τ).1 ≤ (w.eval τ).1) : (w.eval τ).1 ∈ Icc (hi.eval τ).1 R :=
    ⟨h,((le_max_iff.mp right).resolve_right (above.trans_le h).not_ge).trans pos.2.le⟩
  simp only [List.mem_append,List.mem_cons] at mem
  rcases mem with pre | rfl | rfl | rfl | tail
  · exact .inl (.inl ⟨transfer,en,low (start w pre _ List.mem_cons_self).le⟩)
  · exact .inl (.inl ⟨transfer,en,low le_rfl⟩)
  · exact .inl (.inr rfl)
  · exact .inr ⟨transfer,en,high le_rfl⟩
  exact .inr ⟨transfer,en,high ((List.pairwise_cons.mp rest).1 w tail).le⟩


theorem interval_iff {c : Columns} {x : Data} {a b r : ℝ} {zs : List SiteData}
    (tiles : SpineCore.Interval c a b zs) (ord : Ordered x c) (sub : zs ⊆ spine x) :
    a ≤ b ∧ ((∃ z ∈ zs, r ∈ Ico (c.lo z) (c.hi z)) ↔ r ∈ Ico a b) := by
  induction tiles with
  | done => simp
  | @step a b z zs eq tail ih =>
    obtain ⟨le,p⟩ := ih (fun _ m => sub (.tail _ m))
    have lt := ord.width z (sub List.mem_cons_self)
    rw [eq] at lt
    refine ⟨(lt.trans_le le).le,?_⟩
    constructor
    · rintro ⟨y,my,lo,hi⟩
      rcases List.mem_cons.mp my with rfl|my
      · exact ⟨eq ▸ lo,hi.trans_le le⟩
      obtain ⟨l,h⟩ := p.mp ⟨_,my,lo,hi⟩
      exact ⟨lt.le.trans l,h⟩
    · rintro ⟨l,h⟩
      rcases lt_or_ge r (c.hi z) with left|right
      · exact ⟨_,List.mem_cons_self,eq ▸ l,left⟩
      obtain ⟨y,my,fit⟩ := p.mpr ⟨right,h⟩
      exact ⟨_,.tail _ my,fit⟩

theorem pivot_range (job : Work root I J K G u b flip p xs h f src out)
    (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∀ cols, Geometry τ (painted τ I K) job.x h cols →
      ∀ z ∈ job.rows.map Prod.snd, ∀ v : Loc,
        (v.eval τ).1 ∈ Ico (cols.lo z) (cols.hi z) →
        ((job.x.lane b).filter fun w => decide (Enabled job.x w ∧
          min (v.eval τ).1 (job.a.pivot.eval τ).1 ≤ (w.eval τ).1 ∧
          (w.eval τ).1 ≤ max (v.eval τ).1 (job.a.pivot.eval τ).1)).length ≤ 1072 := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,live,_⟩ := post.input
  obtain ⟨_,_,span,_⟩ := job.post.model.span
  obtain ⟨pre,suf,cut⟩ := job.post.contiguous
  filter_upwards [job.ordered,models post.logical,CutList.edit_stationary_iff edit]
    with τ ordered m fixed cols geo z mz v pos
  obtain ⟨ctx,_,same,_⟩ := ordered
  have fw := geo.bounds b
  have bw := geo.bounds (!b)
  rw [(fixed (!b)).mpr rfl] at fw
  rw [Bool.not_not,(fixed (!b)).mpr rfl] at bw
  have sub (d) : stream d ctx.rows ⊆ History.plain job.x (if d then b else !b) := by
    obtain ⟨pre,post,eq⟩ := ctx.source d
    change History.plain job.x _ = _ at eq
    rw [eq]
    exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  have tiles := aligned_interval ctx.w.faces.part.live fw bw (sub false) (sub true) ctx.aligned
  rw [same] at tiles
  obtain ⟨l,r⟩ := original_wings ctx.fr
  exact span_count live.graph m span l r ((interval_iff tiles geo.order
    (fun _ n => by simp [cut,n])).2.mp ⟨_,mz,pos⟩)

end PinUndo
end DCH.Unified.Merger.PhysMergerFinal.Finish
