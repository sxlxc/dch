module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinZone
import Mathlib.Tactic

/-! An untouched column on the forward side is strictly beyond the old lane neighbors. -/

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
namespace PinCourse
variable {d : Bool} {z : SiteData} {τ : Params}

open GuardIndex
variable {S V T : Finset Point} {H L : Finset Shortcut} {ss us : List SiteData}
  {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view} {t : ℝ}

theorem low (w : History.Guarded τ S V T H L ss us view l r own)
    (zone : t ∈ forwardZone S V H) (off : t < w.faces.p.point.1) : t < l.1 := by
  have first := w.faces.first
  generalize w.faces.p = p at first off
  cases first with
  | outside near _ => exact off.trans_le ((owner_before false _).trans near.2.1)
  | inside i _ _ near inner =>
    obtain ⟨a,b,_,after_,before,high,neg,_⟩ := w.pair.archive.inside_contacts
      w.faces.low (lt_of_not_ge inner)
    have e : i.point.1 ≤ b.point.1 := neg_le_neg_iff.mp (near.2.2 _ ((w.pair.archive.index _).mpr after_)
      (neg_le_neg high.le))
    exact lt_of_not_ge fun ge => (neg t ⟨before.trans_le ge,off.trans_le e⟩).not_ge zone

theorem high (w : History.Guarded τ S V T H L ss us view l r own)
    (zone : t ∈ forwardZone S V H) (off : w.faces.q.point.1 < t) : r.1 < t := by
  have last := w.faces.last
  generalize w.faces.q = q at last off
  cases last with
  | outside near _ => exact (neg_le_neg_iff.mp ((owner_before true _).trans near.2.1)).trans_lt off
  | inside i _ _ near inner =>
    obtain ⟨a,b,prior,_,before,after_,neg,_⟩ := w.pair.archive.inside_contacts
      w.faces.high (lt_of_not_ge inner)
    have e : a.point.1 ≤ i.point.1 := near.2.2 _ ((w.pair.archive.index _).mpr prior) before.le
    exact lt_of_not_ge fun le => (neg t ⟨e.trans_lt off,le.trans_lt after_⟩).not_ge zone

def Exterior (job : Work root I J K G u b flip p xs h f src out) (τ : Params) (cols : Columns)
    (pre post : List SiteData) :=
  ∀ y ∈ pre ++ post, y.polarity = !b → ∀ t ∈ Ioo (cols.lo y) (cols.hi y),
    (y ∈ pre ∧ t < (job.lo.eval τ).1) ∨ (y ∈ post ∧ (job.hi.eval τ).1 < t)

theorem margins (job : Work root I J K G u b flip p xs h f src out)
    (edit : PerturbedEdit I K b p xs J G flip)
    {pre post : List SiteData} (cut : spine job.x = pre ++ (job.rows.map Prod.snd ++ post)) :
    ∀ᶠ τ in levels, ∀ cols, Geometry τ (painted τ I K) job.x h cols →
      Exterior job τ cols pre post := by
  obtain ⟨_,_,old⟩ := job.post.slab
  filter_upwards [job.ordered,models old.logical,CutList.edit_stationary_iff edit,
    History.from_logical old.logical b]
    with τ ordered m fixed prev cols geo y my pol t pos
  obtain ⟨ctx,_,same,_⟩ := ordered
  have fw := geo.bounds b
  have bw := geo.bounds (!b)
  have eq := (fixed (!b)).mpr rfl
  rw [eq] at fw
  rw [Bool.not_not,eq] at bw
  have sub (d) : stream d ctx.rows ⊆ History.plain job.x (if d then b else !b) := by
    obtain ⟨pre,post,eq⟩ := ctx.source d
    change History.plain job.x _ = _ at eq
    rw [eq]
    exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  have tiles := aligned_interval ctx.w.faces.part.live fw bw (sub false) (sub true) ctx.aligned
  have mz : y ∈ spine job.x := by rw [cut];simp at my ⊢;tauto
  have zone := (in_zone (recast m geo) prev.some mz pol ⟨pos.1.le,pos.2⟩).2
  rw [eq] at zone
  have sorted := geo.order.sorted
  rw [cut,←same] at sorted
  obtain ⟨_,_,left⟩ := List.pairwise_append.mp sorted
  have ne : ctx.rows.map Prod.snd ≠ [] := by simp [List.ne_nil_of_length_pos ctx.nonempty]
  rcases List.mem_append.mp my with mp|mq
  · refine .inl ⟨mp,low ctx.w zone ?_⟩
    have west (a : ℝ) (ys : List SiteData) (it : SpineCore.Interval cols a ctx.w.faces.q.point.1 ys)
        (n : ys ≠ []) (l : ∀ z ∈ ys, cols.hi y ≤ cols.lo z) : t < a := by
      cases it with
      | done => contradiction
      | step e _ => exact pos.2.trans_le ((l _ List.mem_cons_self).trans_eq e)
    exact west _ _ tiles ne (fun z n => left _ mp _ (List.mem_append_left _ n))
  refine .inr ⟨mq,high ctx.w zone ?_⟩
  have east {a b : ℝ} {ys : List SiteData} (it : SpineCore.Interval cols a b ys)
      (n : ys ≠ []) (l : ∀ z ∈ ys, cols.hi z ≤ cols.lo y) : b < t := by
    induction it with
    | done => contradiction
    | @step a b z zs _ tl ih =>
      cases zs with
      | nil => cases tl;exact (l z List.mem_cons_self).trans_lt pos.1
      | cons v vs => exact ih (by simp) (fun _ m => l _ (.tail _ m))
  exact east tiles ne fun z n =>
    (List.pairwise_append.mp (List.pairwise_append.mp sorted).2.1).2.2 _ n _ mq

end PinCourse
end DCH.Unified.Merger.PhysMergerFinal.Finish
