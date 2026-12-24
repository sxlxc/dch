module
public import DCH.Unified.Merger.PhysMergerFinal.Payload
public import DCH.Unified.Merger.TwoPhaseEngine.CursorPending
import Mathlib.Tactic

/-! Criteria for using a stationary header as a current job without
changing either stored boundary. The guards are the actual cursors
written by the machine, shared by the entire queue. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name Split)
open PerturbCmp PhysMergerStep Overlay Historical Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work r I J K G u b flip p xs h f s out} (a : Enclosed w t) {site : SiteData}

/-- The original key representation fixes the real records and only their
order in the splitter. No assumption on virtual keys is needed when the
whole payload is real. -/
theorem Work.real_keys (w : Work r I J K G u b flip p xs h f s out)
    (mem : site ∈ stream false w.hist) (real : ∀ v ∈ site.inner, v.virtual = false) :
    site.keys = Candidate.keys site.inner := by
  obtain ⟨_,e,_,_,_,_,_,order,_⟩ := w.ordered.exists
  obtain ⟨_,batch⟩ := order.opened
  obtain ⟨_,old,_,_,_,_,ch,_⟩ := batch.source mem
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp old
  obtain ⟨archive,_,_⟩ := e.toSlab.archive mz
  obtain ⟨_,graph⟩ := (frontSource w.post).graph
  have base := (graph.resident (!b)).keyOrder z archive
  rw [ch.payload.1] at real ⊢
  rw [ch.payload.2]
  change z.keys = Candidate.keys z.inner
  change ∀ v ∈ z.inner, v.virtual = false at real
  have recover (vs : List Loc) (ks : List ℝ)
      (rel : ks.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) vs)
      (all : ∀ v ∈ vs, v.virtual = false) : ks = Candidate.keys vs := by
    induction rel with
    | nil => rfl
    | cons key _ ih =>
      exact congrArg₂ List.cons (key (all _ List.mem_cons_self)) (ih (fun _ m => all _ (.tail _ m)))
  exact recover _ _ base real

include a

theorem Enclosed.pending :
    ∀ᶠ τ in levels, ∀ z ∈ stream false w.hist,
      let S := ((painted τ J G).side (!b)).toFinset
      let V := ((painted τ I K).side b).toFinset
      let T := ((painted τ J G).side b).toFinset
      let H := w.x.family τ b
      let U := discretize T H
      ∃ (i j : SiteEnd S V H) (l : Updated T U H i) (r : Updated T U H j),
        z.lo.matches τ false i ∧ z.hi.matches τ true j ∧
        (a.left.eval τ).1 < i.point.1 ∧ i.Ordered j ∧ j.point.1 < (a.right.eval τ).1 ∧
        ((z.keys = Candidate.keys z.inner ∧ Cursor.Reusable τ false z.lo l ∧
            Cursor.Reusable τ true z.hi r) ↔
          ∃ job : Refine.Job S T H, job.z = z ∧ Refine.Pending w.data (!b) τ job ∧
            RoofSite S T U H job.a.point.1 job.d.point.1 ∧
            job.a.point = i.point ∧ job.d.point = j.point) := by
  filter_upwards [w.ordered,a.bounds] with τ ready ends
  intro z mem S V T H U
  obtain ⟨e,_,_,_,_,_,order,_⟩ := ready
  obtain ⟨left,right⟩ := ends e.toSlab
  obtain ⟨i,j,state,lo,ord,hi,low,high,rows,eq,_⟩ :=
    Cursor.stationary_archive e.w.faces.part.live order.aligned mem
  have roof : RoofSite S T U H i.point.1 j.point.1 :=
    (RoofSite.on_domains e.fr.gp e.fr.dis
      (G:=H) (fun k mk => (e.fr.cuts k mk).shrink Set.Subset.rfl e.fr.shrink)
      e.fr.domain).restrict lo hi
  have classify (c : SiteEnd S V H) (range : c.point.1 ∈ Set.Icc i.point.1 j.point.1) :
      Nonempty (Updated T U H c) := by
    obtain ⟨new_,_⟩ := Updated.fresh c (storedColumns (UpperChain U) rfl) roof range
      (storedColumns_valid _ rfl _) (clippedRegion_mono e.fr.shrink H)
    exact ⟨new_⟩
  obtain ⟨l⟩ := classify i ⟨le_rfl,ord.1.le⟩
  obtain ⟨r'⟩ := classify j ⟨ord.1.le,le_rfl⟩
  have stored := a.stationary mem
  have side : z.polarity = !b :=
    Handoff.same_polarity (z:={z with polarity := !b,leftUsed := false,rightUsed := false})
      (congrArg Prod.fst stored.flags)
  have other : z.inner.Sublist (w.data.lane (!b)) := by
    rw [w.post.model.other]
    exact stored.inner
  refine ⟨i,j,l,r',low,high,left.trans_le lo,ord,hi.trans_lt right,?_⟩
  exact Cursor.pending_iff e.fr.oldGP e.fr.oldDis e.fr.gp e.fr.dis
    (clippedRegion_mono e.fr.shrink H) low high ord rows eq roof
    (fun x hx => (e.fr.domain _ ⟨lo.trans hx.1,hx.2.trans hi⟩).1)
    stored.plain side (e.chains _) other l r'

end DCH.Unified.Merger.PhysMergerFinal.Start
