module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LedgerLimit
import Mathlib.Tactic

/-! Every inverted pivot charged by the physical scan comes from a
previously forward site. Its stationary visits are new exposures, even
when former reverse pieces occur elsewhere in the same slab. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open Start.Bridge (Taken Searches sorting)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}

open Start.Refinement (preparation prepareRate extras)
open Start.Launch (oldInner oldOuter edited)
open ColumnRay Historical MergerCharges
open Mixed.Sweep (Wide)

variable {first : First a target elapsed τ}

open DCH.Merger.Physical BridgeCode
open PhysMergerStep Fusion Overlay
open DisjointCoreWindow.History

namespace Traversal
open Set Overlay Refresh
variable {S T U V : Finset Point} {H L : Finset Shortcut} {l r : ℝ}
  {W : EdgeWindows S (discretize T H)} {es : List (PhaseEvent S T H)}
  {rs : List (Refine.Report S T H)}
  {bs : List (SiteBand S V L)} {plans : List (Parcel S T H)}

def Fits (d : SiteBand S V L) (plan : Parcel S T H) :=
  plan.Fits d.lo d.hi ∧ ∀ j west east, plan = .probe j west east →
    ∃ i k, d = .ordinary (.normal i k)

theorem fits (first : First a target elapsed τ) :
    List.Forall₂ Fits first.pass.ctx.w.faces.part.live.bands first.pass.plans := by
  refine List.forall₂_of_length_eq_of_get first.pass.aligned.length_eq ?_
  intro i band plan
  have site := plan.trans_eq first.pass.origins.length_eq.symm
  have hist : i < job.hist.length := by simpa [Work.sites] using site
  have tagged := List.get_mem job.hist ⟨i,hist⟩
  have model := first.pass.order.aligned.get band hist
  have origin := first.pass.origins.get site plan
  have eq : job.sites.get ⟨i,site⟩ = (job.hist.get ⟨i,hist⟩).2 := by
    simp [Work.sites]
  rw [eq] at origin
  refine ⟨(first.pass.aligned.get band plan).2,?_⟩
  intro j west east kind
  rw [kind] at origin
  generalize job.hist.get ⟨i,hist⟩ = entry at tagged model origin
  obtain ⟨tag,z⟩ := entry
  cases tag
  · generalize first.pass.ctx.w.faces.part.live.bands.get ⟨i,band⟩ = d at model ⊢
    cases d with
    | ordinary v => cases v with
      | normal => exact ⟨_,_,rfl⟩
      | inverted => exact model.elim
    | reversed v w => cases v <;> cases w <;> exact model.elim
  exact (Refresh.separate job origin.1 (List.mem_map.mpr
    ⟨_,List.mem_filter.mpr ⟨tagged,by simp⟩,rfl⟩)).elim

def inner (e : PhaseEvent S T H) := e.innerCharge (UpperChain S)

theorem local_contacts {i j : SiteEnd S V L}
    (sound : (Band.normal i j).Sound (discretize V L))
    (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (roof : RoofSite S T (discretize T H) H i.point.1 j.point.1)
    (log : DispatchLog W i.point.1 j.point.1 es) :
    (es.map inner).sum ≤ intervalWeight S (phaseDrop S V T ∅ ∅ 0) i.point.1 j.point.1 := by
  have each := PhaseEvent.sum_swept es (UpperChain S) true log.apart
  simp only [↓reduceIte] at each
  unfold inner
  rw [each,PhaseEvent.countSwept,List.countP_eq_length_filter]
  let visits := (UpperChain S).filter (fun z => decide (∃ e ∈ es,
    (true = true → e.reversed = true) ∧ e.sweeps z))
  have nd : visits.Nodup := ((upperChain_increasing S).imp
    (fun lt eq => lt.ne (congrArg Prod.fst eq))).filter _
  have info {z} (m : z ∈ visits) :
      z ∈ upperVertices S ∧ z.1 ∈ Ioo i.point.1 j.point.1 ∧
      Overlay.roof (UpperChain T) z.1 < z.2 := by
    obtain ⟨mem,h⟩ := List.mem_filter.mp m
    obtain ⟨e,he,rev,lo,hi⟩ := of_decide_eq_true h
    have vert := mem_upperChain.mp mem
    have rng := And.intro ((log.extent e he).1.trans_lt lo)
      (hi.trans_le (log.extent e he).2)
    refine ⟨vert,rng,?_⟩
    rw [RoofSite.vertex_height vert]
    apply Contact.raw_polarity cuts roof (Ioo_subset_Icc_self rng)
    cases e with
    | selected => cases rev rfl
    | inverted => exact (log.realized _ he).polarity z.1 ⟨lo,hi⟩
  have amount : (∑ v ∈ S, if v ∈ visits then 1 else 0) = visits.length := by
    rw [←Finset.sum_filter]
    have eq : S.filter (fun v => v ∈ visits) = visits.toFinset := by
      ext v
      simp only [Finset.mem_filter,List.mem_toFinset,and_iff_right_iff_imp]
      exact fun h => upperVertices_subset _ (info h).1
    simp [eq,List.toFinset_card_of_nodup nd]
  change visits.length ≤ _
  rw [←amount]
  apply Finset.sum_le_sum
  intro v hv
  by_cases m : v ∈ visits
  · obtain ⟨vert,loc,above⟩ := info m
    rw [ite_eq_left m,ite_eq_left loc]
    exact exposed_credit ∅ ∅ 0 hv (former_interior sound gp dis v vert loc)
      (fun h => above.not_ge (closure_iff_roof.mp (interior_subset h)).2)
  simp [m]

theorem contacts (al : List.Forall₂ Fits bs plans)
    (tile : SiteBand.Tiling (discretize V L) l r bs)
    (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (cuts : ∀ k ∈ H, k.Local (upperClosure S) (upperClosure T))
    (roof : RoofSite S T (discretize T H) H l r)
    (run : Refine.Reports W (plans.flatMap Parcel.jobs) rs) :
    ((rs.flatMap Prod.snd).map inner).sum ≤ intervalWeight S (phaseDrop S V T ∅ ∅ 0) l r := by
  induction tile generalizing plans rs with
  | nil =>
    cases al
    cases run
    exact Nat.zero_le _
  | @cons d r bs sound width rest ih =>
    cases al with
    | @cons _ plan _ ps head tail =>
      have weight := weight_split S (phaseDrop S V T ∅ ∅ 0) width.le rest.span
      cases plan with
      | reverse row low high =>
        exact (ih tail (roof.restrict width.le le_rfl) run).trans ((Nat.le_add_left _ _).trans weight)
      | probe j west east =>
        change List.Forall₂ _ (j::ps.flatMap Parcel.jobs) rs at run
        cases run with
        | cons trace more =>
          obtain ⟨i,k,rfl⟩ := head.2 _ _ _ rfl
          have sub := roof.restrict le_rfl rest.span
          have paid := local_contacts sound gp dis cuts sub
            ((Parcel.after head.1 trace).dispatch sub)
          rw [List.flatMap_cons,List.map_append,List.sum_append]
          exact (Nat.add_le_add paid (ih tail (roof.restrict width.le le_rfl) more)).trans weight

theorem stationary (first : First a target elapsed τ) :
    ((first.reports.flatMap Prod.snd).map inner).sum ≤ damage job τ := by
  let fr := first.pass.ctx.fr
  let geo := (Reverse.history first).repaired.geometry
  apply (contacts (fits first) first.pass.ctx.w.faces.part.live.tiling fr.oldGP fr.oldDis
    geo.cuts geo.roofSite first.ordered.sweep.reports).trans
  apply Finset.sum_le_sum
  intro v _
  split <;> simp

end Traversal


end DCH.Unified.Merger.PhysMergerFinal.Finish
