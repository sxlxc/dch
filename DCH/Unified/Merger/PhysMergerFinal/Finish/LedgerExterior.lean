module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.LedgerRows
import all DCH.Unified.Merger.SpineCore.Alignment
import Mathlib.Tactic

/-! A new selection belongs strictly to the slab, so that exterior rows cannot contain it. -/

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

namespace Selection

variable {S V : Finset Point} {H : Finset Shortcut} {d : BoundRec} {side : Bool}
  {x : Data} {c : SpineCore.Columns} {z : SiteData} {q : Point}

private theorem marked_col {e : SiteEnd S V H} (match_ : d.matches τ side e)
    (kind : d.kind = .established) : d.vertex.eval τ = e.point := by
  cases e with
  | equality => exact Kind.noConfusion (kind.symm.trans match_.1)
  | selected => exact match_.2.1

private theorem span {A : Inputs} (cert : Certificate τ A x) (ok : A.Legal)
    (geo : SpineCore.Geometry τ A x h c) (mem : z ∈ spine x)
    (which : d ∈ [z.lo,z.hi]) (kind : d.kind = .established) (eq : d.vertex.eval τ = q)
    {g : Heap} (ov : SpineOverlay x g h) :
    c.lo z ≤ q.1 ∧ q.1 ≤ c.hi z := by
  have m : z ∈ History.plain x z.polarity := by rw [←ov.streams];simp [mem]
  obtain ⟨lo,hi,low,high⟩ := SpineCore.Init.Pin.matches_of_mem cert.bare ok m
  have aux := geo.bounds (!z.polarity)
  rw [Bool.not_not] at aux
  obtain ⟨l,r⟩ := aux z m lo hi low high
  have width := (geo.order.width z mem).le
  rcases List.mem_cons.mp which with rfl|tail
  · rw [←eq,marked_col low kind,←l]
    exact ⟨le_rfl,width⟩
  obtain rfl := List.mem_singleton.mp tail
  rw [←eq,marked_col high kind,←r]
  exact ⟨width,le_rfl⟩

theorem strict (first : First a target elapsed τ) (m : q ∈ chosen first) :
    q.1 ∈ Set.Ioo first.pass.ctx.w.faces.p.point.1 first.pass.ctx.w.faces.q.point.1 := by
  obtain ⟨e,mem,eq⟩ := List.mem_filterMap.mp (List.mem_toFinset.mp m)
  have log := (Reverse.history first).fragments.dispatch (Reverse.history first).repaired.geometry.roofSite
  have hit := log.inside e mem
  have real := log.realized e mem
  cases e with
  | inverted => cases eq
  | selected _ _ v c =>
    have h : v.p = q := real.1.symm.trans (Option.some.inj eq)
    exact h ▸ hit

theorem tile (first : First a target elapsed τ) (step : PaintedStep first)
    (geo : SpineCore.Geometry τ (painted τ I K) job.x h c) :
    SpineCore.Interval c first.pass.ctx.w.faces.p.point.1 first.pass.ctx.w.faces.q.point.1
      first.pass.ctx.toSlab.sites := by
  have fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b) := by
    rw [←step.result];cases b <;> rfl
  have one : stream false first.pass.ctx.rows ⊆ History.plain job.x (!b) := by
    obtain ⟨pre,post,eq⟩ := first.pass.ctx.source false
    rw [show History.plain job.x (!b) = _ from eq]
    exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  have two : stream true first.pass.ctx.rows ⊆ History.plain job.x b := by
    obtain ⟨pre,post,eq⟩ := first.pass.ctx.source true
    rw [show History.plain job.x b = _ from eq]
    exact fun _ m => List.mem_append_right _ (List.mem_append_left _ m)
  have fw := geo.bounds b
  have bw := geo.bounds (!b)
  rw [Bool.not_not] at bw
  rw [fixed] at fw bw
  exact SpineCore.aligned_interval first.pass.ctx.w.faces.part.live fw bw one two first.pass.ctx.aligned

theorem overlap (first : First a target elapsed τ) (step : PaintedStep first)
    (geo : SpineCore.Geometry τ (painted τ I K) job.x h c) :
    chosen first ∩ marks τ job.x ⊆ priorOrigins first := by
  intro q m
  obtain ⟨chosen_,old⟩ := Finset.mem_inter.mp m
  obtain ⟨z,mz,d,md,k,eq⟩ := marked_iff.mp old
  obtain ⟨_,_,_,_,_,ov,_⟩ := job.post.indices
  have mem := in_spine ov mz
  obtain ⟨lo,hi⟩ := span first.pass.ctx.cert step.legal geo mem md k eq ov
  have pos := strict first chosen_
  obtain ⟨pre,post,split⟩ := first.pass.ctx.contiguous
  have cut : spine job.x = pre ++ (first.pass.ctx.toSlab.sites ++ post) := split
  have middle : z ∈ first.pass.ctx.toSlab.sites := by
    by_contra off
    have far : z ∈ pre ++ post := by
      rw [cut] at mem
      simpa only [List.mem_append,off,false_or] using mem
    exact ((tile first step geo).exterior (pos.1.trans pos.2) geo.order cut far).elim
      (fun le => pos.1.not_ge (hi.trans le)) (fun le => pos.2.not_ge (le.trans lo))
  exact from_alignment first.pass.ctx.aligned (marked_iff.mpr ⟨_,middle,d,md,k,eq⟩)

end Selection


end DCH.Unified.Merger.PhysMergerFinal.Finish
