module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenShell
import Mathlib.Tactic

/-! A geometric reassembly plan from the old projected archives and the actual second pass. -/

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
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open Reestablish

theorem Plan.exists (first : First a target elapsed τ)
    (d : Passage first s y events div initial final work)
    (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
    (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    {read : GuardAccess}
    (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read) :
    Nonempty (Plan d us vs m) := by
  obtain ⟨edge,pos⟩ := Border.outer d m
  have sub (e) : PhysMergerStep.stream e first.pass.ctx.rows ⊆
      History.plain job.x (if e then b else !b) := by
    obtain ⟨pre,post,eq⟩ := first.pass.ctx.source e
    change History.plain job.x _ = _ at eq
    rw [eq]
    exact fun _ h => List.mem_append_right _ (List.mem_append_left _ h)
  obtain ⟨wing⟩ := margins edge pos first.pass.ctx.aligned (sub true)
  obtain ⟨back,L,R,bl,br⟩ := split_shell edge pos wing
  obtain ⟨pre,post,front,fl,fr⟩ := left_split first.pass.ctx.w first.pass.ctx.aligned (sub false)
  have fw := model.shape.bounds b
  have bw := model.shape.bounds (!b)
  rw [fixed] at fw
  rw [Bool.not_not,fixed] at bw
  have start {xs ps ms qs : List SiteData} (eq : xs = ps ++ (ms ++ qs)) : ps ⊆ xs :=
    eq.symm ▸ fun _ h => List.mem_append_left _ h
  have finish {xs ps ms qs : List SiteData} (eq : xs = ps ++ (ms ++ qs)) : qs ⊆ xs :=
    eq.symm ▸ fun _ h => List.mem_append_right _ (List.mem_append_right _ h)
  have path := (Sequence.path model).2
  have ord := model.shape.order
  obtain ⟨wl,el⟩ := flanks first.pass.ctx.w.faces.part.before L fl bl fw bw
    (start front)
    (start back) ord path
  obtain ⟨wr,er⟩ := flanks first.pass.ctx.w.faces.part.after R fr br fw bw
    (finish front)
    (finish back) ord path
  obtain ⟨strip⟩ := model.strip false
  have all := forget (model.tiles strip)
  have mid := Block.old_interval first.pass.ctx.toSlab first.pass.frontRows model fixed
  have ne : job.rows.map Prod.snd ≠ [] := by
    rw [←first.pass.frontRows]
    simp [List.ne_nil_of_length_pos first.pass.ctx.nonempty]
  have inside (e : Bool) : PhysMergerStep.stream e first.pass.ctx.rows ⊆ job.rows.map Prod.snd := by
    rw [first.pass.frontRows]
    intro z mz
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp mz
    exact List.mem_map_of_mem (List.mem_filter.mp m).1
  obtain ⟨ll,lr⟩ := selected cut all mid ne ord.width (path (!b)) front (inside false) wl wr
  obtain ⟨rl,rr⟩ := selected cut all mid ne ord.width (path b) back (inside true) el er
  refine ⟨⟨edge,pos,wing,rl.symm,rr.symm,?_⟩⟩
  intro blocks ys recast
  rw [←ll,←lr]
  have links := first_links first
  rw [←d.result.stationary] at links
  have ordinary := ordinary_patch (guarded_retype first.pass.ctx.w) first.pass.ctx.fr m.window.patch
    m.window.bracket.1 m.window.bracket.2 fl fr (relink links d.result.normal.sta_change) m.window.closed
  obtain ⟨op,_,opposite⟩ := Shell.plug (op:=m.window.reverse) edge recast
  exact of_braced (braced m.window) _ op ordinary opposite

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
