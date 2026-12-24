module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenTiles
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseExecute
import Mathlib.Tactic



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
namespace Fuse
open EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

open GuardIndex Reestablish
variable {ms ns ps qs : List SiteData}

theorem adjusted_rows {rs : List (Exchange.Record tab T H)} (tags : Relabel.Links)
    (h : List.Forall₂ (History.Corresponds τ) rs (ps ++ ms ++ qs))
    (eq : List.Forall₂ GuardLift.Same ms ns) :
    List.Forall₂ (History.Corresponds τ) rs (Indexing.refresh tags (ps ++ (ns ++ qs))) := by
  rw [←List.append_assoc]
  apply relabeled_rows
  have part : List.Forall₂ (fun z y => z = y ∨ GuardLift.Same z y)
      (ps ++ ms ++ qs) (ps ++ ns ++ qs) := by
    clear h
    simp only [List.append_assoc]
    induction ps with
    | cons z _ ih => exact .cons (.inl rfl) ih
    | nil =>
      simp only [List.nil_append]
      induction eq with
      | cons link _ ih => exact .cons (.inr link) ih
      | nil =>
        simp only [List.nil_append]
        induction qs with
        | nil => exact .nil
        | cons _ _ ih => exact .cons (.inl rfl) ih
  suffices ∀ {ys zs : List SiteData} {rs : List (Exchange.Record tab T H)},
      List.Forall₂ (History.Corresponds τ) rs ys →
      List.Forall₂ (fun z y => z = y ∨ GuardLift.Same z y) ys zs →
      List.Forall₂ (History.Corresponds τ) rs zs from this h part
  intro ys zs rs src
  induction src generalizing zs with
  | nil => intro u; cases u; exact .nil
  | cons old _ ih =>
    intro u
    cases u with
    | cons one rest =>
      exact .cons (one.elim (fun e => e ▸ old) (fun a => a.transport old)) (ih rest)

theorem stationary (first : First a target elapsed τ)
    (d : Passage first s y events div initial final work)
    (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
    (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    {read : GuardAccess}
    (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read) :
    List.Forall₂ (History.Corresponds τ) (Exchange.inside m.window.forward)
      (Outlook.side us (!b) ++ d.result.sta ++ Outlook.side vs (!b)) := by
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
  rw [←ll,←lr]
  have links := first_links first
  rw [←d.result.stationary] at links
  exact ordinary_patch (guarded_retype first.pass.ctx.w) first.pass.ctx.fr m.window.patch
    m.window.bracket.1 m.window.bracket.2 fl fr (relink links d.result.normal.sta_change) m.window.closed

theorem forward_rows (first : First a target elapsed τ)
    (d : Passage first s y events div initial final work)
    (model : Cross.Model τ (painted τ I K) I job.x (Axis.columns τ (painted τ I K) job.x))
    (fixed : (painted τ I K).side (!b) = (painted τ J G).side (!b))
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    {read : GuardAccess}
    (m : Second.Margin first.pass.ctx.toSlab (Reverse.bands first) d.result.op read)
    (x : Data) (tags : Relabel.Links)
    (west : History.plain x (!b) = Indexing.refresh tags
      (Outlook.side us (!b) ++ (ms ++ Outlook.side vs (!b))))
    (one : List.Forall₂ GuardLift.Same d.result.sta ms)
    (cross : ArchiveNames.Crossings x)
    (region : clippedRegion (upperClosure (edited job τ)) (x.family τ b) =
       clippedRegion (upperClosure (edited job τ)) (job.x.family τ b))
    (apart : Apart (edited job τ) (x.family τ b)) :
    Schedule τ x b (oldInner job τ) (edited job τ) (job.x.family τ b)
      (x.family τ b) (jobs (Indexing.refresh tags ms)) := by
  have fit := adjusted_rows tags (stationary first d model fixed cut m) one
  rw [←west] at fit
  have links := first_links first
  rw [←d.result.stationary] at links
  have live : List.Forall₂ (History.Corresponds τ)
      (Exchange.inside m.window.patch.window.live) d.result.sta := by
    apply forward_link
    obtain ⟨w,eq,_⟩ := m.window.closed
    rw [eq]
    erw [margins_link]
    exact relink links d.result.normal.sta_change
  have aux := adjusted_rows (ps:=[]) (qs:=[]) tags
    (by simpa only [List.nil_append,List.append_nil] using live :
      List.Forall₂ (History.Corresponds τ)
        (Exchange.inside m.window.patch.window.live) ([] ++ d.result.sta ++ [])) one
  rw [List.nil_append,List.append_nil] at aux
  exact forward (patch:=m.window.patch) first.pass.ctx.fr
    ⟨m.window.patch.lowColumn.trans_lt m.window.bracket.1,
      m.window.bracket.2.trans_eq m.window.patch.highColumn.symm⟩ region apart (braced m.window) fit aux cross

end Fuse

end DCH.Unified.Merger.PhysMergerFinal.Finish
