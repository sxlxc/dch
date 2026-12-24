module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedWeave
import Mathlib.Tactic

/-! The interleaved archive covers precisely the old central interval when its two ends survive. -/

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

theorem rethread_cast {x : Data} {c : Columns} {links : Links}
    {e : Bool} {A B : Inputs} {other : CandidateTable T}
    {bs : List (SiteBand S T H)} {sta changes : List SiteData} {rows : List (Bool × SiteData)}
    (m : Cross.Model τ A B x c)
    (cells : Historical.Sites tab i j) (op : Opposite (K:=R) other bs)
    (eq : cells.bands = bs)
    (fw : List.Forall₂ (History.Corresponds τ) (inside cells) sta)
    (bw : List.Forall₂ (History.Corresponds τ) (outside op) changes)
    (woven : Weaves op sta changes rows)
    (first : S = (A.side (!e)).toFinset) (second : T = (A.side e).toFinset)
    (lo : ∀ z ∈ sta, Incident.site links z ∈ History.plain x (!e))
    (hi : ∀ z ∈ changes, Incident.site links z ∈ History.plain x e) :
    SpineCore.Interval c i.point.1 j.point.1 ((rows.map Prod.snd).map (Incident.site links)) := by
  subst bs
  exact rethread m cells op fw bw woven first second lo hi

open Block Assemble
variable {r₀ : Block.Frame (3+N)}
  (q : Routed r₀ y events div initial final s a elapsed work)
  {f₁ : First a (Finish.middle r₀) elapsed τ}

theorem rethread_inner {x : Data} {c : Columns}
    (d : Passage f₁ s y events div initial final work) (bound : Closed f₁)
    (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) (old : Boundaries job.x)
    (model : Cross.Model τ (painted τ J G) J x c)
    (lo : ∀ z ∈ q.pass.result.sta, Incident.site (relabel q) z ∈ History.plain x (!b))
    (hi : ∀ z ∈ q.pass.result.edit, Incident.site (relabel q) z ∈ History.plain x b) :
    SpineCore.Interval c f₁.pass.ctx.w.faces.p.point.1 f₁.pass.ctx.w.faces.q.point.1
      ((q.pass.result.fresh.map Prod.snd).map (Incident.site (relabel q))) := by
  obtain ⟨credit,⟨win⟩⟩ := (Reverse.history f₁).window d.result.op
  obtain ⟨bands,whole,left,right⟩ := middle d bound win
  have src := first_links f₁
  rw [←d.result.stationary] at src
  have moved := relink src d.result.normal.sta_change
  have forward : List.Forall₂ (History.Corresponds τ) (inside win.patch.window.live)
      d.result.sta := by
    apply forward_link
    rw [bands]
    exact (fused_link (Reverse.bands f₁)).symm ▸ moved
  have backward : List.Forall₂ (History.Corresponds τ) (outside d.result.op) d.result.edit := by
    rw [←Border.outside_blocks]
    exact (recast_core d.result.weave).linked
  obtain ⟨one,two⟩ := q.same_sites d edit search old
  rw [←left,←right]
  exact rethread_cast (e:=b) model win.patch.window.live d.result.op whole (transfer forward one)
    (transfer backward two) (weaves q d edit search old) rfl rfl lo hi

end EnclosedSpan

end DCH.Unified.Merger.PhysMergerFinal.Finish
