module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.GuardConsistent
import Mathlib.Tactic

/-! Color generalization preserves both site guards along normalized splitter changes and heap-equivalent interpretations. -/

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


open DisjointCoreCreate Relabel Refine
namespace GuardLift

variable {z : SiteData} {d : Bool} {e : BoundRec} {x x' : Data} {tags : Links}
  {v : Loc} {vs : List Loc} {w : Option Loc} {rt : Option ℕ} {c : Cut}


open Historical Exchange PhysMergerStep
open Launch (oldInner oldOuter edited family)
variable {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {view : SpliceView} {l r : SiteEnd S V H} {high : Bool}

open Stamp
open SplitterFast (fastSplitter)
open CertRefine
variable {a₀ : SiteEnd S V H} {U W : Finset Point} {L : Finset Shortcut} {n : ℕ}
  {old : ProtectedColoring n} {blue red : Option Point} {r₀ : Exchange.Record tab V H}
  {us : List (SiteInput S)} {ws : List (SiteInput U)}

variable {g : Heap} {z' : SiteData} {u' : Loc} {ℓ ℓ' : Line} {e' : BoundRec}
  {w' : Option Loc} {c' : Cut}

theorem renew (src : Guards τ S V H z)
    (tree : ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage)
    (inner : z.inner = z'.inner) (keys : z.keys = z'.keys) (lo : z.lo = z'.lo) (hi : z.hi = z'.hi)
    (permits : ∀ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage →
      fastSplitter.closed z'.handle z.entries c z'.splitterPhi z'.storage) :
    Guards τ S V H z' := by
  have es : z'.entries = z.entries := by simp only [SiteData.entries,inner,keys]
  intro held
  have old : Opening.Retained z := by
    obtain ⟨d,cl⟩ := tree
    have next := permits d cl
    change SplitterFast.closed _ _ _ _ _ at cl
    rcases cl with ⟨_,empty,_⟩|⟨_,j,b⟩
    · obtain ⟨_,_,_,_,⟨_,ptr,_⟩,_⟩ := held
      generalize z.entries = entries at empty d next
      subst entries
      rw [(SplitterFast.closed_empty next).1] at ptr
      contradiction
    exact ⟨j,d,b⟩
  obtain ⟨d,stored,all⟩ := src old
  rw [es,←lo,←hi,←inner]
  exact ⟨d,permits _ stored,all⟩

theorem Same.guard (same : Same z z') (src : Guards τ S V H z) : Guards τ S V H z' :=
  renew src same.tree same.inner same.keys same.lo same.hi same.permits

theorem change (step : Normal.Change z z') (src : Guards τ S V H z)
    (tree : ∃ c, fastSplitter.closed z.handle z.entries c z.splitterPhi z.storage) :
    Guards τ S V H z' := by
  obtain ⟨w,p,g,rfl,_,_,all⟩ := step
  exact renew src tree rfl rfl rfl rfl (fun c t => (all c t).1)

theorem untag_exit {p : Point} (seen : (Incident.line tags ℓ).exitAt τ p) :
    ℓ.exitAt τ p := by
  obtain ⟨v,mv,good⟩ := seen
  obtain ⟨q,mq,rfl⟩ := Option.map_eq_some_iff.mp mv
  refine ⟨q,mq,?_⟩
  cases hit : ℓ.hitB <;> simp only [Incident.line,hit,Option.map] at good <;> exact good

theorem untag {a : SiteEnd S V H} (seen : (Incident.bound tags e).matches τ high a) :
    e.matches τ high a := by
  cases a with
  | equality e =>
    obtain ⟨kind,vertex,l,m,edge,mem⟩ := seen
    obtain ⟨u,mu,rfl⟩ := Option.map_eq_some_iff.mp m
    exact ⟨kind,vertex,u,mu,edge,mem⟩
  | selected c =>
    obtain ⟨kind,vertex,l,m,edge,orig,exit⟩ := seen
    obtain ⟨u,mu,rfl⟩ := Option.map_eq_some_iff.mp m
    exact ⟨kind,vertex,u,mu,edge,orig,untag_exit exit⟩

theorem relabel (tags : Links) (src : Guards τ S V H z) : Guards τ S V H (Incident.site tags z) := by
  intro held
  have old : Opening.Retained z := by
    unfold Opening.Retained PacketSite.Suspended at *
    rw [Incident.entries] at held
    exact held
  obtain ⟨d,tree,all⟩ := src old
  rw [Incident.entries]
  refine ⟨d,tree,?_⟩
  intro i j lo hi rows points
  apply all i j (untag (tags:=tags) lo) (untag (tags:=tags) hi) rows
  exact points.trans (by simp [Incident.site,Function.comp_def,Loc.eval,loc])

end GuardLift
end DCH.Unified.Merger.PhysMergerFinal.Finish
