module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordPlan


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

namespace Block
open DisjointCoreCreate


variable {r₀ : Frame (3+N)} {q : Routed r₀ y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {ids : List ℕ} {rim : List Loc} {g k : Heap}
  {us vs left right : List SiteData} {l r : Bool}


variable {leading trailing : List SiteData}


namespace Expanded

structure PathInputs (q : Routed r₀ y events div initial final s a elapsed work)
    (ctx : Context q) (us vs leading trailing : List SiteData) : Prop where
  previous : Extract.line ctx.bg.ext ((us ++ vs).map SiteData.addr)
  inserted : Extract.line ctx.archive ((leading ++ q.pass.result.fresh.map Prod.snd ++ trailing).map SiteData.addr)
  owners : ∀ d, ∀ z ∈ ctx.bg.stock d, ∀ o ∈ z.owner, ctx.bg.ext.lookup o.addr = job.ext.lookup o.addr

end Expanded
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
