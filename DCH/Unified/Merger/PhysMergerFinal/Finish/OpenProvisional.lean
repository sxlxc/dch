module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSurface
import Mathlib.Tactic

/-! Recover a publication body from the replacement archive and the recorded cut and owner actions. -/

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

set_option maxRecDepth 16384
namespace Block
open Traversal

open EnclosedSpan.SweepEdges SideRun
variable {M : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {left right : Bool} {scope : Margin.Scope job} {bank : Fin Board.DeviceWidth → Word}
  {L R : List SiteData} {n : ℕ} {v : First a (Finish.middle r) elapsed τ}
  {ctx : Context q} {c : Records q ctx}

theorem OpenSurface.publication (z : OpenSurface D k q)
    (served : Board.Served q v left right scope bank L R n)
    (common : Board.Uniform q left right scope L R n) :
    ∃ archive us vs ctx, ∃ c : Records q ctx, ∃ a' : Body q c, ∃ rim name,
      Margin.Prepared q scope (archive:=archive) z.built z.edit ctx
        (L ++ q.pass.result.edit ++ R) (bank ∘ Board.journal) ∧
      Expanded q ctx us scope.us scope.vs vs left right ∧
      Expanded.PathInputs q ctx us vs L R ∧
      Booked D k q ctx ∧
      Provisional a' D (a'.proposedData (Outlook.side us) (Outlook.side vs) rim) name ∧
      scope.l = us.map SiteData.addr ∧ scope.r = vs.map SiteData.addr ∧
      Split scope.recorded.heap scope.ext (archive ∪ Margin.rest events div f) ∧
      archive.Disjoint (Margin.rest events div f) := by
  obtain ⟨archive,us,vs,ctx,c,pr,exp,inputs,cover,low,high,eqL,eqR,split,dis⟩ :=
    served.context common z.built z.edit z.clean z.search
  have predicted := exp.predictable D c z.built z.clean z.old z.tags z.guards z.edit z.search
  have patch := c.patchable z.built z.edit z.nil z.search z.words
  obtain ⟨a'⟩ := bodyAt q z.built z.edit pr.start pr.valid.image cover pr.full z.search
    (z.old b) z.cuts c low high patch predicted
  obtain ⟨rim,name,names,updated,visible⟩ := Assemble.hull q c a'.ids a'.join.t.heap
    (Outlook.side us) (Outlook.side vs) z.edit D
  have view := exp.display (g:=a'.join.t.heap) (rim:=rim) a'.alloc z.clean z.edit z.search z.guards
    updated.1 visible
  have booked := z.booked pr.valid
  have sn := booked.snapshot (a':=a') view names updated visible
  exact ⟨archive,us,vs,ctx,c,a',rim,name,pr,exp,inputs,booked,sn,eqL,eqR,split,dis⟩
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
