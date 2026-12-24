module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginUpdate
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenExtract
import Mathlib.Tactic

/-! Expose the common post-replacement frame across margin detachment. -/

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

namespace Margin
open Block
variable {r : Block.Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

variable {st : ArchivePath.State} {base : Heap} {us vs newRows : List SiteData}
  {l rt : List ℕ} {w e : Bool}

theorem update_frame (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (left : job.l = l ++ us.map SiteData.addr)
    (right : job.right = vs.map SiteData.addr ++ rt)
    (sub : us ++ vs ⊆ job.data.both)
    (gone : Region q.output.heap base
      (tails (us ++ vs) ++ (sta q ++ revised q).flatMap SiteData.ids))
    (fresh : Region st.heap base ((sta q ++ newRows).flatMap SiteData.ids))
    (west : Wing w (us.map SiteData.addr)) (east : Wing e (vs.map SiteData.addr))
    (active : w || e)
    (top : st.reg 31 = .ptr root)
    (before : st.reg 5 = optPtr job.l.getLast?)
    (after : st.reg 6 = front job.right) :
    ∃ (scope : Scope job) (next : Heap),
      (detach w e).Runs st scope.recorded 4128 st.size ∧
      scope.us = us ∧ scope.vs = vs ∧ scope.l = l ∧ scope.r = rt ∧
      Split scope.recorded.heap scope.ext (next ∪ rest events div f) ∧
      Split st.heap scope.base (next ∪ rest events div f) ∧
      next.Disjoint (rest events div f) ∧
      next.keys = ((sta q ++ newRows).flatMap SiteData.ids).toFinset := by
  obtain ⟨sp,sep,keys⟩ := original q edit search
  obtain ⟨core,next,free,now,clear,k⟩ := replace sp sep keys gone fresh
    (fun _ m => Indexing.sites_live job (tails_sub sub m))
  have rd := (exterior_present left right).move (untouched sub free)
  rw [List.map_append] at rd
  rw [left] at before
  rw [right] at after
  obtain ⟨t,g,ext,run,part,out,rg,save⟩ :=
    detach_runs now rd west east active top before after
  rw [← List.map_append] at out rg save rd
  exact ⟨⟨us,vs,l,rt,t,core,ext,left,right,sub,free,out.reduce rd rg,⟨g,out,rg⟩,save⟩,
    next,run,rfl,rfl,rfl,rfl,part,now,clear,k⟩

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
