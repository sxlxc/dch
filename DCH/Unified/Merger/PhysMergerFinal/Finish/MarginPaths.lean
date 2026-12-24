module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginContext
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPathInputs
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PortRecovery
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteBoth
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
open Block Retiring
open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {r : Block.Frame (3+N)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Scope job)

open Indexing DisjointCoreCreate
variable {pre post rows leading trailing : List SiteData}
  {book : Indexing.Old.Journal} {left right : Bool} {ctx : Block.Context q}
  {actual : Built job} {edit : PerturbedEdit I K b p xs J G flip}

theorem Scope.owner_cell {d} {z : SiteData} {o : OwnerRec}
    (m : z ∈ sc.data.archive d) (mo : o ∈ z.owner) :
    sc.ext.lookup o.addr = job.ext.lookup o.addr := by
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have hit := Log.both (sc.site_iff.mp m).1
  have orig := (sites_sub job).subset hit
  have tail : o.addr ∈ z.ids.tail := by simp [SiteData.ids,show z.owner = some o from mo]
  have all := List.mem_of_mem_tail tail
  have ne : o.addr ≠ root := by
    intro e
    have step := (List.mem_flatMap (f := SiteData.ids)).mpr ⟨z,orig,all⟩
    rw [e] at step
    exact (List.nodup_cons.mp live.graph.unique).1 (List.mem_append_right _ step)
  have keep := sc.keep_site m all (sites_live job (List.mem_flatMap.mpr ⟨_,hit,all⟩))
  refine (sc.cut.same _ ne ?_).trans (off_read sc.retired ?_)
  · rw [ArchivePath.both_eq]
    exact disjoint_tails (List.nodup_append.mp (old_unique job)).2.1 hit tail
  rintro n
  obtain ⟨w,mw,iw⟩ := List.mem_flatMap.mp n
  exact ((sc.domain _).mp keep).2 (List.mem_flatMap.mpr ⟨w,mw,List.mem_of_mem_tail iw⟩)

theorem Scope.outside
    (cut : Outlook.Expanded job sc.data.archive pre sc.us sc.vs post left right) :
    sc.l = pre.map SiteData.addr ∧ sc.r = post.map SiteData.addr := by
  obtain ⟨l,r⟩ := Boundary.names job cut.cut
  rw [sc.left,List.map_append] at l
  rw [sc.right,List.map_append] at r
  exact ⟨List.append_cancel_right l,List.append_cancel_left r⟩

theorem Prepared.inputs
    (ok : Prepared q sc (archive:=archive) actual edit ctx rows book)
    (cut : Outlook.Expanded job sc.data.archive pre sc.us sc.vs post left right)
    (fresh : Extract.line archive
      ((leading ++ q.pass.result.fresh.map Prod.snd ++ trailing).map SiteData.addr)) :
    Block.Expanded.PathInputs q ctx pre post leading trailing := by
  obtain ⟨l,r⟩ := sc.outside cut
  constructor
  · rw [ok.places,List.map_append,←l,←r]
    exact sc.cut.path
  · rw [ok.live]
    exact fresh
  rw [ok.places]
  exact fun _ _ m _ mo => sc.owner_cell m mo

end Margin

end DCH.Unified.Merger.PhysMergerFinal.Finish
