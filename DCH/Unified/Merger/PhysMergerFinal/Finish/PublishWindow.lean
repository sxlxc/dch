module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WorkBank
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
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

open BackPrep (Source storeReg)
variable {M : ℕ} (v : Fin M → Word)

variable {w : SpineBack.Window}

structure PointsTo (j : LaneInputs M) (r : Fin (Space M) → Word)
    (w : SpineBack.Window) (d : Bool) : Prop where
  dirty : j.dirty.value r = SpineCore.Init.Ends.first (w.dirty d)
  limit : j.limit.value r = w.limit d

def laneArgs (j : LaneInputs M) (d : Bool) : Fin 6 → Source (Space M) :=
  ![j.dirty,j.limit,trimFingers M d 6,trimFingers M d 11,j.limit,.nil]

theorem lane_eq (d : Bool) (j : LaneInputs M)
    (supply : PointsTo j (signals q v) w d)
    (mid : (w.cuts d).mid.map Loc.addr = (picked q d).vs.map Loc.addr) :
    Dock.data (laneArgs j d) (signals q v) = BackPrep.lanePorts w d := by
  funext i
  fin_cases i
  · exact supply.dirty
  · exact supply.limit
  · refine (congrFun (trim_eq q v d) 6).trans ?_
    change front ((picked q d).vs.map Loc.addr) = front ((w.cuts d).mid.map Loc.addr)
    rw [mid]
  · refine (congrFun (trim_eq q v d) 11).trans ?_
    change optPtr ((picked q d).vs.map Loc.addr).getLast? = optPtr ((w.cuts d).mid.map Loc.addr).getLast?
    rw [mid]
  · exact supply.limit
  rfl

def lanePair (j : Bool → LaneInputs M) : Fin BackPrep.WindowWidth → Source (Space M) :=
  let a := laneArgs (j false) false
  let c := laneArgs (j true) true
  ![.copy (origin M (argIx 6)),.copy (origin M (argIx 7)),.copy (exteriorIx M 5),
    .copy (origin M (scanIx 4)),.copy (origin M (scanIx 7)),.nil,
    a 0,a 1,a 2,a 3,a 4,a 5,c 0,c 1,c 2,c 3,c 4,c 5]

theorem lanePair_eq (j : Bool → LaneInputs M)
    (supply : ∀ d, PointsTo (j d) (signals q v) w d)
    (mid : ∀ d, (w.cuts d).mid.map Loc.addr = (picked q d).vs.map Loc.addr)
    (post : w.right = job.right) (fresh : w.fresh = feeds q.pass 2) :
    Dock.data (lanePair j) (signals q v) = BackPrep.windowPorts w (Finish.saved job) := by
  have l := lane_eq q v false (j false) (supply _) (mid _)
  have h := lane_eq q v true (j true) (supply _) (mid _)
  funext i
  fin_cases i
  · exact (earlier q v _).trans (q.oldArg _)
  · exact (earlier q v _).trans (q.oldArg _)
  · refine (end_ q v 5).trans ?_
    change front job.right.tail = front (w.sites.post.tail.map SiteData.addr)
    rw [← post,SpineBack.Window.right]
    cases w.sites.post <;> rfl
  · refine (earlier q v _).trans ((q.stamp 4).trans ?_)
    change front (feeds q.pass 2) = front w.fresh
    rw [fresh]
  · refine (earlier q v _).trans ((q.stamp 7).trans ?_)
    change optPtr (feeds q.pass 2).getLast? = optPtr w.fresh.getLast?
    rw [fresh]
  · rfl
  · exact congrFun l 0
  · exact congrFun l 1
  · exact congrFun l 2
  · exact congrFun l 3
  · exact congrFun l 4
  · exact congrFun l 5
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3
  · exact congrFun h 4
  · exact congrFun h 5

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
