module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BridgeFrame
public import DCH.Unified.Merger.SpineFront.LocatorStage
public import DCH.Unified.Merger.SpineFront.PassageIsolated
import Mathlib.Tactic

/-! A flip lowers the pivot without changing the public hull link leading to it. -/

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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

open SpineFront ArchivePath TaggedLane CutList Extract Crossing Sweep
theorem HullRead.pivot_in (_w : HullRead job win) (actual : Built job)
    (fl : flip = true) : u p ∈ job.data.all.map Loc.addr := by
  obtain ⟨_,_,edited,_⟩ := actual
  obtain ⟨_,_,_,_,_,_,_,_,guard,_⟩ := edited.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  rw [guardChange,ite_eq_left fl] at change
  obtain ⟨_,_,_,_,_,eq,_⟩ := change
  obtain ⟨_,_,before⟩ := job.post.slab
  have mem : single job.x job.a job.lo job.hi ∈ job.data.lane b := by
    obtain ⟨l,r,_,span⟩ := job.post.model.span
    simp [span,eq]
  exact List.mem_map.mpr ⟨_,inAll mem,before.pivot⟩

theorem HullRead.leading (w : HullRead job win) (actual : Built job)
    (fl : flip = true) : Hull.Field job.ext win.pre 9 (.ptr (u p)) := by
  obtain ⟨_,_,edited,_⟩ := actual
  obtain ⟨_,tab,_,_,g₀,_,live,ov,guard,_,log⟩ := edited.audit
  obtain ⟨_,_,post,change⟩ := guard.slab
  obtain ⟨_,_,before⟩ := job.post.slab
  obtain ⟨l,r,shape⟩ := w.old
  have nd := live.graph.simple
  let ids := job.x.hull.map Loc.addr
  have hi : l.length < ids.length := by simp [ids,shape]
  have pt : ids[l.length] = win.pre := by simp [ids,shape]
  have idx := nd.idxOf_getElem _ hi
  change ids.idxOf ids[l.length] = _ at idx
  rw [pt] at idx
  have mem : win.pre ∈ ids := by simp [ids,shape]
  obtain ⟨v,mv,eq⟩ := List.mem_map.mp mem
  have mall := live.graph.hull mv
  have ne : v ≠ job.a.pivot := by
    intro n
    have off : win.pre = u p := eq.symm.trans ((congrArg Loc.addr n).trans before.pivot)
    have distinct := nd
    rw [shape,off] at distinct
    exact (List.nodup_cons.mp (List.nodup_append.mp distinct).2.1).1 List.mem_cons_self
  obtain ⟨d,md⟩ := Ticket.locate mall
  obtain ⟨i,ix,ex⟩ := List.mem_iff_getElem.mp md
  obtain ⟨_,_,_,z,t,ports,read⟩ := (live.graph.lanes d).cells i ix
  rw [ex] at read ports
  rw [Data.hullLinks,eq,ite_eq_left mem] at ports
  have end_ : t = .ptr (u p) := by
    apply ports.2.trans
    rw [idx,DisjointCore.next,shape,List.getElem?_append_right (by omega)]
    simp [optPtr]
  rw [←eq]
  refine ⟨viewLoc g₀ v.addr (locRow v (prev ((job.x.lane d).map Loc.addr) i) (DisjointCore.next ((job.x.lane d).map Loc.addr) i) z t) (tab v),?_,end_⟩
  rw [log.read live.graph (archiveOff.old live.graph (List.mem_append_left _ (loc_key mall)))
    (fun _ hit => (writes_off live hit).2.2.2 (List.mem_map_of_mem mall))]
  have no {z} (m : z ∈ [job.lo,job.a.pivot,job.hi]) : guardTarget job.a.pivot z ≠ some v.addr := by
    intro hit
    obtain ⟨c,mc,e⟩ := List.mem_map.mp (live.graph.shortcut _ (inAll (anchor_lane post.near m))
      _ (guardTarget_eq_some.mp hit).2)
    exact (List.nodup_append.mp (List.nodup_append.mp (List.nodup_cons.mp
      live.graph.unique).2).1).2.2 _ (loc_key mall) _
        (List.mem_flatMap.mpr ⟨_,Cut.both mc,List.mem_cons_self⟩) e.symm
  rw [guardChange,ite_eq_left fl] at change
  obtain ⟨_,_,_,_,_,_,drop,rfl⟩ := change
  have mp := inAll (anchor_lane post.near (show job.a.pivot ∈ [job.lo,job.a.pivot,job.hi] by simp))
  rw [Passage.complete,Passage.patch_ne (post.pivot_old (loc_key mall)),repaired,retarget,updField_lookup_ne _ _ (no (z:=job.lo) (by simp)),
    updField_lookup_ne _ _ (no (z:=job.hi) (by simp)),
    drop.lane_lookup live.graph (loc_key mall),lowered,flipHeap,
    Finmap.lookup_insert_of_ne _ ((live.graph.separate mall mp).2 ne).1,
    Finmap.lookup_insert_of_ne _ (node_apart live.graph mall mp).1,
    Finmap.lookup_insert_of_ne _ (live.graph.separate mall mp).1,
    post.keep _ (List.mem_append_left _ (loc_key mall))]
  exact view_read live ov mall (live.placed.loc _ (List.mem_toFinset.mpr mall) _ read)

end DCH.Unified.Merger.PhysMergerFinal.Finish
