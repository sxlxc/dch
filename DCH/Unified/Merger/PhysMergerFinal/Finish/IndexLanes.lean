module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexOwnerIds
import Mathlib.Tactic

/-! The complete locator, cache, and node set of the current lanes is injective and remains in the exterior. -/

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

variable {beforeHeap : Heap} {ls rt : Tip.Register} {c : Cut} {z : Choice job d}
  {pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩}


open Indexing
open HitBalance (edge)
variable {σ : Loc → Loc} {keep : Bool → List SiteData}

namespace Indexing
variable {left right : Word}

variable {ids : List ℕ} {row : Row} {z y' : SiteData} {j : Job} {it : Item}
  {ss : List SiteData} {word : Word}

open DisjointCoreCreate
variable {tags : Relabel.Links}

open ArchivePath (laneIds)
open TaggedLane
variable {v' : Loc}

theorem loc_side (job : Work root I J K G u b flip p xs h f src out)
    (m : v ∈ job.data.lane d) : v.side = d := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  exact ((job.post.lanes d).cells _ hi).1

theorem all_locations (job : Work root I J K G u b flip p xs h f src out) :
    (job.data.all.map Loc.addr).Nodup := by
  rw [Data.all,List.map_append,List.nodup_append]
  refine ⟨(job.post.lanes false).unique,(job.post.lanes true).unique,?_⟩
  intro i m j n e
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨q,mq,rfl⟩ := List.mem_map.mp n
  obtain rfl := address_inj job (in_all mv) (in_all mq) e
  exact Bool.false_ne_true ((loc_side job mv).symm.trans (loc_side job mq))

theorem node_ptr (job : Work root I J K G u b flip p xs h f src out)
    (mv : v ∈ job.data.all) : ∃ r, job.ext.lookup v.node = some r ∧ r 7 = .ptr v.addr := by
  obtain ⟨d,n⟩ := side_of_all mv
  obtain ⟨l,t,shape⟩ := List.append_of_mem n
  obtain ⟨_,_,_,_,lk⟩ := TaggedLane.read (job.post.tagged _) shape
  exact ⟨_,lk,rfl⟩

theorem lane_ids (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    (laneIds job.data).Nodup := by
  have nd := all_locations job
  rw [laneIds,List.nodup_append,List.nodup_append]
  refine ⟨⟨nd,?_,?_⟩,?_,?_⟩
  · apply nd.of_map.map_on
    intro v mv w mw eq
    obtain ⟨_,rv,pv⟩ := (Links.front job.post.lanes).back _ mv
    obtain ⟨_,rw,pw⟩ := (Links.front job.post.lanes).back _ mw
    change v.cache = w.cache at eq
    rw [eq] at rv
    cases Option.some.inj (rv.symm.trans rw)
    exact address_inj job mv mw (Word.ptr.inj (pv.symm.trans pw))
  · intro i m j n eq
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp n
    obtain ⟨_,a⟩ := side_of_all mv
    obtain ⟨_,b⟩ := side_of_all mw
    exact cache_ne job b a eq.symm
  · apply nd.of_map.map_on
    intro v mv w mw eq
    obtain ⟨_,rv,pv⟩ := node_ptr job mv
    obtain ⟨_,rw,pw⟩ := node_ptr job mw
    change v.node = w.node at eq
    rw [eq] at rv
    cases Option.some.inj (rv.symm.trans rw)
    exact address_inj job mv mw (Word.ptr.inj (pv.symm.trans pw))
  intro i m j n eq
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
  obtain ⟨d,md⟩ := side_of_all mv
  have limb : ∃ d, i ∈ limbs job d := by
    rcases List.mem_append.mp m with m|m <;>
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m <;> obtain ⟨_,a⟩ := side_of_all mw
    all_goals exact ⟨_,limb_loc a (by simp)⟩
  obtain ⟨_,key⟩ := limb
  exact lane_away actual edit key d (eq.symm ▸ List.mem_map_of_mem md)

theorem lane_live (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (m : i ∈ laneIds job.data) : i ∈ job.ext := by
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m <;>
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m <;> obtain ⟨d,a⟩ := side_of_all mw
    all_goals exact Finmap.mem_keys.mp ((view_ext actual edit d).live (limb_loc a (by simp)))
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  exact Finmap.mem_of_lookup_eq_some (node_ptr job mv).choose_spec.1

theorem lane_cuts (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (m : i ∈ laneIds job.data) (mc : c ∈ surviving job d) : i ∉ c.ids := by
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m <;>
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m <;> obtain ⟨d',a⟩ := side_of_all mw
    · exact fun n => (locator_off (surviving_shadow actual edit d) a (List.Subset.refl _)).1
        (List.mem_flatMap.mpr ⟨_,mc,n⟩)
    exact fun n => (locator_off (surviving_shadow actual edit d) a (List.Subset.refl _)).2
      (List.mem_flatMap.mpr ⟨_,mc,n⟩)
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨d',n⟩ := side_of_all mv
  exact fun key => lane_away actual edit (limb_cut mc key) d' (List.mem_map_of_mem n)

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
