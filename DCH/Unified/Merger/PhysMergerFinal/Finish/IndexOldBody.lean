module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexLanes
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexPost
import Mathlib.Tactic

/-! Exact ownership and liveness of the rows left on the exterior chains. -/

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

open TaggedLane
variable {v' : Loc}

open ArchivePath (laneIds)

theorem cuts_sub (job : Work root I J K G u b flip p xs h f src out) (d : Bool) :
    (surviving job d).Sublist (job.x.cuts d) := by
  unfold surviving CutList.retainedCuts
  split
  · exact List.filter_sublist
  exact .refl _

theorem sites_sub (job : Work root I J K G u b flip p xs h f src out) :
    job.data.both.Sublist job.x.both := by
  rw [Data.both,job.post.archive]
  exact List.filter_sublist.append List.filter_sublist

theorem sites_live (job : Work root I J K G u b flip p xs h f src out)
    (m : i ∈ job.data.both.flatMap SiteData.ids) : i ∈ job.ext := by
  obtain ⟨z,mz,n⟩ := List.mem_flatMap.mp m
  have old := (sites_sub job).subset mz
  obtain ⟨d,mem⟩ : ∃ d, z ∈ job.data.archive d :=
    (List.mem_append.mp mz).elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)
  have live := job.post.residents d z mem
  have line {q : BoundRec} (rd : q.stored job.x job.ext)
      (m : i ∈ (q.line.map Line.addr).toList) : i ∈ job.ext := by
    obtain ⟨l,ml,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp m)
    exact Finmap.mem_of_lookup_eq_some (rd.2.2 _ ml).2.2.1
  have key : i ∈ job.x.ids root :=
    (show Legacy job.x root i from .inr (List.mem_flatMap.mpr ⟨z,old,n⟩)).mem
  simp only [SiteData.ids,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with ((((rfl|rfl|rfl)|n)|n)|n)|n
  · exact (job.post.chains.1.path d).1.member (List.mem_map_of_mem mem)
  · exact Finmap.mem_of_lookup_eq_some live.lo.2.1
  · exact Finmap.mem_of_lookup_eq_some live.hi.2.1
  · exact line live.lo n
  · exact line live.hi n
  · obtain ⟨o,mo,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp n)
    have good : o ∉ damageOwners job.x job.lo job.a.pivot job.hi := by
      rw [job.post.archive] at mem
      have no := of_decide_eq_true (List.mem_filter.mp mem).2
      intro bad
      exact no (.inl (ownerSites_iff.mpr ⟨z,old,o,mo,bad,rfl⟩))
    obtain ⟨base,_,_,_,live,ov,_⟩ := job.post.indices
    have m : o.addr ∈ base := by
      rw [←Finmap.mem_keys,live.graph.cover,List.mem_toFinset]
      exact key
    rw [Finmap.mem_iff,job.post.owners _ old _ mo good]
    have ext : o.addr ∈ h := by
      rw [←Finmap.mem_keys,ov.keys,Finmap.mem_keys]
      exact live.placed.old m
    exact Finmap.mem_iff.mp ext
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp (Finset.mem_toList.mp n))
  exact Finmap.mem_of_lookup_eq_some (live.stored _ _ lk)

theorem old_unique (job : Work root I J K G u b flip p xs h f src out) :
    ((surviving job false ++ surviving job true).flatMap Cut.ids ++
      job.data.both.flatMap SiteData.ids).Nodup := by
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have nd := (List.nodup_cons.mp live.graph.unique).2
  rw [List.append_assoc] at nd
  refine List.Nodup.sublist ?_ (List.nodup_append.mp nd).2.1
  exact (((cuts_sub job false).append (cuts_sub job true)).flatMap Cut.ids).append
    ((sites_sub job).flatMap SiteData.ids)

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
