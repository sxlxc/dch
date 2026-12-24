module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexBody
import Mathlib.Tactic

/-! The incident columns are disjoint from each other and from the entire surviving exterior. -/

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

theorem table_not_node (loc : Located job tab) (mv : v ∈ job.data.all)
    (m : v' ∈ job.data.all) : (tab v).addr ≠ v'.node := by
  obtain ⟨u,⟨_,lk⟩,id⟩ := loc v mv
  obtain ⟨_,n⟩ := side_of_all m
  obtain ⟨pre,tail,span⟩ := List.append_of_mem n
  obtain ⟨_,_,_,_,rd⟩ := TaggedLane.read (job.post.tagged _) span
  intro eq
  rw [←eq,id] at rd
  have bit : optPtr u.contactLeft = Word.scalar v'.point.pt.1 :=
    congrFun (Option.some.inj (lk.symm.trans rd)) 0
  cases e : u.contactLeft <;> simp [e,optPtr] at bit

theorem table_live (loc : Located job tab) (mv : v ∈ job.data.all) :
    (tab v).addr ∈ job.ext := by
  obtain ⟨u,⟨_,lk⟩,id⟩ := loc v mv
  rw [id]
  exact Finmap.mem_of_lookup_eq_some lk

theorem table_off (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) (mv : v ∈ job.data.all) : (tab v).addr ∉ retainedIds job := by
  intro m
  rcases List.mem_cons.mp m with eq|m
  · exact table_away actual edit loc (d:=false) (Finset.mem_insert_self ..) v mv eq
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · rcases List.mem_append.mp m with m|m <;>
          obtain ⟨z,mz,eq⟩ := List.mem_map.mp m <;>
          obtain ⟨d,md⟩ := side_of_all mz
        all_goals exact table_away actual edit loc (limb_loc md (by simp)) v mv eq.symm
      obtain ⟨z,mz,eq⟩ := List.mem_map.mp m
      exact table_not_node loc mv mz eq.symm
    obtain ⟨c,mc,key⟩ := List.mem_flatMap.mp m
    rcases List.mem_append.mp mc with u|u
    all_goals exact table_away actual edit loc (limb_cut u key) v mv rfl
  have leg : Legacy job.x root (tab v).addr :=
    .inr (((sites_sub job).flatMap SiteData.ids).subset m)
  exact (leg.index actual edit loc mv).2.2.2 rfl

def extIds (job : Work root I J K G u b flip p xs h f src out) (tab : IncidentTable) :=
  retainedIds job ++ job.data.all.map (fun v => (tab v).addr)

theorem ext_simple (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) : (extIds job tab).Nodup := by
  rw [extIds,List.nodup_append]
  refine ⟨retained_simple actual edit loc,
    (all_locations job).of_map.map_on (layout_unique actual edit loc).1,?_⟩
  rintro i m j n rfl
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
  exact table_off actual edit loc mv m

theorem ext_subset (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) : (extIds job tab).toFinset ⊆ job.ext.keys := by
  intro i mi
  rw [List.mem_toFinset] at mi
  apply Finmap.mem_keys.mpr
  rcases List.mem_append.mp mi with m|m
  · exact ext_members actual edit m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  exact table_live loc mv

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
