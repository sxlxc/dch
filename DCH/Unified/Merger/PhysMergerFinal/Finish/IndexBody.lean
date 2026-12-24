module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexOldBody
import Mathlib.Tactic

/-! The exterior and fresh records form a disjoint inventory for arbitrary archive reorderings. -/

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

def retainedIds (job : Work root I J K G u b flip p xs h f src out) : List ℕ :=
  root :: (laneIds job.data ++ (surviving job false ++ surviving job true).flatMap Cut.ids ++
    job.data.both.flatMap SiteData.ids)

theorem ext_members (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (mem : i ∈ retainedIds job) : i ∈ job.ext := by
  rcases List.mem_cons.mp mem with rfl|m
  · exact Finmap.mem_of_lookup_eq_some job.post.chains.2.choose_spec.1
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · exact lane_live actual edit m
    obtain ⟨c,mc,n⟩ := List.mem_flatMap.mp m
    rcases List.mem_append.mp mc with u|u
    all_goals exact Finmap.mem_keys.mp ((view_ext actual edit _).live (limb_cut u n))
  exact sites_live job m

theorem retained_simple (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) : (retainedIds job).Nodup := by
  have old {i} (m : i ∈ job.data.both.flatMap SiteData.ids) :
      i ∈ job.x.both.flatMap SiteData.ids := ((sites_sub job).flatMap SiteData.ids).subset m
  have sep {i} (m : Legacy job.x root i) : i ∉ laneIds job.data := by
    intro hit
    rcases List.mem_append.mp hit with u|u
    · rcases List.mem_append.mp u with n|n <;> obtain ⟨v,mv,rfl⟩ := List.mem_map.mp n
      · exact (m.index actual edit loc mv).1 rfl
      exact (m.index actual edit loc mv).2.1 rfl
    obtain ⟨v,mv,rfl⟩ := List.mem_map.mp u
    exact (m.index actual edit loc mv).2.2.1 rfl
  rw [retainedIds,List.append_assoc,List.nodup_cons,List.nodup_append]
  refine ⟨?_,lane_ids actual edit,old_unique job,?_⟩
  · intro h
    rcases List.mem_append.mp h with h|h
    · exact sep (.inl rfl) h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨c,mc,n⟩ := List.mem_flatMap.mp h
      have a : Legacy job.x root root := .inl rfl
      rcases List.mem_append.mp mc with u|u
      all_goals exact a.no_cut u n
    obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
    exact (List.nodup_cons.mp live.graph.unique).1 (List.mem_append_right _ (old h))
  rintro i m j n rfl
  rcases List.mem_append.mp n with n|n
  · obtain ⟨c,mc,key⟩ := List.mem_flatMap.mp n
    rcases List.mem_append.mp mc with u|u
    all_goals exact lane_cuts actual edit m u key
  exact sep (.inr (old n)) m

def stockRows (bg : Basis job) := bg.stock false ++ bg.stock true

theorem stock_sub (bg : Basis job) : (stockRows bg).Sublist job.data.both :=
  (bg.keep false).append (bg.keep true)

def activeIds (bg : Basis job) : List ℕ :=
  root :: (laneIds job.data ++ (surviving job false ++ surviving job true).flatMap Cut.ids ++
    (stockRows bg).flatMap SiteData.ids)

theorem active_sub (bg : Basis job) : (activeIds bg).Sublist (retainedIds job) :=
  ((List.Sublist.refl _).append ((stock_sub bg).flatMap _)).cons_cons _

theorem active_members (bg : Basis job) (actual : Start.Built job)
    (edit : PerturbedEdit I K b p xs J G flip) (mem : i ∈ activeIds bg) : i ∈ bg.ext := by
  have old := ext_members actual edit ((active_sub bg).subset mem)
  rcases List.mem_cons.mp mem with rfl|m
  · exact Finmap.mem_of_lookup_eq_some (bg.root_row _ job.post.chains.2.choose_spec.1).choose_spec.1
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · rcases List.mem_append.mp m with m|m
      · rcases List.mem_append.mp m with m|m <;>
          obtain ⟨w,mw,rfl⟩ := List.mem_map.mp m <;> obtain ⟨d,a⟩ := side_of_all mw
        all_goals exact Finmap.mem_keys.mp (bg.limbs_in d actual edit (limb_loc a (by simp)))
      obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
      rw [Finmap.mem_iff,bg.nodes _ mv]
      exact Finmap.mem_iff.mp old
    obtain ⟨c,mc,n⟩ := List.mem_flatMap.mp m
    rcases List.mem_append.mp mc with u|u
    all_goals exact Finmap.mem_keys.mp (bg.limbs_in _ actual edit (limb_cut u n))
  obtain ⟨z,mz,n⟩ := List.mem_flatMap.mp m
  rcases List.mem_append.mp mz with u|u <;> exact bg.site _ z u i n old

variable {bg : Basis job}

structure FreshIds (job : Work root I J K G u b flip p xs h f src out)
    (extra : List ℕ) (bg : Basis job := .original job) : Prop where
  unique : extra.Nodup
  off : ∀ i ∈ extra, i ∉ bg.ext

variable {extra : List ℕ}

theorem Projection.body (pr : Projection job left right x σ)
    (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) (node : ∀ v ∈ job.data.all, (σ v).node = v.node)
    (cuts : ((x.cuts false ++ x.cuts true).flatMap Cut.ids).Subperm
      ((surviving job false ++ surviving job true).flatMap Cut.ids))
    (fresh : FreshIds job extra bg) (sites : (x.both.flatMap SiteData.ids).Subperm
      (extra ++ (stockRows bg).flatMap SiteData.ids)) :
    (x.ids root).Nodup := by
  have lane : laneIds x = laneIds job.data := by
    rw [laneIds,pr.all,List.map_map,List.map_map,List.map_map]
    exact congrArg₂ List.append
      (congrArg₂ List.append (List.map_congr_left pr.addr) (List.map_congr_left pr.cache))
      (List.map_congr_left node)
  have nd : (activeIds bg ++ extra).Nodup := List.nodup_append.mpr
    ⟨(retained_simple actual edit loc).sublist (active_sub bg),fresh.unique,fun i m j n eq =>
      fresh.off _ n (eq ▸ active_members bg actual edit m)⟩
  have sub : (x.ids root).Subperm (activeIds bg ++ extra) := by
    change (root :: (laneIds x ++ _ ++ _)).Subperm _
    rw [lane,activeIds,List.cons_append,List.append_assoc _ _ extra]
    exact (List.Subperm.refl [root]).append (((List.Subperm.refl _).append cuts).append
      (sites.trans List.perm_append_comm.subperm))
  obtain ⟨_,perm,sl⟩ := List.subperm_iff.mp sub
  exact List.Nodup.sublist sl (perm.nodup_iff.mpr nd)

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
