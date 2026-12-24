module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexExtCover
import Mathlib.Tactic

/-! The revised exterior contains exactly the new live graph, excluding explicitly released cut and site rows. -/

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

variable {extra cutLoss_ siteLoss : List ℕ} {dst : IncidentTable}

variable {bg : Basis job}

def outerIds (bg : Basis job) (tab : IncidentTable) :=
  activeIds bg ++ job.data.all.map (fun v => (tab v).addr)

theorem outer_sub (bg : Basis job) (tab : IncidentTable) :
    (outerIds bg tab).Sublist (extIds job tab) := (active_sub bg).append (List.Sublist.refl _)

theorem outer_cover (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab)
    (total : ∀ i ∈ job.data.both.flatMap SiteData.ids, i ∈ bg.ext →
      i ∈ (stockRows bg).flatMap SiteData.ids) :
    bg.ext.keys = (outerIds bg tab).toFinset := by
  ext i
  rw [List.mem_toFinset]
  constructor
  · intro m
    have old := bg.sub m
    rw [ext_cover actual edit loc,List.mem_toFinset] at old
    rcases List.mem_append.mp old with hit|hit
    · apply List.mem_append_left
      rcases List.mem_cons.mp hit with e|e
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons.mpr (.inr (List.mem_append.mpr
        ((List.mem_append.mp e).imp_right fun h => total _ h (Finmap.mem_keys.mp m))))
    exact List.mem_append_right _ hit
  intro m
  apply Finmap.mem_keys.mpr
  rcases List.mem_append.mp m with m|m
  · exact active_members bg actual edit m
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  obtain ⟨_,idx,key⟩ := loc v mv
  exact key.symm ▸ Finmap.mem_of_lookup_eq_some ((bg.index _ mv _ idx).trans idx.record)

theorem Projection.live_perm (pr : Projection job left right x σ)
    (node : ∀ v ∈ job.data.all, (σ v).node = v.node)
    (cols : ∀ v ∈ job.data.all, (dst (σ v)).addr = (tab v).addr)
    (cuts : ((x.cuts false ++ x.cuts true).flatMap Cut.ids ++ cutLoss_).Perm
      ((surviving job false ++ surviving job true).flatMap Cut.ids))
    (sites : (x.both.flatMap SiteData.ids ++ siteLoss).Perm
      (extra ++ (stockRows bg).flatMap SiteData.ids)) :
    (x.liveIds root dst ++ cutLoss_ ++ siteLoss).Perm (outerIds bg tab ++ extra) := by
  have lane : laneIds x = laneIds job.data := by
    rw [laneIds,pr.all,List.map_map,List.map_map,List.map_map]
    exact congrArg₂ List.append
      (congrArg₂ List.append (List.map_congr_left pr.addr) (List.map_congr_left pr.cache))
      (List.map_congr_left node)
  have columns : x.all.map (fun v => (dst v).addr) = job.data.all.map (fun v => (tab v).addr) := by
    rw [pr.all,List.map_map]
    exact List.map_congr_left cols
  rw [Data.liveIds,columns,outerIds,activeIds]
  change ((root :: (laneIds x ++ _ ++ _)) ++ _ ++ _ ++ _).Perm _
  rw [lane]
  apply List.perm_iff_count.mpr
  intro i
  have c := List.perm_iff_count.mp cuts i
  have a := List.perm_iff_count.mp sites i
  simp only [List.count_append,List.count_cons] at c a ⊢
  omega

theorem Projection.live (pr : Projection job left right x σ)
    (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) (node : ∀ v ∈ job.data.all, (σ v).node = v.node)
    (cols : ∀ v ∈ job.data.all, (dst (σ v)).addr = (tab v).addr)
    (cuts : ((x.cuts false ++ x.cuts true).flatMap Cut.ids ++ cutLoss_).Perm
      ((surviving job false ++ surviving job true).flatMap Cut.ids))
    (total : ∀ i ∈ job.data.both.flatMap SiteData.ids, i ∈ bg.ext →
      i ∈ (stockRows bg).flatMap SiteData.ids)
    (fresh : FreshIds job extra bg)
    (sites : (x.both.flatMap SiteData.ids ++ siteLoss).Perm
      (extra ++ (stockRows bg).flatMap SiteData.ids)) :
    (x.liveIds root dst ++ cutLoss_ ++ siteLoss).Nodup ∧
      (x.liveIds root dst).toFinset = (bg.ext.keys ∪ extra.toFinset) \
        (cutLoss_ ++ siteLoss).toFinset := by
  have perm := pr.live_perm node cols cuts sites
  have cover := outer_cover actual edit loc total
  have nd : (x.liveIds root dst ++ cutLoss_ ++ siteLoss).Nodup := by
    apply perm.nodup_iff.mpr
    rw [List.nodup_append]
    refine ⟨(ext_simple actual edit loc).sublist (outer_sub bg tab),fresh.unique,?_⟩
    rintro i m j n rfl
    exact fresh.off _ n (Finmap.mem_keys.mp (cover.symm ▸ List.mem_toFinset.mpr m))
  refine ⟨nd,?_⟩
  rw [cover,←List.toFinset_append]
  rw [List.append_assoc] at nd perm
  have sep := (List.nodup_append.mp nd).2.2
  ext i
  rw [Finset.mem_sdiff,List.mem_toFinset,List.mem_toFinset,List.mem_toFinset,
    ←perm.mem_iff,List.mem_append]
  exact ⟨fun m => ⟨.inl m,fun n => sep _ m _ n rfl⟩,fun a => a.1.resolve_right a.2⟩

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
