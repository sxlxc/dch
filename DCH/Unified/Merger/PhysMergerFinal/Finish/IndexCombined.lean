module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexBody
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexOwnerIds
import Mathlib.Tactic

/-! The physical order of the two segments accounts for all the fresh IDs once. -/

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
  {job : Start.Work root I J K G u b flip p xs h f src out} {bg : Basis job}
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

def extraIds (sta change : List SiteData) (ids : List ℕ) (ps : List Item) :=
  (sta ++ change).flatMap SiteData.ids ++ (ids ++ ps.flatMap Item.addrs)

theorem fresh_ids (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (image : PlainImage archive sta change) (alloc : Allocated job plan k archive boxes ids bg) :
    FreshIds job (extraIds sta change ids ps) bg := by
  have cross : ∀ i ∈ ps.flatMap Item.addrs, i ∈ boxes := by
    intro i m
    rw [←Finmap.mem_keys,batch.after_.inventory.allocated,List.mem_toFinset]
    exact m
  constructor
  · rw [extraIds,List.nodup_append,List.nodup_append]
    refine ⟨image.simple,⟨alloc.unique,batch.after_.inventory.unique,?_⟩,?_⟩
    · rintro i m j n rfl
      exact (alloc.fresh _ m).2.2.2 (cross _ n)
    rintro i m j n rfl
    rcases List.mem_append.mp n with n|n
    · exact (alloc.fresh _ n).2.2.1 (image.keys _ m)
    exact batch.outside (image.keys _ m) (cross _ n)
  intro i m
  rcases List.mem_append.mp m with m|m
  · exact batch.off (aux_in (.inl (image.keys _ m)))
  rcases List.mem_append.mp m with n|n
  · exact (alloc.fresh _ n).1
  exact batch.off (aux_in (.inr (cross _ n)))

theorem side_perm (ps : List Item) : (sideSites ps false ++ sideSites ps true).Perm
    (ps.map Item.site) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    cases e : p.site.polarity
    · simpa [sideSites,e] using ih.cons p.site
    simpa [sideSites,e] using (List.perm_middle (a:=p.site) (l₁:=sideSites ps false)
      (l₂:=sideSites ps true)).trans (ih.cons p.site)

theorem interleave {α : Type*} (l m n r : List α) :
    (l ++ m ++ (n ++ r)).Perm (l ++ n ++ (m ++ r)) := by
  simp only [List.append_assoc]
  exact (List.perm_append_comm_assoc m n r).append_left l

theorem prefix_perm (b : Bool) (tags : Relabel.Links) (sta change : List SiteData)
    (alloc : Allocated job plan k archive boxes ids bg)
    (match_ : plan.jobs.map Job.site = ps.map Item.site) :
    ((prefixRows plan ids ps sta change b tags false).flatMap SiteData.ids ++
      (prefixRows plan ids ps sta change b tags true).flatMap SiteData.ids).Perm
      (extraIds sta change ids ps) := by
  have plain : (plainSide b false sta change ++ plainSide b true sta change).Perm
      (sta ++ change) := by
    cases b
    · exact List.perm_append_comm
    exact .refl _
  simp only [prefixRows,refresh_keys,assignedSide,List.flatMap_append]
  apply (interleave _ _ _ _).trans
  rw [←List.flatMap_append,←List.flatMap_append,←List.map_append]
  exact (plain.flatMap_right _).append ((((side_perm ps).map _).flatMap_right _).trans
    (owner_ids alloc match_))

theorem archive_perm (alloc : Allocated job plan k archive boxes ids bg)
    (match_ : plan.jobs.map Job.site = ps.map Item.site)
    (arc : ∀ d, x.archive d =
      prefixRows plan ids ps sta change b tags d ++ refresh tags (bg.stock d)) :
    (x.both.flatMap SiteData.ids).Perm
      (extraIds sta change ids ps ++ (stockRows bg).flatMap SiteData.ids) := by
  rw [Data.both,arc,arc,List.flatMap_append,List.flatMap_append,List.flatMap_append,
    refresh_keys,refresh_keys,stockRows,List.flatMap_append]
  exact (interleave _ _ _ _).trans ((prefix_perm b tags sta change alloc match_).append_right _)

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
