module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveSegment
import Mathlib.Tactic

/-! Distinct physical names suffice to transport both chains through the two site routines. -/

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


open ArchivePath (Both)
variable {ids : List ℕ} {tags : DisjointCoreCreate.Relabel.Links}
  {left right : Word}
  {westSite : FreshSites (segment job ps sta change false)}
  {eastSite : FreshSites (segment job ps sta change true)}

namespace Previous

theorem cardinal (nd : (x.liveIds root tab).Nodup) :
    (root :: ((x.archive false).map SiteData.addr ++ (x.archive true).map SiteData.addr)).Nodup ∧
    ∀ i ∈ (x.archive false).map SiteData.addr ++ (x.archive true).map SiteData.addr,
      ¬ (Indexing.layout x tab).mutable i := by
  obtain ⟨body,_,off⟩ := List.nodup_append.mp nd
  obtain ⟨top,others⟩ := List.nodup_cons.mp body
  obtain ⟨_,distinct,dis⟩ := List.nodup_append.mp others
  rw [←List.map_append]
  change (root :: x.both.map SiteData.addr).Nodup ∧ _
  have sub := address_list x.both
  refine ⟨List.nodup_cons.mpr ⟨fun n => top (List.mem_append_right _ (sub.subset n)),
    sub.nodup distinct⟩,?_⟩
  rintro i m (n|n)
  · exact dis _ (List.mem_append_right _ ((Cut.addr_sub _).subset n)) _ (sub.subset m) rfl
  exact off _ (List.mem_cons_of_mem _ (List.mem_append_right _ (sub.subset m))) _ n rfl

theorem arranged {head : Bool → List SiteData} {tail : Bool → List ℕ}
    {P : ℕ → Prop} {us vs : List Reindex.Update}
    (shape : ∀ d, (x.archive d).map SiteData.addr = (head d).map SiteData.addr ++ tail d)
    (run : Finished (Indexing.layout x tab) P h (splice root (tail false) (head false))
      (splice root (tail true) (head true)) us vs)
    (parts : ∀ d, Both h ((head d).map SiteData.addr) ∧ Both h (tail d))
    (nd : (x.liveIds root tab).Nodup) :
    ∀ d, Both (siteHeap (replaces (splice root (tail false) (head false)) us)
      (replaces (splice root (tail true) (head true)) vs) h) ((x.archive d).map SiteData.addr) := by
  obtain ⟨unique,safe⟩ := cardinal nd
  rw [shape false,shape true] at unique safe
  obtain ⟨l,r⟩ := pair run (parts false).1 (parts false).2 (parts true).1 (parts true).2 unique safe
  intro d
  rw [shape d]
  cases d
  · exact l
  exact r
end Previous

end DCH.Unified.Merger.PhysMergerFinal.Finish
