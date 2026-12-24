module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexImages
public import DCH.Unified.Merger.DisjointCoreCreate.IncidentSite
import Mathlib.Tactic

/-! Retagging the physical site records preserves their footprints, links, and hit destinations. -/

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
variable {tags : DisjointCoreCreate.Relabel.Links}

abbrev refresh (tags : DisjointCoreCreate.Relabel.Links) (ss : List SiteData) :=
  ss.map (DisjointCoreCreate.Incident.site tags)

theorem refresh_addr (tags : DisjointCoreCreate.Relabel.Links) (ss : List SiteData) :
    (refresh tags ss).map SiteData.addr = ss.map SiteData.addr := by rw [refresh,List.map_map];rfl

theorem refresh_keys (tags : DisjointCoreCreate.Relabel.Links) (ss : List SiteData) :
    (refresh tags ss).flatMap SiteData.ids = ss.flatMap SiteData.ids := by
  simp only [refresh,List.flatMap_map,DisjointCoreCreate.Incident.siteIds]

theorem Refers.refresh (a : Refers l ss) (tags : Relabel.Links) :
    Refers l (Indexing.refresh tags ss) := by
  refine ⟨(refresh_addr _ _).trans a.addresses,?_⟩
  simp only [Indexing.refresh,List.map_map,Function.comp_def,Incident.site,List.length_map]
  exact a.sizes

theorem refresh_targets (tags : Relabel.Links) (ss : List SiteData) :
    List.Forall₂ SameTargets ss (refresh tags ss) := by
  induction ss with
  | nil => exact .nil
  | cons z ss ih =>
    refine .cons ⟨rfl,fun d => ?_⟩ ih
    have lifted : (Incident.site tags z).endAt d = Incident.bound tags (z.endAt d) := by cases d <;> rfl
    rw [lifted]
    generalize z.endAt d = u
    cases e : u.line with
    | none => simp [targetAddr,Incident.bound,e]
    | some l =>
      cases hv : l.hitA <;> simp [targetAddr,Incident.bound,Incident.line,e,hv,Relabel.loc]

theorem Snapshot.refresh (a : Snapshot plan k z) (tags : Relabel.Links) :
    Snapshot plan k (Incident.site tags z) := by
  have h := a.linked
  refine ⟨⟨?_,?_,?_,?_,h.tree,h.closed,?_⟩,a.forward,?_⟩
  · obtain ⟨p,q,l,r,rd⟩ := h.header
    refine ⟨p,q,l,r,?_⟩
    simpa [Incident.site,Incident.bound,SiteData.flags,siteRow,Option.map_map,Function.comp_def,
      Incident.owner] using rd
  · rw [Incident.site,Incident.boundRow_eq];exact h.low
  · rw [Incident.site,Incident.boundRow_eq];exact h.high
  · intro u m
    have src : ∃ l, (l ∈ z.lo.line ∨ l ∈ z.hi.line) ∧ Incident.line tags l = u := by
      rcases m with m|m
      · obtain ⟨l,mem,eq⟩ := Option.map_eq_some_iff.mp m
        exact ⟨_,.inl mem,eq⟩
      obtain ⟨l,mem,eq⟩ := Option.map_eq_some_iff.mp m
      exact ⟨_,.inr mem,eq⟩
    obtain ⟨l,mem,rfl⟩ := src
    simpa [Incident.line,lineRow,Option.map_map,Function.comp_def,Relabel.loc] using h.lines l mem
  · rw [Incident.entries]
    exact h.splitter
  intro o m
  obtain ⟨o',mem,rfl⟩ := Option.map_eq_some_iff.mp m
  exact a.owner o' mem

theorem NewRows.refresh (a : NewRows plan k archive boxes ids ss) (tags : Relabel.Links) :
    NewRows plan k archive boxes ids (Indexing.refresh tags ss) := by
  intro z m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  exact ⟨(a _ my).1.refresh tags,fun _ n => (a _ my).2 _ (by rwa [Incident.siteIds] at n)⟩

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
