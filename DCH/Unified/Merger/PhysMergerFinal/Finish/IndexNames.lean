module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexRetag
import Mathlib.Tactic

/-! Closing the two reindex paths from the semantic references and the published header chains. -/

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

structure Names (x : Data) (d : Bool) (z : SiteData) : Prop where
  vertex : ∀ hi, (z.endAt hi).vertex ∈ x.all
  lines : ∀ hi, ∀ l ∈ (z.endAt hi).line,
    l.a ∈ x.all ∧ l.b ∈ x.all ∧ x.hitSource l ∧ ∀ v ∈ l.hitB, x.hitPoint v
  wall : ∀ hi, (z.endAt hi).kind = .established →
    ∃ l ∈ (z.endAt hi).line, l.hitB.isSome → l.hitA.isSome
  owner : z.owner ≠ none → z.inner = []
  span : z.owner = none → Log.Slice x d z

theorem Names.descriptor (a : Names x d z) (live : LinkedSite k z) (hi) :
    (z.endAt hi).stored x k := by
  refine ⟨a.vertex _,?_,?_⟩
  · cases hi
    · exact live.low
    exact live.high
  intro l m
  obtain ⟨one,two,src,all⟩ := a.lines _ _ m
  exact ⟨one,two,live.lines _ (by cases hi;exact .inl m;exact .inr m),src,all⟩

theorem NewRows.records (a : NewRows plan k archive boxes ids ss)
    (names : ∀ z ∈ ss, Names x d z)
    (chain : Walk plan.frame 1 (ss.map SiteData.addr)) : Records x k d ss := by
  intro pre z tail eq
  have mem : z ∈ ss := by rw [eq];simp
  have n := names _ mem
  have physical := (a z mem).1
  refine ⟨?_,n.descriptor physical.linked false,n.descriptor physical.linked true,
    n.wall,n.owner,n.span⟩
  rw [eq,List.map_append,List.map_cons] at chain
  obtain ⟨_,rd,next⟩ := chain.head
  obtain ⟨_,lk,fields⟩ := physical.forward _ rd
  obtain ⟨p,q,l,r,hd⟩ := physical.linked.header
  cases Option.some.inj (lk.symm.trans hd)
  have e : q = Archive.top tail := (fields 1 rfl).trans next
  exact ⟨p,l,r,.nil,e ▸ hd⟩

def prefixRows (plan : Plan) (ids : List ℕ) (ps : List Item) (sta change : List SiteData)
    (b : Bool) (tags : Relabel.Links) (d : Bool) :=
  refresh tags (assignedSide plan.jobs ids ps sta change b d)

structure Forecast (job : Work root I J K G u b flip p xs h f src out)
    (left right : Word) (plan : Plan) (ps : List Item) (sta change : List SiteData)
    (ids : List ℕ) (x : Data) (tags : Relabel.Links) (bg : Basis job := .original job) : Prop where
  projection : Projection job left right x (Relabel.loc tags)
  body : x.bodyIds.Nodup
  archive : ∀ d, x.archive d =
    prefixRows plan ids ps sta change b tags d ++ refresh tags (bg.stock d)
  names : ∀ d, ∀ z ∈ prefixRows plan ids ps sta change b tags d, Names x d z
  targets : ∀ d, Targets x d (x.archive (!d))
  bound : Bounded x
  reverse : ∀ d, ∀ c ∈ surviving job d, ∃ k ∈ x.cuts d, c.addr = k.addr

variable {bg : Basis job} (fc : Forecast job left right plan ps sta change ids x tags bg)
include fc

theorem Forecast.disjoint :
    let fresh := prefixRows plan ids ps sta change b tags
    ∀ i ∈ (fresh true).flatMap SiteData.ids, i ∉ (fresh false).flatMap SiteData.ids := by
  have nd := fc.body
  simp only [Data.bodyIds,Data.ids,List.tail_cons,List.nodup_append,Data.both,
    fc.archive,List.flatMap_append] at nd
  exact fun i m n => nd.2.1.2.2 _ (List.mem_append_left _ n) _ (List.mem_append_left _ m) rfl

end Indexing

end DCH.Unified.Merger.PhysMergerFinal.Finish
