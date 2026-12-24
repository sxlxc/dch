module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.Proposal
import Mathlib.Tactic

/-! The symbolic contact pairs determine the inserted owners independently of bypass arc proofs or the predecessor value from the final link pass. -/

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

open CrossingWire (ItemJobs)

theorem transfer_edges {other : List Job} {A : Inputs}
    (old : ItemJobs x ps jobs) (chosen : ItemJobs x ps other)
    (rows : ∀ d, SpineFront.LaneRows h d (x.lane d))
    (tag : ∀ d, TaggedLane.Tagged h (x.lane d) (x.jump d))
    (edges : ∀ j ∈ other, Ticket.Realized τ A j) :
    ∀ j ∈ jobs, Ticket.Realized τ A j := by
  induction old generalizing other with
  | nil => simp
  | @cons z ps js first tail ih =>
    cases chosen with
    | cons second rest =>
      intro j m
      rcases List.mem_cons.mp m with rfl|m
      · obtain ⟨lo,hi⟩ := Prod.mk.inj (Option.some.inj (first.pair.symm.trans second.pair))
        have left := Ticket.same_node (v:=first.left) (c:=second.left) rows tag
          (first.members List.mem_cons_self) (second.members List.mem_cons_self) lo
        have right := Ticket.same_node (v:=first.right) (c:=second.right) rows tag
          (first.members (.tail _ List.mem_cons_self)) (second.members (.tail _ List.mem_cons_self)) hi
        have target := edges _ List.mem_cons_self
        simpa only [Ticket.Realized,Ticket.Owner,CrossingWire.JobSpec.job,CrossingWire.Item.job,
          Job.owner,←left,←right] using target
      exact ih rest (fun _ n => edges _ (.tail _ n)) _ m

theorem WiredBatch.realized (a : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    {enc : Enclosed job mid}
    (all : ∀ᶠ τ in levels, ∃ p : First enc target elapsed τ, Reverse.Shelf p s events div)
    (frame : Heap) :
    ∀ᶠ τ in levels, ∀ j ∈ reheader frame jobs, Ticket.Realized τ (painted τ J G) j := by
  obtain ⟨other,order,known⟩ := Ticket.published_actual edit.pivot.2.2.2 all
    (valid_events search.stream) search.located a.marks a.after_.originals.1
  filter_upwards [known] with τ edge
  intro j m
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact transfer_edges a.order order job.post.lanes job.post.tagged edge z mz

theorem owner_rows {A : Inputs}
    (done : Bridged plan qs rs finalHeap)
    (real : ∀ z ∈ plan.jobs, Ticket.Realized τ A z) :
    ∃ ids, ids.Nodup ∧ List.Forall₂ (fun z i =>
      Job.Written z finalHeap i ∧
      atCrossing τ A z.site.polarity (z.site.assign (z.owner i)) (z.owner i) ∧
      (z.owner i).canonical τ A ∧ ((z.owner i).edge τ) ∈ (initialBridges A.left A.right).1)
      plan.jobs ids := by
  obtain ⟨_,ids,_,_,_,_,_,ins⟩ := done.rows
  refine ⟨ids,ins.unique,?_⟩
  have rows := ins.rows
  generalize plan.jobs = js at rows real ⊢
  clear ins
  induction rows with
  | nil => exact .nil
  | @cons z i _ _ written _ ih =>
    obtain ⟨own,edge⟩ := real _ List.mem_cons_self
    exact .cons ⟨written,(own i).1,(own i).2,edge⟩ (ih fun _ m => real _ (.tail _ m))

end DCH.Unified.Merger.PhysMergerFinal.Finish
