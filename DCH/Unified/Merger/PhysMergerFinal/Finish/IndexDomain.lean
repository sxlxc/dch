module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexRelease
import Mathlib.Tactic

/-! Remove the divider tape, caller frame and event queue from the inventory. -/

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


theorem Hull_boxes_keys (tape : Hull.Boxes f h jobs) :
    h.keys = (jobs.map Job.box).toFinset ∪ f.keys := by
  induction jobs generalizing h with
  | nil => change h = f at tape; rw [tape]; simp
  | cons z js ih =>
    obtain ⟨⟨_,lk,_⟩,rest⟩ := tape
    have eq := ih rest
    have hit := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)
    rw [Finmap.keys_erase] at eq
    ext i
    have one := Finset.ext_iff.mp eq i
    simp only [List.map_cons,List.toFinset_cons,Finset.mem_union,Finset.mem_insert]
    by_cases same : i = z.box
    · simp [same,hit]
    simpa [same] using one

namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
include batch

theorem residual_keys {ids : List ℕ}
    (names : plan.events = emitted events) (prep : Prepared plan)
    (alloc : Allocated job plan k archive boxes ids bg)
    (domain : archive.keys = ((sta ++ change).flatMap SiteData.ids).toFinset) :
    (ids.toFinset ∪ (wire.heap.keys \ ((emitted events).map Event.slot).toFinset)) \
        ((plan.jobs.map Job.box).toFinset ∪ f.keys) =
      bg.ext.keys ∪ (extraIds sta change ids ps).toFinset := by
  rw [extraIds,List.toFinset_append,List.toFinset_append,←domain,←batch.after_.inventory.allocated]
  ext i
  simp only [Finset.mem_union,Finset.mem_sdiff,List.mem_toFinset,Finmap.mem_keys]
  constructor
  · rintro ⟨mi,away⟩
    rcases mi with fresh|⟨live,no⟩
    · exact .inr (.inr (.inl fresh))
    rw [batch.partition.eq] at live
    simp only [activeRows,Finmap.mem_union] at live
    rcases live with (b₀|p₀|e₀|a₀)|g₀|f₀
    · exact .inr (.inr (.inr b₀))
    · exact (away (.inl (by
        rwa [prep.box_ids,names,←List.mem_toFinset,←batch.after_.dividerDomain,Finmap.mem_keys]))).elim
    · exact (no (by
        rwa [←List.mem_toFinset,←CrossingWire.eventHeap_keys,Finmap.mem_keys])).elim
    · exact .inr (.inl a₀)
    · exact .inl (by rwa [←Finmap.mem_keys,←batch.scrub.batch.keys,Finmap.mem_keys])
    exact (away (.inr f₀)).elim
  intro m
  have aux (hit : i ∈ archive ∨ i ∈ boxes) :
      (i ∈ ids ∨ i ∈ wire.heap ∧ i ∉ (emitted events).map Event.slot) ∧
        ¬(i ∈ plan.jobs.map Job.box ∨ i ∈ f) := by
    obtain ⟨mem,ev,dv⟩ := batch.aux hit
    rw [prep.box_ids,names]
    exact ⟨.inr ⟨mem,ev⟩,fun n => n.elim dv (fun k =>
      batch.partition.sep _ (aux_in hit) (Finmap.mem_union.mpr (.inr k)))⟩
  rcases m with ext|a₀|id₀|b₀
  · obtain ⟨ev,div,_⟩ := batch.event_off (fun n => batch.off n ext)
    rw [prep.box_ids,names]
    exact ⟨.inr ⟨batch.ext_in ext,ev⟩,fun n => n.elim div (job.post.disjoint _ (Finmap.mem_keys.mp (bg.sub (Finmap.mem_keys.mpr ext))))⟩
  · exact aux (.inl a₀)
  · exact ⟨.inl id₀,fun n => (alloc.fresh _ id₀).2.1
      (n.elim (fun n => .inl (.inr n)) .inr)⟩
  exact aux (.inr b₀)

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
