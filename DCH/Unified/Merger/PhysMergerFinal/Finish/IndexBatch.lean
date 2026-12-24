module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexMarginOld
import Mathlib.Tactic

/-! Active allocated records are separate from nodes, retired tickets, and the caller’s memory. -/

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

structure Allocated (job : Work root I J K G u b flip p xs h f src out)
    (plan : Plan) (k archive boxes : Heap) (ids : List ℕ) (bg : Basis job := .original job) : Prop where
  fresh : ∀ i ∈ ids, i ∉ bg.ext ∧ ¬ Watch plan f i ∧ i ∉ archive ∧ i ∉ boxes
  unique : ids.Nodup
  writes : List.Forall₂ (fun j i => j.Written k i) plan.jobs ids
  static : ∀ i, i ∈ archive ∨ i ∈ boxes → i ∉ sites plan.jobs →
    k.lookup i = plan.frame.lookup i

end Indexing

namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)

include batch

theorem aux (m : i ∈ archive ∨ i ∈ boxes) :
    i ∈ wire.heap ∧ i ∉ (emitted events).map Event.slot ∧ i ∉ dividers (emitted events) := by
  have inv := batch.after_.inventory
  refine ⟨batch.partition.eq ▸ Finmap.mem_union.mpr (.inl (aux_in m)),?_,?_⟩
  · intro hit
    have ev : i ∈ CrossingWire.eventHeap (emitted events) := by
      rw [←Finmap.mem_keys,CrossingWire.eventHeap_keys,List.mem_toFinset];exact hit
    rcases m with m|m
    · exact batch.input.split _ ev (Finmap.mem_union.mpr (.inl m))
    exact inv.split.sep _ m (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl ev))))
  intro hit
  have div : i ∈ post := by rwa [←Finmap.mem_keys,batch.after_.dividerDomain,List.mem_toFinset]
  rcases m with m|m
  · exact inv.disjoint _ div (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl m))))
  exact inv.split.sep _ m (Finmap.mem_union.mpr (.inl div))

include actual edit
theorem event_unmarked (m : Marked job.data (emitted events) f i) :
    i ∉ (emitted events).map Event.slot := by
  intro hit
  have ev : i ∈ CrossingWire.eventHeap (emitted events) := by
    rw [←Finmap.mem_keys,CrossingWire.eventHeap_keys,List.mem_toFinset];exact hit
  have live : i ∈ activeRows boxes post archive events :=
    Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl ev)))))
  have _ := batch.watch actual edit m
  rcases m with (⟨d,n⟩|n)|n
  · obtain ⟨_,lk,_⟩ := node_info (List.mem_map.mp n).choose_spec.1
    exact batch.off live (by rw [←(List.mem_map.mp n).choose_spec.2];exact Finmap.mem_of_lookup_eq_some ((bg.nodes _ (by cases d <;> simp [Data.all,(List.mem_map.mp n).choose_spec.1])).trans lk))
  · have div : i ∈ post := by rwa [←Finmap.mem_keys,batch.after_.dividerDomain,List.mem_toFinset]
    exact batch.after_.inventory.disjoint _ div (Finmap.mem_union.mpr (.inl ev))
  exact batch.partition.sep _ live (Finmap.mem_union.mpr (.inr n))

theorem clean_rows (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (run : WithCuts (proposal job events div jobs pair w e' win) qs rs finalHeap)
    {left right : Word} (clean : CutUndo.Cleaned job left right finalHeap k) :
    ∃ middle, Bridged (proposal job events div jobs pair w e' win) qs rs middle ∧
      ∀ i ∈ middle, i ∉ bg.ext → (i ∈ wire.heap ∨ i ∉ pair.r.output.heap) →
        k.lookup i = middle.lookup i := by
  obtain ⟨middle,_,bridge,cut,renew⟩ := run.rows
  obtain ⟨s,t,z,sep,away⟩ := batch.duo actual edit w₀ e₀ pair bridge
  obtain ⟨u,one,two⟩ := z.results cut renew
  refine ⟨_,bridge,?_⟩
  intro i live off prior
  have safe (d) : i ∉ limbs job d :=
    fun m => off (Finmap.mem_keys.mp (bg.limbs_in d actual edit m))
  have l : i ∉ s.keys := by
    intro m
    rcases prior with n|n
    · exact sep _ (Finmap.mem_keys.mp m) n
    exact n (Finmap.mem_keys.mp (prep_grows pair.r (z.west.live
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ m))))))
  have r : i ∉ t.keys := by
    intro m
    rcases prior with n|n
    · exact away _ (Finmap.mem_keys.mp m) (Finmap.mem_keys.mp (prep_grows pair.l (Finmap.mem_keys.mpr n)))
    exact n (Finmap.mem_keys.mp (z.east.live
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ m)))))
  have lo := Replay.keep_outer one live (fun n => (Finset.mem_union.mp n).elim
    (fun n => safe false (pair.left.writes_in (Finset.mem_union_left _ (Finset.mem_union_right _ n)))) l)
    (fun n => safe false (pair.left.slab_writes n))
  have mem : i ∈ u := by rw [Finmap.mem_iff,lo];exact Finmap.mem_iff.mp live
  exact (clean.external_basis actual edit off).trans ((Replay.keep_outer two mem (fun n =>
    (Finset.mem_union.mp n).elim (fun n => safe true (pair.right.writes_in
      (Finset.mem_union_left _ (Finset.mem_union_right _ n)))) r)
    (fun n => safe true (pair.right.slab_writes n))).trans lo)

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
