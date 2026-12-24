module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSealed
import Mathlib.Tactic

/-! The blank renewal pass returns exactly the retirement complement. -/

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


namespace Replay
open DisjointCoreCreate
open SymbolicCreate
variable {j : Fin 10} {m : TieBookWrapper.Mem} {p' : Slab.Plan}
  {z : Choice job d} {a : Preparation (cutHeadField d) d m}


theorem prep_keys {k t b₀ : Heap}
    (z₀ : Slab.Footprint a.plan a.output.heap b₀ t k) (sep : t.Disjoint m.heap) :
    a.output.heap.keys = m.heap.keys ∪ t.keys := by
  obtain ⟨other,eq,apart,card,_⟩ := z₀.renew.scratch
  change t ∪ k = other ∪ k at eq
  have size : t.keys.card = a.w.size := by
    have key := congrArg (fun h : Heap => h.keys.card) eq
    change (t ∪ k).keys.card = (other ∪ k).keys.card at key
    rw [rows_union_card z₀.scratchSep,rows_union_card apart,card,a.spec.2.2.1] at key
    omega
  have fresh : t.keys ⊆ a.output.heap.keys :=
    (Finset.subset_union_right.trans Finset.subset_union_left).trans
      (Finset.subset_union_left.trans z₀.live)
  symm
  apply Finset.eq_of_subset_of_card_le (Finset.union_subset (prep_grows a) fresh)
  rw [Finset.card_union_of_disjoint, size]
  · exact a.spec.1.output_size
  exact Finset.disjoint_left.mpr fun _ hi ht => sep _ (Finmap.mem_keys.mp ht) (Finmap.mem_keys.mp hi)

theorem blank_result {g h : Heap} (ok : z.Fits z.blank a)
    (run : Slab.Result a.plan j g h) : h.keys = g.keys := by
  obtain ⟨k,written,rfl⟩ := run.output
  obtain ⟨b,cs,ws,_,tape,eq,_,_,rfl⟩ := written.parts
  rw [ok.plan.2.1] at eq
  have nil : cs = [] := List.map_eq_nil_iff.mp eq
  simp only [updField_keys,Slab.Hook.result,Slab.Hook.keys,Mark.sameKeys,Finmap.keys_union,
    Slab.clear_keys,tape.keys,nil,List.flatMap_nil,List.toFinset_nil,Finset.empty_union]

end Replay

end DCH.Unified.Merger.PhysMergerFinal.Finish
