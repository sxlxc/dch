module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexExtFilter
import Mathlib.Tactic

/-! Every exterior row is accounted for by a retained object or an incident column. -/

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

open SpineFront
variable {before : Heap} {test : ℕ → Bool}

theorem old_count {prior : IncidentTable} (actual : Start.Built job) (tab : IncidentTable)
    (graph : Graph job.x root before)
    (sep : ∀ i, test i = true →
      i ∉ cutLoss (obsolete job.x b job.a job.lo job.hi flip xs) ∧
      i ∉ pivotLoss job.a flip prior ∧
      (i ∉ job.owned ∧ ¬ownerLoss job.x job.lo job.a.pivot job.hi i)) :
    ((job.x.liveIds root prior).filter test).length + (if flip then 0 else 4*xs.length) ≤
      (extIds job tab).length := by
  have sites := restricted_sites job graph (test:=test) (fun i ok => (sep _ ok).2.2)
  have left := restricted_cuts job (test:=test) (fun i ok => (sep _ ok).1) false
  have right := restricted_cuts job (test:=test) (fun i ok => (sep _ ok).1) true
  have dead {i} (m : i ∈ pivotLoss job.a false prior) (e : flip = false) :
      test i = false := by
    by_contra! h
    exact (sep i (Bool.eq_true_of_not_eq_false h)).2.1 (e.symm ▸ m)
  have one := restricted_lane actual Loc.addr (test:=test) (dead (by simp [pivotLoss]))
  have two := restricted_lane actual Loc.cache (test:=test) (dead (by simp [pivotLoss]))
  have three := restricted_lane actual Loc.node (test:=test) (dead (by simp [pivotLoss]))
  have four := restricted_lane actual (fun v => (prior v).addr) (test:=test)
    (dead (by simp [pivotLoss]))
  have times : (if flip then 0 else 4*xs.length) = 4 * (if flip then 0 else xs.length) := by
    cases flip <;> simp
  rw [times,Data.liveIds,Data.ids,List.filter_append,List.length_append,List.filter_cons]
  split <;> simp only [extIds,retainedIds,laneIds,List.filter_append,List.flatMap_append,
    List.length_append,List.length_cons,List.length_map] <;> omega

theorem ext_cover (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (loc : Located job tab) : job.ext.keys = (extIds job tab).toFinset := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le (ext_subset actual edit loc)
  rw [List.toFinset_card_of_nodup (ext_simple actual edit loc)]
  obtain ⟨_,_,prior,g,more,live,ov,key,sep,hits,_,dom⟩ := job.post.footprint.exact
  let test : ℕ → Bool := fun i => decide (i ∈ job.ext ∧ i ∉ more)
  have sub : job.ext.keys ⊆ ((job.x.liveIds root prior).filter test).toFinset ∪ more := by
    intro i m
    by_cases hit : i ∈ more
    · exact Finset.mem_union_right _ hit
    apply Finset.mem_union_left
    apply List.mem_toFinset.mpr
    refine List.mem_filter.mpr ⟨?_,decide_eq_true ⟨Finmap.mem_keys.mp m,hit⟩⟩
    rw [←List.mem_toFinset,←live.cover,←ov.keys,←key,Finmap.mem_keys]
    exact Finmap.mem_union.mpr (.inr (((dom i).mp (Finmap.mem_keys.mp m)).resolve_left hit).1)
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_union_le _ _).trans
  rw [hits]
  apply (Nat.add_le_add_right (List.toFinset_card_le _) _).trans
  apply old_count actual tab live.graph
  intro i ok
  obtain ⟨ext,n⟩ := of_decide_eq_true ok
  obtain ⟨mem,cut,dead,away⟩ := ((dom i).mp ext).resolve_left n
  exact ⟨cut,dead,(fun m => sep i m mem),away⟩

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
