module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexExtIds
public import DCH.Unified.Merger.PhysMergerFinal.PatchSpan
import Mathlib.Tactic

/-! Counting surviving rows in old lists, without assuming their physical contents survived the splice. -/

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

theorem restricted_count {α : Type*} (keys : α → List ℕ) (good : α → Bool)
    (xs : List α) (test : ℕ → Bool)
    (loss : ∀ z ∈ xs, good z = false → ∀ i ∈ keys z, test i = false) :
    ((xs.flatMap keys).filter test).length ≤ ((xs.filter good).flatMap keys).length := by
  induction xs with
  | nil => exact le_rfl
  | cons z zs ih =>
    have rest := ih (fun u m => loss u (.tail _ m))
    rw [List.flatMap_cons,List.filter_append,List.length_append]
    cases e : good z
    · have none : (keys z).filter test = [] := List.filter_eq_nil_iff.mpr
        (fun i m => by rw [loss z List.mem_cons_self e i m];decide)
      simpa [none,e] using rest
    simpa [e] using Nat.add_le_add (List.length_filter_le test (keys z)) rest

theorem restricted_sites (job : Work root I J K G u b flip p xs h f src out)
    (graph : Graph job.x root before)
    (off : ∀ i, test i = true → i ∉ job.owned ∧ ¬ownerLoss job.x job.lo job.a.pivot job.hi i) :
    ((job.x.both.flatMap SiteData.ids).filter test).length ≤
      (job.data.both.flatMap SiteData.ids).length := by
  rw [Data.both,Data.both,job.post.archive,outerSites,outerSites,←List.filter_append]
  apply restricted_count
  intro z mz bad i mi
  by_contra! hit
  have safe := off i (Bool.eq_true_of_not_eq_false hit)
  have want := of_decide_eq_false bad
  rcases not_not.mp want with own|gone
  · obtain ⟨z',mz',o,mo,bad,e⟩ := ownerSites_iff.mp own
    obtain rfl := WindowQueue.site_inj graph mz mz' e
    exact safe.2 ⟨_,mz,_,mo,bad,mi⟩
  obtain ⟨z',other,e⟩ := List.mem_map.mp gone
  obtain ⟨_,_,slab⟩ := job.post.slab
  obtain rfl := WindowQueue.site_inj graph (slab.plain _ other).1 mz e
  apply safe.1
  rw [←Finmap.mem_keys,job.post.keys,List.mem_toFinset]
  exact List.mem_flatMap.mpr ⟨_,other,mi⟩

theorem restricted_cuts (job : Work root I J K G u b flip p xs h f src out)
    (off : ∀ i, test i = true → i ∉ cutLoss (obsolete job.x b job.a job.lo job.hi flip xs))
    (d : Bool) :
    (((job.x.cuts d).flatMap Cut.ids).filter test).length ≤
      ((surviving job d).flatMap Cut.ids).length := by
  unfold surviving CutList.retainedCuts
  split
  · apply restricted_count
    intro c _ bad i mi
    by_contra! hit
    exact off i (Bool.eq_true_of_not_eq_false hit)
      (Finset.mem_biUnion.mpr ⟨c,not_not.mp (of_decide_eq_false bad),List.mem_toFinset.mpr mi⟩)
  exact List.length_filter_le ..

theorem restricted_lane (actual : Start.Built job) (key : Loc → ℕ)
    (off : flip = false → test (key job.a.pivot) = false) :
    ((job.x.all.map key).filter test).length + (if flip then 0 else xs.length) ≤
      job.data.all.length := by
  obtain ⟨pre,tail,old,now⟩ := job.post.model.span
  have other := job.post.model.other
  have span : job.x.all.length + job.vs.length = job.data.all.length + 1 := by
    cases b <;> simp only [Bool.not_false,Bool.not_true] at other <;> simp only [Data.all,old,now,other,
      List.length_append,List.length_cons,List.length_nil] <;> omega
  cases flip
  · have strict : ((job.x.all.map key).filter test).length < (job.x.all.map key).length := by
      by_contra! le
      have eq := List.filter_sublist.eq_of_length_le le
      have mem : job.a.pivot ∈ job.x.lane b := by simp [old]
      have hit := List.mem_map_of_mem (f:=key) (in_all mem)
      exact Bool.false_ne_true ((off rfl).symm.trans (List.mem_filter.mp ((show key job.a.pivot ∈ _ from by rw [eq];exact hit))).2)
    rw [job.patch_length] at span
    rw [List.length_map] at strict
    simp only [Bool.false_eq_true,ite_false]
    omega
  obtain ⟨_,_,edited,_⟩ := actual
  obtain ⟨_,_,_,_,_,_,_,_,guard,_⟩ := edited.audit
  obtain ⟨_,_,_,change⟩ := guard.slab
  rw [SpineFront.guardChange,ite_eq_left rfl] at change
  obtain ⟨_,_,_,_,_,eq,_⟩ := change
  rw [eq,List.length_singleton] at span
  have l := List.length_filter_le test (job.x.all.map key)
  rw [List.length_map] at l
  simp only [ite_true]
  omega

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
