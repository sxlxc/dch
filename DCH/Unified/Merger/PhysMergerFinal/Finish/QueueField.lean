module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.JobWire
import Mathlib.Tactic

/-! Search uses only the event rows, divider records, tagged lane nodes and four point caches. Capture these fields independently of changes to cut and archive links. -/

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

def queuePhy (frame div ext : Heap) := restrictRows frame (div ∪ ext).keys.toList
def queueStart (frame : Heap) (events : List Event) : TieBookWrapper.Mem :=
  ⟨Function.update (fun _ => .nil) 0 (headE (emitted events)),frame⟩

structure QueueField (job : Work root I J K G u b flip p xs h f src out)
    (events : List Event) (post frame : Heap) : Prop where
  events_in : Contains (CrossingWire.eventHeap (emitted events)) frame
  dividers_in : Contains post frame
  node : ∀ v ∈ job.data.all, frame.lookup v.node = job.ext.lookup v.node
  cache : ∀ v ∈ job.data.all, frame.lookup v.cache = job.ext.lookup v.cache

theorem phy_sub : Contains (queuePhy finalHeap div g) finalHeap := by
  intro i r lk
  rw [queuePhy,restrictRows_lookup] at lk
  split at lk <;> first | exact lk | contradiction

theorem phy_at (m : i ∈ div ∪ g) :
    (queuePhy finalHeap div g).lookup i = finalHeap.lookup i := by
  simp [queuePhy,restrictRows_lookup,Finmap.mem_keys,m]

theorem phy_off (m : i ∉ div ∪ g) : i ∉ queuePhy finalHeap div g := by
  rw [←Finmap.lookup_eq_none]
  simp [queuePhy,restrictRows_lookup,Finmap.mem_keys,m]

namespace QueueField
variable (fresh : QueueField job events post finalHeap)
include fresh

theorem point {F : Fence} (m : v ∈ job.data.all)
    (live : F.live (queuePhy finalHeap div job.ext)) :
    TaggedPointRow (F.cut (queuePhy finalHeap div job.ext)) v.cache v.point := by
  obtain ⟨d,md⟩ := Ticket.locate m
  obtain ⟨r,lk,fields,_⟩ := cache_fields job md
  have hit : (queuePhy finalHeap div job.ext).lookup v.cache = some r :=
    (phy_at (Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some lk)))).trans
      ((fresh.cache _ m).trans lk)
  have eq (j : Fin 10) (small : j.val < 3) : r j = cacheRow v j := fields j (by omega)
  by_cases right : v.cache = F.r
  · rw [right] at hit
    cases Option.some.inj (hit.symm.trans live.2)
    rw [right]
    exact ⟨_,Finmap.lookup_insert _,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)⟩
  by_cases left : v.cache = F.l
  · rw [left] at hit
    cases Option.some.inj (hit.symm.trans live.1)
    refine ⟨Function.update F.a 4 .nil,(Finmap.lookup_insert_of_ne _ right).trans ?_,?_,?_,?_⟩
    · rw [left];exact Finmap.lookup_insert _
    all_goals first | exact eq 0 (by decide) | exact eq 1 (by decide) | exact eq 2 (by decide)
  exact ⟨_,(F.free left right).trans hit,eq 0 (by decide),eq 1 (by decide),eq 2 (by decide)⟩

theorem node_read (dis : div.Disjoint job.ext) (m : v ∈ job.data.all) :
    (queuePhy finalHeap div job.ext).lookup v.node =
      (div ∪ (job.ext ∪ f)).lookup v.node ∧ v.node ∉ div := by
  obtain ⟨d,md⟩ := Ticket.locate m
  obtain ⟨r,lk,_⟩ := node_info md
  have hit := Finmap.mem_of_lookup_eq_some lk
  have off : v.node ∉ div := fun n => dis _ n hit
  rw [phy_at (Finmap.mem_union.mpr (.inr hit)),Finmap.lookup_union_right off,
    Finmap.lookup_union_left hit]
  exact ⟨fresh.node _ m,off⟩

end QueueField

theorem cut_same {F : Fence} {h g : Heap} (same : g.lookup i = h.lookup i) :
    (F.cut g).lookup i = (F.cut h).lookup i := by
  by_cases r : i = F.r
  · rw [r,Fence.cut,Finmap.lookup_insert,Fence.cut,Finmap.lookup_insert]
  by_cases l : i = F.l
  · rw [Fence.cut,Finmap.lookup_insert_of_ne _ r,l,Finmap.lookup_insert,
      Fence.cut,Finmap.lookup_insert_of_ne _ (l ▸ r),Finmap.lookup_insert]
  rw [F.free l r,F.free l r,same]

end DCH.Unified.Merger.PhysMergerFinal.Finish
