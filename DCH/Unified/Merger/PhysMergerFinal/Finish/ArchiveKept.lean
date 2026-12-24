module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveStarts
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexMarginOld
import Mathlib.Tactic

/-! Both link directions survive owner installation and shortcut renewal. -/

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
set_option maxHeartbeats 260000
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


open ArchivePath (Both)
variable {ids : List ℕ} {tags : DisjointCoreCreate.Relabel.Links}
  {left right : Word}
  {westSite : FreshSites (bg.segment ps sta change false)}
  {eastSite : FreshSites (bg.segment ps sta change true)}

theorem Previous.transport {ls : List ℕ} (a : Both h ls)
    (keep : ∀ i ∈ ls, Fields h g i (fun j => j = 0 ∨ j = 1)) :
    Both g ls := by
  refine ⟨a.1.move ?_,a.2.move ?_⟩
  · intro i m r lk
    obtain ⟨_,rd,eq⟩ := keep _ m _ lk
    exact ⟨_,rd,eq 1 (.inr rfl)⟩
  intro i m r lk
  obtain ⟨_,rd,eq⟩ := keep _ (List.mem_reverse.mp m) _ lk
  exact ⟨_,rd,eq 0 (.inl rfl)⟩

theorem Indexing.old_ne (job : Work root I J K G u b flip p xs h f src out)
    (m : i ∈ (job.data.archive d).map SiteData.addr) : i ≠ root := by
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  rw [job.post.archive] at mz
  have key : z ∈ job.x.archive d := (List.mem_filter.mp mz).1
  have mem : z ∈ job.x.both := by
    cases d
    · exact List.mem_append_left _ key
    exact List.mem_append_right _ key
  have old : z.addr ∈ job.x.both.flatMap SiteData.ids :=
    List.mem_flatMap.mpr ⟨z,mem,by simp [SiteData.ids]⟩
  intro e
  exact (List.nodup_cons.mp live.graph.unique).1 (List.mem_append_right _ (e ▸ old))


namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire westSite)
  (e₀ : Fresh archive ps b true sta change wire eastSite)
include batch actual edit w₀ e₀

theorem keptBoth (run : WithCuts (proposal job events div jobs pair westSite eastSite win) qs rs finalHeap)
    (clean : CutUndo.Cleaned job left right finalHeap k) (d) :
    Both k ((bg.stock d).map SiteData.addr) := by
  apply Previous.transport (bg.heads.1.path d)
  intro i m
  obtain ⟨old,mem⟩ := bg.post_key (d:=d) m
  exact Fields.of_eq (batch.legacy_lookup actual edit w₀ e₀ run clean old mem (old_ne job (d:=d) (((bg.keep d).map _).subset m)))


end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
