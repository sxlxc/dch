module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexPlain
import Mathlib.Tactic

/-! An ordered physical description of the new archive prefixes, including crossing owners. -/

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

variable {ids : List ℕ} {row : Row} {z y' : SiteData} {j : Job} {it : Item}
  {ss : List SiteData} {word : Word}

theorem plain_mem {b : Bool} (m : z ∈ plainSide b d sta change) : z ∈ sta ++ change := by
  unfold plainSide at m
  split at m
  · exact List.mem_append_right _ m
  exact List.mem_append_left _ m

theorem plain_header {b : Bool} (m : i ∈ (plainSide b d sta change).map SiteData.addr) :
    i ∈ (sta ++ change).map SiteData.addr := by
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  exact List.mem_map_of_mem (plain_mem mz)

def NewRows (plan : Plan) (k archive boxes : Heap) (ids : List ℕ)
    (ss : List SiteData) := ∀ z ∈ ss, Snapshot plan k z ∧
      ∀ i ∈ z.ids, (i ∈ archive ∨ i ∈ boxes) ∨ i ∈ ids

end Indexing

namespace WiredBatch
variable {ids : List ℕ}
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire w)
  (e₀ : Fresh archive ps b true sta change wire e')
  (data : Allocated job (proposal job events div jobs pair w e' win) k archive boxes ids bg)
include batch actual edit w₀ e₀ data

variable {it : Item} {site : SiteData}

theorem plain_snapshot (image : PlainImage archive sta change) (m : site ∈ sta ++ change) :
    Indexing.Snapshot (proposal job events div jobs pair w e' win) k site := by
  have live (i) (n : i ∈ site.ids) : i ∈ archive := image.keys _ (List.mem_flatMap.mpr ⟨_,m,n⟩)
  have before (i) (n : i ∈ archive) : pair.r.output.heap.lookup i = archive.lookup i := by
    obtain ⟨_,lk⟩ := Finmap.mem_iff.mp n
    have inv := batch.after_.inventory
    have rd : wire.heap.lookup i = some _ := (swapSplit inv.split).read
      (TieBookWrapper.rightRead inv.disjoint ((swapSplit batch.after_.eventFrame).read
        (TieBookWrapper.leftRead lk)))
    exact (batch.rows actual edit pair (aux_in (.inl n))).trans (rd.trans lk.symm)
  have after (i) (n : i ∈ archive) :
      k.lookup i = (siteLinkHeap w e' pair.r.output.heap).lookup i :=
    data.static i (.inl n) (by rw [proposal,reheader_sites];exact fun hit => batch.outside n (batch.header_idx hit))
  obtain ⟨linked,free⟩ := image.site site m
  have top := live site.addr (by simp [SiteData.ids])
  have hdr : Indexing.Reads pair.r.output.heap site := by
    rw [Indexing.Reads,before site.addr top]
    exact linked.header
  refine ⟨linked_body linked ?_ ?_,Retiring.Fields.of_eq (after _ top),by simp [Under,free]⟩
  · rw [Indexing.Reads,after _ top]
    exact Indexing.Reads.attach hdr
  intro i n
  have a := live _ (List.mem_of_mem_tail n)
  have no := image.body m n
  have miss {d} : i ∉ (sideSites ps d).map SiteData.addr := fun hit =>
    batch.outside a (batch.crossing hit)
  rw [after _ a,BackPrep.siteLinkHeap,link_same (fun h => no (plain_header (e₀.plain ▸ h)))
    (e₀.crossing.symm ▸ miss),link_same (fun h => no (plain_header (w₀.plain ▸ h)))
    (w₀.crossing.symm ▸ miss),before i a]

theorem new_rows (prep : Prepared (proposal job events div jobs pair w e' win))
    (image : PlainImage archive sta change) (d) :
    let plan := proposal job events div jobs pair w e' win
    NewRows plan k archive boxes ids (assignedSide plan.jobs ids ps sta change b d) := by
  intro plan z m
  rcases List.mem_append.mp m with m|m
  · have n := plain_mem m
    exact ⟨batch.plain_snapshot actual edit w₀ e₀ data image n,fun i mi =>
      .inl (.inl (image.keys _ (List.mem_flatMap.mpr ⟨_,n,mi⟩)))⟩
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  obtain ⟨it,mt,rfl⟩ := List.mem_map.mp mz
  have mem := (List.mem_filter.mp mt).1
  exact ⟨batch.crossing_image actual edit w₀ e₀ data prep mem,
    fun i mi => (batch.crossing_keys data mem mi).imp_left Or.inr⟩

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
