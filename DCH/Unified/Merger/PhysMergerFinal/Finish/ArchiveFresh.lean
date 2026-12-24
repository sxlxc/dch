module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveKept
import Mathlib.Tactic

/-! Owner allocation changes the metadata of crossing sites and preserves both archive pointers. -/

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
set_option maxHeartbeats 140000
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

private theorem fields_of_headers {z y' : SiteData} {p q : Word}
    (lk : k.lookup i = some (siteRow y' p q)) (before : h.lookup i = some (siteRow z p q)) :
    Fields h k i (fun j => j = 0 ∨ j = 1) := by
  intro row rd
  have head : ∀ z : SiteData, siteRow z p q .nil .nil .nil 0 = p := fun _ => rfl
  have tail : ∀ z : SiteData, siteRow z p q .nil .nil .nil 1 = q := fun _ => rfl
  refine ⟨_,lk,?_⟩
  rw [Option.some.inj (rd.symm.trans before)]
  intro j h
  rcases h with rfl|rfl
  · exact (head _).trans (head _).symm
  exact (tail _).trans (tail _).symm

theorem Indexing.Allocated.links {z : SiteData}
    (data : Allocated job plan k archive boxes ids bg) (prep : Prepared plan)
    (entry : ∃ j ∈ plan.jobs, j.site = z) :
    Fields plan.frame k z.addr (fun j => j = 0 ∨ j = 1) := by
  obtain ⟨_,_,p,q,lk,before⟩ := data.header entry prep
  exact fields_of_headers (i:=z.addr) (y':=allocated plan.jobs ids z)
    ((congrArg (fun i => k.lookup i) (allocated_addr plan.jobs ids z).symm).trans lk) before
namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (w₀ : Fresh archive ps b false sta change wire westSite)
  (e₀ : Fresh archive ps b true sta change wire eastSite)
include batch actual edit w₀ e₀

theorem prefixBoth (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (fc : Indexing.Forecast job left right (proposal job events div jobs pair westSite eastSite win) ps sta change ids x tags bg)
    (old : ∀ d, Walk archive 0 ((plainSide b d sta change).map SiteData.addr).reverse)
    (data : Allocated job (proposal job events div jobs pair westSite eastSite win) k archive boxes ids bg)
    (prep : Prepared (proposal job events div jobs pair westSite eastSite win))
    (image : PlainImage archive sta change) (d) :
    let plan := proposal job events div jobs pair westSite eastSite win
    Both k ((prefixRows plan ids ps sta change b tags d).map SiteData.addr) := by
  intro plan
  apply Previous.transport (batch.chainBoth actual edit w₀ e₀ pair fc old d)
  intro i m
  rw [(prefix_refers job plan ids ps sta change tags d bg).addresses] at m
  change i ∈ (plainSide b d sta change ++ sideSites ps d).map SiteData.addr at m
  rw [List.map_append] at m
  rcases List.mem_append.mp m with m|m
  · have live := image.keys _ ((address_list _).subset (plain_header (d:=d) (b:=b) m))
    exact Fields.of_eq (data.static _ (.inl live) (by
      rw [proposal,reheader_sites]
      exact fun hit => batch.outside live (batch.header_idx hit)))
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
  obtain ⟨it,mt,rfl⟩ := List.mem_map.mp mz
  exact data.links prep (in_jobs batch.order plan.frame (it:=it) (List.mem_filter.mp mt).1)
end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
