module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexRanges
import Mathlib.Tactic

/-! The two archive chains traverse exactly the projected sequences on the pre-installation frame. -/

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

open DisjointCoreCreate
variable {tags : Relabel.Links}

theorem side_mem {ss} (m : Side (select (bg.segment ps sta change d) ss) i) : i ∈ bg.ext := by
  rcases m with eq|n|n
  · change i = root at eq
    subst i
    obtain ⟨_,rd,_⟩ := bg.heads.2
    exact Finmap.mem_of_lookup_eq_some rd
  · contradiction
  exact (bg.post_key (d:=d) (List.mem_of_head? n)).2

theorem prefix_refers (job : Work root I J K G u b flip p xs h f src out)
    (plan : Plan) (ids : List ℕ) (ps : List Item) (sta change : List SiteData)
    (tags : Relabel.Links) (d) (bg : Basis job := .original job) :
    Refers (bg.segment ps sta change d) (prefixRows plan ids ps sta change b tags d) :=
  (assigned_refers job plan.jobs ids ps sta change d bg).refresh tags

end Indexing
namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
include batch actual edit

theorem walks (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (w₀ : Fresh archive ps b false sta change wire w)
    (e₀ : Fresh archive ps b true sta change wire e')
    (sep : List.Disjoint (l.fresh.map SiteData.addr) (r'.fresh.map SiteData.addr)) :
    Walk (siteLinkHeap w e' pair.r.output.heap) 1 (l.fresh.map SiteData.addr) ∧
    Walk (siteLinkHeap w e' pair.r.output.heap) 1 (r'.fresh.map SiteData.addr) := by
  have split : List.Disjoint w.plain e'.plain := by
    rw [←w.order,←e'.order] at sep
    exact fun {_} m n => sep (List.mem_append_left _ m) (List.mem_append_left _ n)
  obtain ⟨left,right⟩ := batch.fresh_ready actual edit pair w₀ e₀ split
  refine ⟨left.joined.move ?_,right.joined⟩
  intro i m q lk
  have no : i ∉ e'.plain := by rw [←e'.order] at sep;exact fun n => sep m (List.mem_append_left _ n)
  obtain ⟨_,rd,eq⟩ := link_fields no _ lk
  exact ⟨_,rd,eq 1 (by decide)⟩

variable {ids : List ℕ} {tags : DisjointCoreCreate.Relabel.Links}
  {westSite : FreshSites (bg.segment ps sta change false)}
  {eastSite : FreshSites (bg.segment ps sta change true)}
  (w₀ : Fresh archive ps b false sta change wire westSite)
  (e₀ : Fresh archive ps b true sta change wire eastSite)

include w₀ e₀
theorem chain {left right : Word} (pair : Pair low_.blank high_.blank ⟨lane,wire.heap⟩)
    (fc : Indexing.Forecast job left right plan ps sta change ids x tags bg) :
    ∀ d, Walk (siteLinkHeap westSite eastSite pair.r.output.heap) 1
      ((prefixRows plan ids ps sta change b tags d).map SiteData.addr) := by
  have dis : List.Disjoint
      ((prefixRows plan ids ps sta change b tags false).map SiteData.addr)
      ((prefixRows plan ids ps sta change b tags true).map SiteData.addr) :=
    fun {i} m n => fc.disjoint i ((address_list _).subset n) ((address_list _).subset m)
  rw [(prefix_refers job plan ids ps sta change tags false bg).addresses,
    (prefix_refers job plan ids ps sta change tags true bg).addresses] at dis
  obtain ⟨lo,hi⟩ := batch.walks actual edit pair w₀ e₀ dis
  intro d
  rw [(prefix_refers job plan ids ps sta change tags d bg).addresses]
  cases d
  · exact lo
  exact hi

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
