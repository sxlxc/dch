module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexChain
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginSurvey
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexSource
import Mathlib.Tactic

/-! Assembly of the verified hit-balance input and disjoint ranges for the two physical segments. -/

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

variable  {row : Row} {z y' : SiteData} {j : Job} {it : Item}
  {ss : List SiteData} {word : Word}


def Certified (job : Work root I J K G u b flip p xs h f src out)
    (left right : Word) (bg : Basis job) (book : Old.Journal) : Prop :=
  ∀ ⦃x σ⦄, Projection job left right x σ → x.bodyIds.Nodup →
    (∀ d, ∀ c ∈ surviving job d, ∃ k ∈ x.cuts d, c.addr = k.addr) →
    ∀ ⦃tab⦄, Located job tab → Old.Coverage book (layout x (mapped job σ tab)) x job.data.archive bg.stock

theorem certified_empty : Certified job left right (.original job) (fun _ => .nil) := by
  intro x σ pr nd back tab loc
  refine ⟨fun _ => .inl rfl,fun _ => .inl rfl,?_,?_⟩
  · intro d z m
    simp [Old.marks,Old.entry,Basis.original]
  intro d z m e _ v _ _
  simp [Old.entryOrigin,Basis.original,m]

end Indexing
namespace WiredBatch
variable (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
  (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
  {ids : List ℕ} {tags : DisjointCoreCreate.Relabel.Links}
  {westSite : FreshSites (bg.segment ps sta change false)}
  {eastSite : FreshSites (bg.segment ps sta change true)}
  (w₀ : Fresh archive ps b false sta change wire westSite)
  (e₀ : Fresh archive ps b true sta change wire eastSite)
  (prep : Prepared (proposal job events div jobs pair westSite eastSite win))
  (left : Chosen ls rt beforeHeap low_) (right : Chosen ls rt beforeHeap high_)
  (image : PlainImage archive sta change)
include batch actual edit w₀ e₀ prep left right image

theorem survey
    (run : WithCuts (proposal job events div jobs pair westSite eastSite win) qs rs finalHeap)
    (clean : CutUndo.Cleaned job (ls 5) (rt 5) finalHeap k)
    (data : Allocated job (proposal job events div jobs pair westSite eastSite win) k archive boxes ids bg)
    (fc : Indexing.Forecast job (ls 5) (rt 5) (proposal job events div jobs pair westSite eastSite win)
      ps sta change ids x tags bg)
    (loc : Located job tab) (col : Columns job k tab) :
    let plan := proposal job events div jobs pair westSite eastSite win
    let fresh := prefixRows plan ids ps sta change b tags
    let newTab := Indexing.mapped job (DisjointCoreCreate.Relabel.loc tags) tab
    Survey (layout x newTab) (Watch plan f) x k
      (select plan.west (fresh false)) (select plan.east (fresh true)) := by
  intro plan fresh newTab
  have dir := fc.projection
  have rows (d : Bool) : NewRows plan k archive boxes ids (fresh d) :=
    (batch.new_rows actual edit w₀ e₀ data prep image d).refresh tags
  have path := batch.chain actual edit w₀ e₀ pair fc
  have cells (d : Bool) : Records x k d (fresh d) := (rows d).records (fc.names d) (path d)
  have span (d : Bool) := batch.margin actual edit w₀ e₀ run clean prep dir loc data (rows d) d
  refine ⟨batch.pins actual edit w₀ e₀ run left right clean dir loc col,
    cells false,cells true,span false,span true,fc.disjoint,?_,?_⟩
  · intro i m n
    exact (batch.separated_new actual edit prep dir loc data (rows true) m).1
      (side_mem (job:=job) (bg:=bg) (ps:=ps) (sta:=sta) (change:=change) (d:=false) (ss:=fresh false) n)
  intro i m
  exact batch.clear_all actual edit w₀ e₀ run prep dir loc m

theorem setup {book : Old.Journal}
    (cover : Certified job (ls 5) (rt 5) bg book)
    (old : ∀ d, Targets job.x d (job.x.archive (!d)))
    (geom : ∀ (k : Heap) (ids : List ℕ),
      Allocated job (proposal job events div jobs pair westSite eastSite win) k archive boxes ids bg →
      ∃ x tags, Indexing.Forecast job (ls 5) (rt 5)
        (proposal job events div jobs pair westSite eastSite win) ps sta change ids x tags bg) :
    CutSetup job (ls 5) (rt 5) (proposal job events div jobs pair westSite eastSite win) book := by
  apply Indexing.after_cleaned
  intro qs rs g k run clean
  obtain ⟨tab,loc,col⟩ := batch.columns actual edit w₀ e₀ run clean
  obtain ⟨ids,alloc⟩ := batch.allocated actual edit w₀ e₀ run clean prep
  obtain ⟨x,tags,fc⟩ := geom k ids alloc
  let plan := proposal job events div jobs pair westSite eastSite win
  let fresh := prefixRows plan ids ps sta change b tags
  let newTab := Indexing.mapped job (DisjointCoreCreate.Relabel.loc tags) tab
  have obs := batch.survey actual edit w₀ e₀ prep left right image run clean alloc fc loc col
  have known := cover fc.projection fc.body fc.reverse loc
  obtain ⟨v,go,ed⟩ := Finish.Margin.purge_runs (known.ready obs.pins)
  have same := known.steady obs.pins ed
  have wash : Washed job plan book k v := by
    refine ⟨go,ed,fun i m => same.2 i (obs.clear _ m),?_⟩
    intro i m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    apply same.2
    rw [←fc.projection.addr _ mz]
    exact (obs.pins.origin _ (fc.projection.all.symm ▸ List.mem_map_of_mem mz)).stable
  refine ⟨v,wash,x,newTab,fresh false,fresh true,fun d => Indexing.refresh tags (bg.stock d),
    prefix_refers job plan ids ps sta change tags false bg,
    prefix_refers job plan ids ps sta change tags true bg,fc.bound,
    obs.transport same,?_⟩
  apply batch.source actual edit w₀ e₀ run left right clean fc.projection old fc.body fc.targets
    (fun d => refresh_targets tags (bg.stock d)) _ loc col known obs.pins ed
  intro d
  cases d <;> exact fc.archive _

end WiredBatch

end DCH.Unified.Merger.PhysMergerFinal.Finish
