module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.NormalizeFinish
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexReferences
import Mathlib.Tactic

/-! The pointer inventory and the two-root test follow the published site through owner installation and locator relabelling. -/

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
open Finish.Normal (Safe Firm Change)
variable {tags : Relabel.Links}

structure Sound (z : SiteData) : Prop where
  safe : Safe z.handle z.entries z.splitterPhi z.storage
  firm : Firm z.handle z.storage

theorem Sound.changed {ss ts : List SiteData} (change : List.Forall₂ Change ss ts)
    (mem : z ∈ ts) : Sound z := by
  induction change with
  | nil => contradiction
  | cons one _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨one.safe,one.firm⟩
    exact ih m

theorem Sound.wired (it : Item) : Sound it.site := by
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · change ∀ i, Word.nil = .ptr i → _
    simp
  · change ∀ i r, (∅ : Heap).lookup i = some r → _
    simp
  · change Payload.Targets ∅ _
    simp [Payload.Targets]
  change Firm .nil ∅
  simp [Firm]

theorem Sound.refresh (a : Sound z) (tags : Relabel.Links) : Sound (Incident.site tags z) := by
  refine ⟨?_,a.firm⟩
  rw [Incident.entries]
  exact a.safe

theorem Sound.allocate (a : Sound z) (jobs : List Job) (ids : List ℕ) :
    Sound (allocated jobs ids z) := by
  unfold allocated
  split <;> exact ⟨a.safe,a.firm⟩

theorem fresh_sound (plain : ∀ z ∈ sta ++ change, Sound z)
    (m : z ∈ prefixRows plan ids ps sta change b tags d) : Sound z := by
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
  apply Sound.refresh
  rcases List.mem_append.mp mv with ms|ms
  · exact plain _ (plain_mem ms)
  obtain ⟨v,mv₂,rfl⟩ := List.mem_map.mp ms
  obtain ⟨it,_,rfl⟩ := List.mem_map.mp mv₂
  exact (Sound.wired it).allocate _ _

theorem sound_pass (pass : Passage first s y events div initial final work) :
    ∀ z ∈ pass.result.sta ++ pass.result.edit, Sound z := by
  intro z m
  rcases List.mem_append.mp m with m|m
  · exact Sound.changed pass.result.normal.sta_change m
  exact Sound.changed pass.result.normal.edit_change m

variable {bg : Basis job}
theorem Forecast.index (fc : Forecast job left right plan ps sta change ids x tags bg)
    (plain : ∀ z ∈ sta ++ change, Sound z)
    (old : job.x.SiteIndex)
    (span : ∀ d, ∀ z ∈ bg.stock d,
      z.owner = none → Log.Slice x d (Incident.site tags z)) : x.SiteIndex := by
  refine ⟨?_,?_⟩
  · intro d z mz blank
    rw [fc.archive] at mz
    rcases List.mem_append.mp mz with m|m
    · exact (fc.names _ _ m).span blank
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp m
    apply span d z mem
    simpa [Incident.site] using blank
  intro d z mz
  rw [fc.archive] at mz
  rcases List.mem_append.mp mz with m|m
  · exact (fresh_sound plain m).safe.reach
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp m
  have md : z ∈ job.x.archive d := by
    have sub := (bg.keep d).subset mem
    rw [job.post.archive] at sub
    exact (List.mem_filter.mp sub).1
  rw [Incident.entries]
  exact old.targets d z md

theorem Forecast.firm (fc : Forecast job left right plan ps sta change ids x tags bg)
    (plain : ∀ z ∈ sta ++ change, Sound z)
    (old : ∀ z ∈ job.x.both, Firm z.handle z.storage) :
    ∀ z ∈ x.both, Firm z.handle z.storage := by
  intro z mz
  obtain ⟨d,m⟩ := Log.group mz
  rw [fc.archive] at m
  rcases List.mem_append.mp m with m|m
  · exact (fresh_sound plain m).firm
  obtain ⟨z,mem,rfl⟩ := List.mem_map.mp m
  have md : z ∈ job.x.archive d := by
    have sub := (bg.keep d).subset mem
    rw [job.post.archive] at sub
    exact (List.mem_filter.mp sub).1
  exact old z (Log.both md)

theorem old_index (job : Work root I J K G u b flip p xs h f src out) :
    job.x.SiteIndex ∧ ∀ d, Targets job.x d (job.x.archive (!d)) := by
  obtain ⟨_,_,slab⟩ := job.post.slab
  obtain ⟨_,_,_,live,_⟩ := slab.input
  have logic := slab.logical
  refine ⟨logic.index,?_⟩
  intro d
  obtain ⟨τ,⟨_,cert,_⟩,pair⟩ := (logic.geometry.and (History.from_logical logic d)).exists
  refine targets_of_certificate cert.bare pair ?_ (List.Subset.refl _) ?_ (logical_covered logic d)
  · intro z m none
    exact List.mem_filter.mpr ⟨by simpa using m,by simp [none]⟩
  intro z m hi _ l ml
  obtain ⟨i,hi',rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,lo,up,_⟩ := (live.graph.resident _).rows _ hi'
  cases hi
  · exact (lo.2.2 l ml).2.2.2.1
  exact (up.2.2 l ml).2.2.2.1

end Indexing
end DCH.Unified.Merger.PhysMergerFinal.Finish
