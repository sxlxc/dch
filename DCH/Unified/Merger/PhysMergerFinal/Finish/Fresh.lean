module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveWalk
public import DCH.Unified.Merger.PhysMergerFinal.Finish.QueueLoad
public import DCH.Unified.Merger.PhysMergerFinal.WireToBack.Archive
import Mathlib.Tactic

/-! The retained sweep supplies the stationary and edited archive chains. Append the corresponding crossing chain, using the old archive head as the successor. -/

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

def plainSide (b d : Bool) (sta change : List SiteData) :=
  if d = b then change else sta

def segment (job : Work root I J K G u b flip p xs h f src out)
    (ps : List Item) (sta change : List SiteData) (d : Bool) : DisjointCoreBack.Segment :=
  ⟨root,none,((job.data.archive d).map SiteData.addr).head?,
    plainSide b d sta change ++ sideSites ps d,[]⟩

structure Fresh (archive : Heap) (ps : List Item) (b d : Bool) (sta change : List SiteData)
    (wire : WireStore) {l : DisjointCoreBack.Segment} (sites : FreshSites l) : Prop where
  plain : sites.plain = (plainSide b d sta change).map SiteData.addr
  crossing : sites.crossing = (sideSites ps d).map SiteData.addr
  live : ∀ i ∈ sites.plain, i ∈ archive
  ready : sites.Ready wire.heap

theorem WiredBatch.side (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (d : Bool) (nd : ((plainSide b d sta change).map SiteData.addr).Nodup)
    (walk : Walk archive 1 ((plainSide b d sta change).map SiteData.addr)) :
    ∃ sites : FreshSites (segment job ps sta change d), Fresh archive ps b d sta change wire sites := by
  have path : Walk (wireFrame archive g f) 1 ((plainSide b d sta change).map SiteData.addr) :=
    walk.move fun _ _ _ rd => ⟨_,TieBookWrapper.leftRead rd,rfl⟩
  obtain ⟨sites,eq,cross,ready,_⟩ := WireToBack.freshSites_of_crossingWire
    (z:=segment job ps sta change d) batch.after_ d _ (by simp [segment]) nd path
  exact ⟨_,eq,cross,by rw [eq];exact fun _ m => walk.member m,ready⟩

theorem same_right {a b c d : Heap}
    (s : Split a b c) (t : Split a b d) : c = d := by
  apply Finmap.ext_lookup
  intro i
  by_cases m : i ∈ b
  · rw [Finmap.lookup_eq_none.mpr (s.sep _ m),Finmap.lookup_eq_none.mpr (t.sep _ m)]
  simpa only [Finmap.lookup_union_right m] using
    congrArg (fun h : Heap => h.lookup i) (s.eq.symm.trans t.eq)

theorem WiredBatch.fresh (batch : WiredBatch low_ high_ y events div archive u' g wire post boxes ps jobs bg)
    (edit : PerturbedEdit I K b p xs J G flip) (search : Bridge.Searches job events div)
    (geo : ∀ᶠ σ in levels, Emit.Occurrences events σ (painted σ I K) (painted σ J G))
    (pass : Passage first s y events div initial final work)
    (split : Split pass.result.heap (CrossingWire.eventHeap (emitted events)) archive) :
    let sta := pass.result.sta
    let change := pass.result.edit
    ∃ west : FreshSites (segment job ps sta change false),
      ∃ east : FreshSites (segment job ps sta change true),
        Fresh archive ps b false sta change wire west ∧
        Fresh archive ps b true sta change wire east ∧ List.Disjoint west.plain east.plain := by
  intro sta change
  obtain ⟨block,first,_,nd,left,right⟩ := archives edit search geo pass
  rw [heap_eq] at first
  obtain rfl := same_right first split
  have all : (sta.map SiteData.addr ++ change.map SiteData.addr).Nodup := by
    rw [←List.map_append]
    exact (address_list _).nodup nd
  obtain ⟨n,m,dis⟩ := List.nodup_append.mp all
  have each (d : Bool) : ((plainSide b d sta change).map SiteData.addr).Nodup ∧
      Walk block 1 ((plainSide b d sta change).map SiteData.addr) := by
    unfold plainSide
    split
    · exact ⟨m,right⟩
    exact ⟨n,left⟩
  obtain ⟨w,hw⟩ := batch.side false (each false).1 (each false).2
  obtain ⟨e,he⟩ := batch.side true (each true).1 (each true).2
  refine ⟨w,e,hw,he,?_⟩
  rw [hw.plain,he.plain]
  have different : List.Disjoint (sta.map SiteData.addr) (change.map SiteData.addr) :=
    fun {_} a b => dis _ a _ b rfl
  by_cases q : b = false
  · simpa [plainSide,q] using different.symm
  simpa [plainSide,q,show b = true by cases b <;> simp_all] using different

end DCH.Unified.Merger.PhysMergerFinal.Finish
