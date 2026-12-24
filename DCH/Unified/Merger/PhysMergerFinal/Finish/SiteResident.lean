module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteHeader
import Mathlib.Tactic

/-! Restoring both physical archives requires only logical lane membership and key correspondences. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate SpineCore DisjointCoreWindow ArchivePath
open TieBookWrapper (Heap Row Split)
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 300000

namespace GraphRows
variable {x : Data} {root : ℕ} {h g k : Heap} {i : ℕ} {b d : Bool}
  {z y : SiteData} {s : List SiteData} {r : Row} {ns : List ℕ}
  {tab : IncidentTable} {j : Fin 10} {o : OwnerRec}

open TwoPhaseEngine Indexing

structure SiteFacts (x : Data) (d : Bool) (z : SiteData) : Prop where
  names : Indexing.Names x d z
  owners : ∀ o ∈ z.owner, o.left ∈ x.all ∧ o.right ∈ x.all ∧
    o.leftSrc ∈ x.all ∧ o.rightSrc ∈ x.all
  keys : z.keys.Forall₂ (fun k v => v.virtual = false → k = v.point.pt.1) z.inner
  sub : z.inner.Sublist (x.lane d)

theorem site_bound (live : Concrete h z) (n : SiteFacts x d z)
    (nd : x.bodyIds.Nodup) (m : z ∈ x.both) (b) : (z.endAt b).stored x (body x h) := by
  obtain ⟨v,lk,src⟩ := n.names.descriptor live.linked b
  refine ⟨v,resources nd m lk (.inl ?_),?_⟩
  · cases b <;> simp [records,SiteData.endAt]
  intro l ml
  obtain ⟨ma,mb,rd,source,hit⟩ := src l ml
  refine ⟨ma,mb,resources nd m rd (.inl ?_),source,hit⟩
  have line : l.addr ∈ ((z.endAt b).line.map Line.addr).toList := by
    rw [show (z.endAt b).line = some l from ml]
    simp
  cases b
  · exact List.mem_append_left _ (List.mem_append_right _ line)
  exact List.mem_append_right _ line

theorem site_resident (nd : x.bodyIds.Nodup)
    (sites : Both h ((x.archive d).map SiteData.addr))
    (live : ∀ z ∈ x.archive d, Concrete h z)
    (facts : ∀ z ∈ x.archive d, SiteFacts x d z) :
    Resident x (body x h) d := by
  refine ⟨?_,fun _ m => (facts _ m).keys,?_⟩
  · intro i hi
    have m := List.getElem_mem hi
    have mem := Log.both m
    have recs := live _ m
    have data := facts _ m
    refine ⟨header_at sites nd hi recs,site_bound recs data nd mem false,
      site_bound recs data nd mem true,recs.linked.closed,?_⟩
    intro o mo
    exact ⟨owner_read nd mem recs mo,data.owners _ mo⟩
  intro z m
  have recs := live _ m
  have data := facts _ m
  refine ⟨data.sub,data.keys.length_eq,recs.linked.splitter,?_,recs.vacant⟩
  intro i r lk
  exact resources nd (Log.both m) (recs.linked.tree _ _ lk)
    (.inr (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some lk)))

end GraphRows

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

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



open GraphRows (Raw)
variable {v : Loc} {word : Word} {g : Heap} {d : Bool} {w : SpineBack.Window}
  {name : Name} {row : TieBookWrapper.Row} {a'}

open PinCourse (Interval)
open Overlay Historical Set SpineCore.Init


open DisjointCoreCreate GraphRows
variable {i : ℕ} {z : SiteData} (replay : a'.Replayed x tags)
  (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
  (search : Bridge.Searches job events div)
  (old : SpineFront.HistoricalTips job.x I K b) (rim : IndexedHull.Updated job.x x c.win D I J K G p u name)
  (raw : Raw x c.plan.hull.root (a'.installedTable tags) (a'.sewn D name))
include replay actual edit search old rim raw

theorem Replayed.resident (facts : ∀ d, ∀ z ∈ x.archive d, SiteFacts x d z) (d) :
    Resident x (GraphRows.body x (a'.restored x D name)) d := by
  obtain ⟨paths,live⟩ := replay.current_sites actual edit search old rim raw d
  exact site_resident raw.unique_body paths live (facts d)

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
