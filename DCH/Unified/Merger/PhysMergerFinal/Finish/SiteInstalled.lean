module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SiteSplice
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexInventory
import Mathlib.Tactic

/-! Old and fresh site payloads survive rewiring, and neither group meets the shortcut work area. -/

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


open DisjointCoreCreate CrossingWire GraphRows
variable {i : ℕ} {z : SiteData}

theorem Replayed.initial_sites (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (_search : Bridge.Searches job events div)
    (mz : z ∈ x.archive d) : Concrete a'.run.base z := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  let batch := ctx.batch
  rw [replay.data.archive] at mz
  rcases List.mem_append.mp mz with mem|mem
  · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mem
    exact (batch.fresh_data actual edit wl er a'.prepared a'.alloc
      a'.image ctx.sound (d:=d) mv).refresh _
  obtain ⟨v,mv,rfl⟩ := List.mem_map.mp mem
  have hit := (ctx.bg.keep d).subset mv
  have old := Concrete.kept actual edit hit
  have after_ : Concrete ctx.bg.ext v := by
    rcases a'.origin with eq|⟨⟨scope,eq,_⟩,_⟩
    · rw [eq];exact old
    rw [eq]
    apply Concrete.after_margin scope hit old
    intro i m
    rw [←eq]
    exact ctx.bg.site _ v mv i m (sites_live job (site_key (Log.both hit) m))
  exact (batch.previous_data actual edit wl er a'.run.rebuilt a'.run.scrubbed mv after_).refresh _

theorem Replayed.installed_site (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (nd : (x.liveIds root (a'.newTab tags)).Nodup)
    (mz : z ∈ x.archive d) : Concrete a'.join.t.heap z := by
  obtain ⟨us,vs,run,eq⟩ := replay.written
  have sub (d) : (a'.fresh tags d).map SiteData.addr ++ (ctx.bg.stock d).map SiteData.addr ⊆
      x.both.map SiteData.addr := by
    rw [←replay.shape]
    exact List.map_subset _ (fun _ m => Log.both m)
  have old := replay.initial_sites actual edit search mz
  have washed : Concrete a'.run.stage.heap z :=
    old.move (fun i m => replay.steady.2 _ (site_protected nd (Log.both mz) m).1)
  have one := washed.splice nd (Log.both mz) (sub false) run.west
  rw [eq]
  exact one.splice nd (Log.both mz) (sub true) run.east

theorem Replayed.no_limb (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (_search : Bridge.Searches job events div)
    (m : i ∈ x.both.flatMap SiteData.ids) (d) : i ∉ limbs job d := by
  have image := a'.image
  have fresh := fresh_ids ctx.batch image a'.alloc
  have jobs : c.plan.jobs.map Job.site = ctx.items.map Item.site :=
    job_sites ctx.batch.order _
  have perm := archive_perm a'.alloc jobs replay.data.archive
  rcases List.mem_append.mp (perm.mem_iff.mp m) with hit|hit
  · exact fun n => fresh.off _ hit (Finmap.mem_keys.mp (ctx.bg.limbs_in d actual edit n))
  have old : i ∈ job.x.both.flatMap SiteData.ids := (((stock_sub ctx.bg).trans (sites_sub job)).flatMap SiteData.ids).subset hit
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  exact Legacy.limb (.inr old) actual edit a'.loc
    (fun e => (List.nodup_cons.mp live.graph.unique).1 (List.mem_append_right _ (e ▸ old))) _
end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
