module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveFresh
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationReplay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ArchiveSafe
import Mathlib.Tactic

/-! The physical splice puts the fresh headers before the surviving headers on each side. -/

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




open ArchivePath (Both)
variable {a'} {d : Bool} {i : ℕ}

theorem Replayed.halves (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div) (d) :
    Both a'.run.base ((a'.fresh tags d).map SiteData.addr) ∧
    Both a'.run.base ((ctx.bg.stock d).map SiteData.addr) := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  let batch := ctx.batch
  have image := a'.image
  have dirs : ArchivePath.Walk ctx.archive 0 ((sta q).map SiteData.addr).reverse ∧
      ArchivePath.Walk ctx.archive 0 (ctx.rows.map SiteData.addr).reverse := by
    rcases a'.origin with eq|⟨_,_,paths⟩
    · rw [eq];exact archives_back edit search q.geo q.pass q.parts
    exact paths
  have paths : ∀ d, ArchivePath.Walk ctx.archive 0
      ((plainSide b d (sta q) ctx.rows).map SiteData.addr).reverse := by
    intro d
    unfold plainSide
    split
    · exact dirs.2
    exact dirs.1
  exact ⟨batch.prefixBoth actual edit wl er pair replay.data paths a'.alloc a'.prepared image d,
    batch.keptBoth actual edit wl er a'.run.rebuilt a'.run.scrubbed d⟩

theorem Replayed.shape (replay : a'.Replayed x tags) (d) :
    (x.archive d).map SiteData.addr =
      (a'.fresh tags d).map SiteData.addr ++ (ctx.bg.stock d).map SiteData.addr := by
  rw [replay.data.archive,List.map_append,refresh_addr]

theorem Replayed.archives (replay : a'.Replayed x tags)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (search : Bridge.Searches job events div)
    (nd : (x.liveIds root (a'.newTab tags)).Nodup) :
    ∀ d, Both a'.join.t.heap ((x.archive d).map SiteData.addr) := by
  obtain ⟨us,vs,run,eq⟩ := replay.written
  rw [eq]
  exact Previous.arranged (head:=a'.fresh tags)
    (tail:=fun d => (ctx.bg.stock d).map SiteData.addr)
    replay.shape run (by
      intro d
      obtain ⟨l,r⟩ := replay.halves actual edit search d
      have eq (i) : Retiring.Fields a'.run.base a'.run.stage.heap i (fun j => j = 0 ∨ j = 1) := by
        intro row lk
        obtain ⟨_,rd,same⟩ := a'.run.wash.edit.read i row lk
        refine ⟨_,rd,?_⟩
        intro j e
        rw [same]
        apply ite_eq_right
        rintro (⟨a,_,m,_⟩|⟨a,_,m,_⟩) <;> rcases e with rfl|rfl <;>
          simp [Finish.Margin.fields] at m <;> split at m <;> simp at m
      exact ⟨Previous.transport l (fun _ _ => eq _),Previous.transport r (fun _ _ => eq _)⟩) nd

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
