module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceLinks
import Mathlib.Tactic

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

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {c : Records q} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

open GraphRows
namespace Snapshot
variable {i : ℕ}

theorem legacy (sn : Block.Snapshot a' D x name) (s : Surface D k q c)
    (m : i ∈ job.data.both.flatMap SiteData.ids) :
    a'.run.base.lookup i = job.ext.lookup i := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  have old := ((Indexing.sites_sub job).flatMap SiteData.ids).subset m
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  have ne : i ≠ root := fun e => (List.nodup_cons.mp live.graph.unique).1
    (List.mem_append_right _ (e ▸ old))
  exact q.selected.batch.legacy_lookup s.built s.edit wl er a'.run.rebuilt
    a'.run.scrubbed (.inr old) (Indexing.sites_live job m) ne

theorem paths (sn : Block.Snapshot a' D x name) (s : Surface D k q c)
    (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (sub : (slice q us vs).full ⊆ x.both) :
    Extract.line (a'.sewn D name) (job.l ++ job.right) ∧
    Extract.line (a'.sewn D name) (feeds q.pass 2) := by
  obtain ⟨left,right⟩ := Boundary.names job cut
  have cover := List.map_subset SiteData.addr sub
  have direct (xs : List SiteData) :
      (xs.map (Incident.site (relabel q))).map SiteData.addr = xs.map SiteData.addr :=
    Indexing.refresh_addr _ _
  simp only [Slice.full,slice,List.map_append,direct] at cover
  change us.map SiteData.addr ++ (feeds q.pass 2 ++ vs.map SiteData.addr) ⊆ _ at cover
  constructor
  · apply sn.line s job.post.spine
    · intro i m
      apply cover
      rw [left,right] at m
      simp only [List.mem_append] at m ⊢
      tauto
    intro i m
    rw [left,right,←List.map_append] at m
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    have mm : z ∈ Outlook.side us z.polarity ++ Outlook.side vs z.polarity := by
      simp only [Outlook.side,←List.filter_append,List.mem_filter,beq_self_eq_true,and_true]
      exact mz
    have before := (Outlook.outside cut _).subset mm
    have ino := Log.both (List.mem_filter.mp before).1
    exact sn.legacy s (site_key ino List.mem_cons_self)
  apply sn.line s (c.order s.built s.edit).1
  · exact List.Subset.trans (List.subset_append_left _ _)
      (List.Subset.trans (List.subset_append_right _ _) cover)
  intro i mi
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mi
  have live := (c.member mz).2.2
  apply a'.alloc.static _ (.inl live)
  rw [Records.plan,proposal,reheader_sites]
  exact fun hit => q.selected.batch.outside live (q.selected.batch.header_idx hit)

end Snapshot
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
