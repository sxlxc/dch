module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceAccount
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

namespace Accounting
open Refine
variable {d : Bool} {z z' : SiteData} {α β : BoundRec} {zs ts : List SiteData}

theorem reorder (a b c d : List SiteData) :
    (a ++ b ++ (c ++ d)).Perm ((a ++ c) ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁:=b) (l₂:=c)).append_right d).append_left a)

theorem record (a' : Body q c) (d : Bool) :
    let x := a'.nextData pre post rim
    (Indexing.refresh (relabel q) (Assemble.fresh q d ++ DisjointCoreCreate.Archive.ordinary (job.data.archive d))).Perm
      (DisjointCoreCreate.Archive.ordinary (x.archive d)) := by
  have perm := Outlook.insert_rows (links:=relabel q) (pre:=[]) (post:=DisjointCoreCreate.Archive.ordinary (job.data.archive d))
    (kept:=job.data.archive d) (fresh_free q d) (Assemble.owned q c _ a'.alloc d) (by simp)
  exact perm

theorem posted (a' : Body q c) :
    let x := a'.nextData pre post rim
    (Indexing.refresh (relabel q) q.pass.fresh).Perm (DisjointCoreCreate.Archive.ordinary x.both) := by
  intro x
  have plain (y : Data) :
      DisjointCoreCreate.Archive.ordinary y.both = DisjointCoreCreate.Archive.ordinary (y.archive false) ++ DisjointCoreCreate.Archive.ordinary (y.archive true) :=
    List.filter_append ..
  have pair : (q.pass.result.fresh.map Prod.snd).Perm (Assemble.fresh q false ++ Assemble.fresh q true) := by
    apply q.pass.result.weave.1.perm.trans
    change (sta q ++ revised q).Perm _
    unfold Assemble.fresh plainSide
    split
    · rename_i e
      subst b
      exact List.perm_append_comm
    next e =>
      rw [ite_eq_left (by cases b <;> first | contradiction | rfl)]
  have old : q.pass.fresh = q.pass.result.fresh.map Prod.snd ++ DisjointCoreCreate.Archive.ordinary job.data.both := rfl
  rw [old,plain job.data,plain x]
  have order := (pair.append_right (DisjointCoreCreate.Archive.ordinary (job.data.archive false) ++ DisjointCoreCreate.Archive.ordinary (job.data.archive true))).trans
    (reorder _ _ _ _)
  apply (order.map (Incident.site (relabel q))).trans
  rw [List.map_append]
  exact (record (pre:=pre) (post:=post) (rim:=rim) a' false).append
    (record (pre:=pre) (post:=post) (rim:=rim) a' true)

theorem value (τ : Params) (tags : Links) (z : SiteData) :
    Selection.costView τ (Incident.site tags z) = Selection.costView τ z := by
  apply Prod.ext
  · simp only [Selection.costView,siteReserve,Incident.site,List.length_map]
  ext v
  change v ∈ Second.marked τ [_] ↔ v ∈ Second.marked τ [z]
  simp [Selection.marked_iff,Incident.site,Incident.bound,Relabel.loc,Loc.eval]

theorem book (a' : Body q c) (τ : Params) :
    let x := a'.nextData pre post rim
    archiveReserve q.pass.fresh = archiveReserve (DisjointCoreCreate.Archive.ordinary x.both) ∧
      Second.marked τ q.pass.fresh = marks τ x := by
  intro x
  have pack := (posted (pre:=pre) (post:=post) (rim:=rim) a').map (Selection.costView τ)
  rw [Indexing.refresh,List.map_map,show Selection.costView τ ∘ Incident.site (relabel q) =
    Selection.costView τ from funext (value τ _)] at pack
  exact Selection.observations pack

end Accounting
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
