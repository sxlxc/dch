module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceHead
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClosedWeave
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


open Set Historical Overlay GuardIndex PhysMergerStep

theorem Surface.head (s : Surface D k q c) (closed : ClosedFaces job) :
    ∀ z ∈ (slice q us vs).mid.head?, z.polarity = !b := by
  obtain ⟨t,valid,first,d,_⟩ := (closed.and q.selected.passages).exists
  obtain ⟨west,east⟩ := valid first.pass.ctx.toSlab first.pass.frontRows
  let hist := (Reverse.history first).repaired
  have head := Western.outward first.pass.ctx.fr west east d.result.op
    (SiteBand.fuse_correct hist.tiling hist.geometry.roofSite)
  have head : (q.pass.result.fresh.map Prod.fst).head? = some false :=
    (congrArg List.head? (EnclosedSpan.weaves q d s.edit s.search s.clean).1).trans head
  intro z m
  have label := s.labels
  change z ∈ ((q.pass.result.fresh.map Prod.snd).map (Incident.site (relabel q))).head? at m
  cases eq : q.pass.result.fresh with
  | nil => rw [eq] at head; contradiction
  | cons y ys =>
    rw [eq] at head m
    have bit : y.1 = false := Option.some.inj head
    specialize label y (by simp [eq])
    rw [bit] at label
    cases Option.some.inj m
    exact label

theorem Snapshot.finish_closed (sn : Snapshot a' D (a'.currentData us vs rim) name)
    (s : Surface D k q c) (cut : spine job.x = us ++ (job.rows.map Prod.snd ++ vs))
    (opt : Economy q) (closed : ClosedFaces job)
    (bands : SlabTiling q (a'.currentData us vs rim) us vs) :
    Nonempty (Settlement a' D (onHand M b) 1) := by
  obtain ⟨ord,stable,start⟩ := sn.retiled s cut closed bands (s.head closed)
  exact sn.settle s cut ord stable (sn.fills s cut bands) start (sn.charge s cut opt)

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
