module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationVolume
import Mathlib.Tactic

/-! The archive catalog follows from order, coverage of hull transitions and the transfer of active and retained owner data. -/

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



open DisjointCoreCreate (mixed mixedFrom)
open DisjointCoreCreate.Archive (ownerPairs)
variable {placed : Heap} {u' : Name} {w : SpineBack.Window} {k : ℕ}

private theorem mixed_nodup {xs : List Loc} (nd : (xs.map Loc.addr).Nodup) :
    (mixed xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons v tail ih =>
    cases tail with
    | nil => exact List.nodup_nil
    | cons u tail =>
      have nd' := List.nodup_cons.mp nd
      specialize ih nd'.2
      change (mixedFrom v (u::tail)).Nodup
      rw [mixedFrom]
      split
      · exact ih
      refine List.nodup_cons.mpr ⟨fun m => nd'.1 (List.mem_map_of_mem ?_),ih⟩
      exact (DisjointCoreCreate.Bridge.mixed_mem (xs:=u::tail) m).1

theorem catalog (edit : PerturbedEdit I K b p xs J G flip)
    (fc : Predict q c a'.ids x tags)
    (free : x.Unanchored) (graph : Graph x c.plan.hull.root base)
    (names : IndexedHull.Names x J G u') (jump : x.jump = installed c.plan.jumps c.plan.jobs)
    (owned : Owned x c.plan.jumps) (geo : Geometry job x tags ctx.bg)
    (perm : ∀ b, (History.plain x b).Perm (DisjointCoreCreate.Archive.ordinary (x.archive b))) :
    Catalog c.plan x J G u' := by
  have src := Predict.source fc
  have all := (Seek.nested edit.pivot.2.2.2 G).and ((Predict.lanes fc).and geo.tilings)
  obtain ⟨t,pad,active,nest,lanes,rows⟩ :=
    ((TieBookWrapper.padded edit.pivot.2.2.2 G).and (geo.renewal.facts.and all)).exists
  refine ⟨src,names,ArchiveBound.capacity graph pad geo.partners geo.edges.length_eq lanes
    active rows perm nest,jump,owned,a'.retained fc free,geo.polarity,
    geo.edges.nodup_iff.mpr (mixed_nodup graph.simple),geo.edges.length_eq,?_⟩
  filter_upwards [all] with t out
  refine ⟨out.1,?_,out.2.1,out.2.2⟩
  intro v m
  obtain ⟨d,md⟩ : ∃ d, v ∈ x.lane d :=
    (List.mem_append.mp m).elim (fun n => ⟨false,n⟩) (fun n => ⟨true,n⟩)
  apply CutList.active_source (I:=J) (b:=d) (K:=G) (Finset.Subset.refl _)
  rw [←src]
  exact List.mem_map_of_mem md

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
