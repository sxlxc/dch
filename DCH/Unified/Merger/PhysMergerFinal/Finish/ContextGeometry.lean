module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ContextPredict
public import DCH.Unified.Merger.PhysMergerFinal.Finish.KeptGeometry
public import DCH.Unified.Merger.PhysMergerFinal.Finish.TagInvariant
import Mathlib.Tactic

/-! Geometry of the archive after retiring and replacing a set of ordinary rows. -/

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

/-- The tilings are presented in geometric order. -/
def ArchiveBound.Tilings (x : Data) (J : Inputs) (t : Params) :=
  ∀ b, Certified t (J.side b) (J.side (!b)) (x.family t (!b)) (History.plain x b)

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

namespace Body
open DisjointCoreCreate (mixed)
open DisjointCoreCreate.Archive (ownerPairs)

structure Geometry (job : Work root I J K G u b flip p xs h f src out)
    (x : Data) (tags : Links) (bg : Basis job := .original job) : Prop where
  visible : ∀ᶠ t in levels, x.hull.map (Loc.eval t) = (painted t J G).visible
  partners : ∀ s ∈ x.both, ∀ o ∈ s.owner, DisjointCoreCreate.Bridge.OwnerAt x s o
  polarity : ∀ d, ∀ z ∈ x.archive d, z.polarity = d
  edges : (ownerPairs x).Perm (mixed x.hull)
  span : ∀ d, ∀ z ∈ bg.stock d, z.owner = none →
    DisjointCoreCreate.Log.Slice x d (DisjointCoreCreate.Incident.site tags z)
  tilings : ∀ᶠ t in levels, ArchiveBound.Tilings x (painted t J G) t
  renewal : SurvivingGeometry x J G
  marks : DisjointCoreBack.Marks x
  guard : Guarded x J G

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
