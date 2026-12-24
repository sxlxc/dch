module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinCarry
public import DCH.Unified.Merger.PhysMergerFinal.Finish.AfterJoin
import Mathlib.Tactic

/-! Column restrictions required only for pins on surviving sites. -/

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

def SafeColumns (job : Work root I J K G u b flip p xs h f src out)
    (x : Data) (w : SpineBack.Window) (t : Params) (cols : Columns) :=
  let next := Axis.columns t (painted t J G) x
  ∀ v ∈ x.all, v ∉ w.touched → ∀ z ∈ job.x.all, z ≠ job.a.pivot → z.cache = v.cache → Enabled job.x z →
    ∀ y ∈ spine job.x, y ∉ job.rows.map Prod.snd → (z.eval t).1 ∈ Ico (cols.lo y) (cols.hi y) → z.side ≠ y.polarity →
      Enabled x v ∧ ∃ site ∈ spine x, site.addr = y.addr ∧
        (v.eval t).1 ∈ Ico (next.lo site) (next.hi site) ∧ v.side ≠ site.polarity

def CoveredColumns (job : Work root I J K G u b flip p xs h f src out)
    (x : Data) (w : SpineBack.Window) (t : Params) (cols : Columns) :=
  let A := painted t I K
  let B := painted t J G
  let next := Axis.columns t B x
  ∀ d, ∀ P : PairAt t B x d, ∀ v ∈ x.lane d, PinnedVertex t B x d v →
    (v.eval t).1 ∈ Icc P.e.point.1 P.f.point.1 →
    (v.eval t).1 ∈ forwardZone (B.side (!d)).toFinset (B.side d).toFinset (x.family t d) →
    ∀ z ∈ spine x, (v.eval t).1 ∈ Ico (next.lo z) (next.hi z) →
      (v ∈ w.clipped d ∧ z ∈ w.band.mid) ∨ (v ∉ w.clipped d ∧
        ∃ q ∈ job.x.lane d, q ≠ job.a.pivot ∧ q.cache = v.cache ∧ q.eval t = v.eval t ∧
          PinnedVertex t A job.x d q ∧
          (q.eval t).1 ∈ forwardZone (A.side (!d)).toFinset (A.side d).toFinset (job.x.family t d) ∧
          (∃ Q : PairAt t A job.x d, (q.eval t).1 ∈ Icc Q.e.point.1 Q.f.point.1) ∧
          ∀ y ∈ spine job.x, (q.eval t).1 ∈ Ico (cols.lo y) (cols.hi y) → y.addr = z.addr ∧ y ∉ job.rows.map Prod.snd)

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
