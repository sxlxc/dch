module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPolarity
public import DCH.Unified.Merger.TwoPhaseEngine.CursorWalkHardware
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


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384

namespace Excursion
open EnclosedSpan SweepEdges
variable {g : Heap} {left right : Bool} {handle target_ : Word}

open Block

theorem begin_moved {x : Data} {k : ℕ} {l t : Tip.Register}
    (graph : Graph x k g)
    (same : x.lane (!b) = (job.data.lane (!b)).map (loc (tags l t)))
    (ok : Accessible job left handle) (done : Recovered job left handle target_) :
    ∀ᶠ τ in levels, left = true → ∀ (v : Loc), v ∈ job.data.lane (!b) → handle = .ptr v.addr →
      Cursor.Model job.data (!b) τ (oldInner job τ) (job.x.family τ (!b)) →
      ∀ (c : ℝ) (u : Loc), Bracket τ (oldInner job τ) u v c →
      ∀ i : SiteEnd (edited job τ) (oldInner job τ) (job.x.family τ (!b)),
      DCH.Merger.closedColumns (UpperChain (discretize (oldInner job τ)
        (job.x.family τ (!b)))) i.point.1 c ≤ 32 → i.point.1 ≤ c →
      ∀ (cols : Columns) (zs : List SiteData), (∀ z ∈ zs.head?, cols.lo z = i.point.1) →
        Selective.Start x τ cols (!b) zs target_ := by
  cases left
  · exact Eventually.of_forall fun _ bad => Bool.noConfusion bad
  obtain ⟨v,_,at_,safe⟩ := ok rfl
  filter_upwards [done rfl] with τ valid _ w mw hit geo c y br i small hi cols zs low
  obtain ⟨j,mj,word,go,top⟩ := valid w mw hit
  have high := top geo c y br i small
  have key := Word.ptr.inj (at_.symm.trans hit)
  have blank : ¬ scalarTag (floorHeap job) w.addr := key ▸ safe
  rw [word]
  cases zs with
  | nil => intro z hz;cases hz
  | cons z tail =>
    have eq := low z (by simp)
    exact begin_at (z:=z) (zs:=tail) (Border.physical (floor_support job) _) mw mj
      (job.post.lanes _).unique geo.increasing same graph blank (by decide : 34 ≤ 100)
      go (high.trans_eq eq.symm) ((eq.trans_le hi).trans br.col.2)

end Excursion
end DCH.Unified.Merger.PhysMergerFinal.Finish
