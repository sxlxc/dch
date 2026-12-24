module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.WestStart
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

namespace Block
open DisjointCoreCreate Excursion
variable {x : Data} {base : Heap} {k : ℕ} {zs : List SiteData} {word : Word}

theorem walk_start {l t : Tip.Register} (graph : Graph x k base)
    (same : x.lane b = (job.data.lane b).map (Relabel.loc (tags l t)))
    (atReg : word = .ptr a.left.addr) :
    ∀ᶠ τ in levels, ∀ e : Slab τ (frontSource job.post), ∀ c : Columns,
      (∀ z ∈ zs.head?, b ≠ z.polarity →
        e.w.faces.p.point.1 ≤ c.lo z ∧ c.lo z ≤ (job.lo.eval τ).1) →
      Selective.Start x τ c b zs word := by
  obtain ⟨_,_,_,span⟩ := job.post.model.span
  have physical : Cursor.Physical job.data job.ext b :=
    ⟨job.post.lanes b,job.post.pins,job.post.targets b⟩
  obtain ⟨_,_,slab⟩ := job.post.slab
  have clear : ¬scalarTag job.ext job.lo.addr := by
    obtain ⟨_,_,index⟩ := job.post.live b job.lo (by simp [span])
    obtain ⟨row,lk,_,mark⟩ := index.loc
    rintro ⟨_,read,deep⟩
    cases Option.some.inj (lk.symm.trans read)
    rw [mark.resolve_right (fun bad => slab.decoded job.lo (by simp) bad.2.2.2)] at deep
    cases e : job.lo.shortcut <;> simp [e,DCH.Unified.JoinDelete.optPtr] at deep
  filter_upwards [a.bounds,job.post.model.exact] with τ away current
  intro e c side
  obtain ⟨geo,_,owners⟩ := current b
  have model : Cursor.Model job.data b τ ((painted τ J G).side b).toFinset (job.x.family τ b) :=
    ⟨e.chains b,owners,geo.apart,geo.region⟩
  rw [atReg]
  cases zs with
  | nil => intro z hit;cases hit
  | cons z rest =>
    intro u mem neq
    have eq : z = u := Option.some.inj (show some z = some u from mem)
    subst u
    have cut := side z mem neq
    exact begin_at (zs:=rest) physical (v:=job.lo) (by simp [span]) a.west
      (job.post.lanes b).unique model.increasing same graph clear (by decide) a.westWalk
      ((away e).1.le.trans cut.1) cut.2 z mem neq

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
