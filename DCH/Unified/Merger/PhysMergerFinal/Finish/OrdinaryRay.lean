module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OrdinaryWings
import Mathlib.Tactic

/-! Locate the recorded exit on the stationary wings and preserve its original edge or cut. -/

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


open DisjointCoreCreate Relabel Refine
namespace ArchiveNames

variable {z : SiteData} {d : Bool} {e : BoundRec} {x x' : Data} {tags : Links}
  {v : Loc} {vs : List Loc} {w : Option Loc} {rt : Option ℕ} {c : Cut}


open Historical Exchange PhysMergerStep
open Launch (oldInner oldOuter edited family)
variable {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {view : SpliceView} {l r : SiteEnd S V H} {high : Bool}

open Start.Fixed
open DisjointCoreCreate.Anchors
variable {r' : Block.Frame (3+N)} (q : Block.Routed r' y events div initial final s a elapsed work)
  {line : Line}

theorem outside_slice (ctx : Stage2Input τ (frontSource job.post))
    (c : PointCertificate (oldInner job τ) (oldOuter job τ) (family job τ))
    (stable : StableEnd ctx.view (.selected c)) (high : Bool) :
    facing c high ∈ upperClosure (edited job τ) ∧ ¬InSlice job τ (facing c high) := by
  have outside : ¬ctx.view.InEdit (facing c high).1 := by
    cases high
    · exact stable.2.2
    exact stable.2.1
  have not_at : (facing c high).1 ∉ Set.Ioo (job.lo.eval τ).1 (job.hi.eval τ).1 := by
    intro mid
    apply outside
    exact ⟨fun _ hit => Option.some.inj (ctx.fr.left.symm.trans hit) ▸ mid.1,
      fun _ hit => Option.some.inj (ctx.fr.right.symm.trans hit) ▸ mid.2⟩
  have far : (facing c high).1 ≤ (job.lo.eval τ).1 ∨ (job.hi.eval τ).1 ≤ (facing c high).1 :=
    or_iff_not_imp_left.mpr fun low => le_of_not_gt (fun hi => not_at ⟨lt_of_not_ge low,hi⟩)
  have here := (ctx.fr.edit.guard_fiber ctx.fr.left ctx.fr.right
    (z:=facing c high) far).mp (clipped c high)
  exact ⟨(mem_clippedRegion.mp here).1,fun meet => not_at meet.1⟩

include q in
theorem stationary_ray (edit : PerturbedEdit I K b p xs J G flip)
    (m : z ∈ job.data.archive (!b)) (plain : z.owner = none) {high : Bool}
    (kind : (boundary z high).kind = .established) (ml : line ∈ (boundary z high).line)
    (hit : Wing.RayHit job.x b v line.hitB line.route) (first_ : v ∈ line.hitA) :
    Wing.RayHit job.data b v line.hitB line.route := by
  cases last : line.hitB with
  | none =>
    rw [last] at hit
    generalize line.route = rt at hit ⊢
    cases hit with
    | wall ends =>
      apply Wing.RayHit.wall
      rw [(SweepNames.terminal job).1,(SweepNames.terminal job).2]
      exact ends
  | some u =>
    rw [last] at hit
    obtain ⟨τ,⟨first,pass,_⟩,touch⟩ := (q.selected.passages.and
      (SweepNames.touch (job:=job) edit hit first_ last)).exists
    obtain ⟨e,matching,safe⟩ := stationary_end pass m plain high
    cases e with
    | equality => exact Kind.noConfusion (kind.symm.trans matching.1)
    | selected c =>
      obtain ⟨_,_,k,mk,adj,orig,exit⟩ := matching
      cases Option.some.inj ((show (boundary z high).line = some line from ml).symm.trans mk)
      obtain ⟨inside,off⟩ := outside_slice first.pass.ctx c safe high
      have yes : (endpoint high line.a line.b).eval τ = c.origin := by
        cases high <;> exact orig
      have ne : facing c high ∉ edited job τ := fun bad =>
        avoids first.pass.ctx.fr.gp first.pass.ctx.fr.dis adj bad (on_ray adj yes).1
      exact (touch _ inside ne exit).resolve_right off

theorem other_ray (hit : Wing.RayHit job.x (!b) v w rt) : Wing.RayHit job.data (!b) v w rt := by
  cases hit with
  | edge adj => exact .edge (job.post.model.other.symm ▸ adj)
  | wall ext => exact .wall (by rw [job.post.model.other];exact ext)
  | @cut k mk =>
    have mem : (k.addr,k.left,k.right) ∈
        (job.data.cuts (!b)).map (fun c => (c.addr,c.left,c.right)) := by
      rw [job.post.model.retained]
      apply List.mem_map_of_mem
      simpa [CutList.retainedCuts] using mk
    obtain ⟨t,mt,eq⟩ := List.mem_map.mp mem
    simp only [Prod.mk.injEq] at eq
    rw [←eq.1,←eq.2.1,←eq.2.2]
    exact .cut mt

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish
