module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OrdinaryPhysical
import Mathlib.Tactic

/-! Shrinking a candidate lane can only remove colors at a retained guard with fixed facing exits. -/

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
namespace GuardLift

variable {z : SiteData} {d : Bool} {e : BoundRec} {x x' : Data} {tags : Links}
  {v : Loc} {vs : List Loc} {w : Option Loc} {rt : Option ℕ} {c : Cut}


open Historical Exchange PhysMergerStep
open Launch (oldInner oldOuter edited family)
variable {S V T : Finset Point} {H : Finset Shortcut} {tab : CandidateTable S}
  {view : SpliceView} {l r : SiteEnd S V H} {high : Bool}

open Stamp
open SplitterFast (fastSplitter)
open CertRefine
variable {a₀ : SiteEnd S V H} {U W : Finset Point} {L : Finset Shortcut} {n : ℕ}
  {old : ProtectedColoring n} {blue red : Option Point} {r₀ : Exchange.Record tab V H}
  {us : List (SiteInput S)} {ws : List (SiteInput U)}

theorem right {q w x : Point} (a : VertexRays S q) (c : VertexRays U w) (eq : q = w)
    (sub : upperClosure U ⊆ upperClosure S) (test : rightShadowTest c x) :
    rightShadowTest a x := by
  subst w
  by_cases le : q.1 ≤ x.1
  · exact .inl le
  obtain ⟨m,hc,yes⟩ := test.resolve_left le
  have edge := c.rightEdge
  rw [hc] at edge
  obtain ⟨v,hv,pos,rfl⟩ := edge.1
  have live := sub (subset_upperClosure _ hv)
  have upper := a.rightEdge
  cases hit : a.toRight with
  | none =>
    rw [hit] at upper
    exact False.elim (pos.not_ge (VertexRays.closure_x_le upper live))
  | some t =>
    rw [hit] at upper
    have slope := (dual_le_right pos t).mp (dual_le_on_upperClosure upper.2 v live)
    exact .inr ⟨_,hit,(add_le_add_right
      (mul_le_mul_of_nonpos_right slope (sub_nonpos.mpr (le_of_not_ge le))) _).trans yes⟩

theorem left {q w x : Point} (a : VertexRays S q) (c : VertexRays U w) (eq : q = w)
    (sub : upperClosure U ⊆ upperClosure S) (test : leftShadowTest c x) :
    leftShadowTest a x := by
  subst w
  by_cases le : x.1 ≤ q.1
  · exact .inl le
  obtain ⟨m,hc,yes⟩ := test.resolve_left le
  have edge := c.leftEdge
  rw [hc] at edge
  obtain ⟨v,hv,pos,rfl⟩ := edge.1
  have live := sub (subset_upperClosure _ hv)
  have lower := a.leftEdge
  cases hit : a.toLeft with
  | none =>
    rw [hit] at lower
    exact False.elim (pos.not_ge (VertexRays.closure_x_ge lower live))
  | some t =>
    rw [hit] at lower
    have slope := (dual_le_left pos t).mp (dual_le_on_upperClosure lower.2 v live)
    exact .inr ⟨_,hit,(add_le_add_right
      (mul_le_mul_of_nonneg_right slope (sub_nonneg.mpr (le_of_not_ge le))) _).trans yes⟩

theorem tests (sub : upperClosure U ⊆ upperClosure S)
    (tested : GuardTests us red blue old) (eq : us.map SiteInput.p = ws.map SiteInput.p) :
    GuardTests ws red blue old := by
  have len := congrArg List.length eq
  simp only [List.length_map] at len
  have agree (i) (h : i < ws.length) : us[i].p = ws[i].p := by
    have hi : i < us.length := by omega
    simpa [List.getElem?_map,hi,h] using congrArg (fun vs => vs[i]?) eq
  constructor
  · rintro i hi guard ⟨x,hx,test⟩
    apply tested.1 i (by omega) guard
    exact ⟨x,hx,right us[i].ray ws[i].ray (agree i hi) sub test⟩
  rintro i hi guard ⟨x,hx,test⟩
  apply tested.2 i (by omega) guard
  exact ⟨x,hx,left us[i].ray ws[i].ray (agree i hi) sub test⟩

end GuardLift
end DCH.Unified.Merger.PhysMergerFinal.Finish
