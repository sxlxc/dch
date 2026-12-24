module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SweepNames
public import DCH.Unified.Merger.PhysMergerFinal.Refresh.SecondHit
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

open Refine Overlay CertRefine PhysMergerStep
open Launch (oldInner oldOuter edited family End)
open CutList
namespace SweepNames

variable {z z' y' : SiteData} {east : Bool} {line : Line} {v w : Loc}

def Drawn (job : Start.Work root I J K G u b flip p xs h f src out) (east : Bool) (d : BoundRec) :=
  Refresh.NewContact job d ∨ ∃ z ∈ stream false job.hist,
    boundary z east = d ∧ Refresh.Clear job z east

theorem drawn (done : Refresh.Fate job z (some z')) (mem : z ∈ stream false job.hist) :
    ∀ east, Drawn job east (boundary z' east) := by
  intro east
  cases done with
  | same lo hi =>
    exact .inr ⟨z,mem,rfl,by cases east;exact lo;exact hi⟩
  | @single _ back _ _ _ far step _ =>
    by_cases eq : east = back
    · subst east; exact .inl step.contact
    have other : east = !back := by cases east <;> cases back <;> simp_all
    subst east
    exact .inr ⟨z,mem,step.other.symm,far⟩
  | both _ _ step =>
    cases east
    · change Drawn job false z'.lo
      rw [step.low]
      exact .inl step.first.contact
    exact .inl step.contact

theorem trail {g : Heap} {ys zs : List SiteData} (t : Launch.Trail a g ys zs) :
    ∀ z ∈ zs, z.polarity = !b → ∀ e, Drawn job e (boundary z e) := by
  induction t with
  | empty => simp
  | reverse mem own st tail ih =>
    intro x m side
    rcases List.mem_cons.mp m with rfl|m
    · have bad := ((Launch.Trail.reverse mem own st tail).sources _ List.mem_cons_self).2.1 mem
      have eq := bad.1.symm.trans side
      cases b <;> contradiction
    exact ih _ m side
  | @forward r o _ _ mem fate _ _ tail ih =>
    intro x m side
    rcases List.mem_append.mp m with m|m
    · cases o with
      | none => contradiction
      | some z =>
        have eq : x = z := List.mem_singleton.mp m
        subst x
        exact drawn fate mem
    exact ih _ m side

def Inherited (job : Start.Work root I J K G u b flip p xs h f src out) (e : Bool) (d : BoundRec) :=
  ∃ y x, Fixed.Checked job y e x ∧ Drawn job e (boundary y e) ∧ d = boundary x e

theorem both {ys zs : List SiteData}
    (fld : List.Forall₂ Fixed.Fields ys zs) (acted : List.Forall₂ (Fixed.Both job) ys zs)
    (all : ∀ z ∈ ys, z.polarity = !b → ∀ e, Drawn job e (boundary z e)) :
    ∀ x ∈ zs, x.polarity = !b → ∀ e, Inherited job e (boundary x e) := by
  induction fld with
  | nil => simp
  | @cons r k _ _ field _ ih =>
    cases acted with
    | cons act tail =>
      intro x m side e
      rcases List.mem_cons.mp m with eq|m
      · subst x
        have pol : r.polarity = !b := by rw [field.1] at side;exact side
        have at_ := all _ List.mem_cons_self pol
        obtain ⟨v,hv,hw⟩ := act pol
        cases e
        · exact ⟨r,v,hv,at_ _,hw.other⟩
        exact ⟨v,k,hw,by rw [show boundary v true = boundary r true from hv.other];exact at_ _,rfl⟩
      exact ih tail (fun z m => all z (.tail _ m)) x m side e

theorem input (first : First a target elapsed τ)
    (check : ∀ e d, Inherited job e d → EndAt job.data (!b) d) :
    ReadyNames job.data (!b) (first.pass.plans.flatMap Refresh.Parcel.jobs) := by
  intro j m
  have ready := (first.pass.aligned.ready j m).pending
  have row : j.z ∈ first.rows := by
    rw [←first.pass.records]
    obtain ⟨plan,mp,hit⟩ := List.mem_flatMap.mp m
    refine List.mem_flatMap.mpr ⟨_,mp,?_⟩
    cases plan with
    | reverse => contradiction
    | probe =>
      cases List.mem_singleton.mp hit
      exact List.mem_cons_self
  obtain ⟨_,_,pre,next,_⟩ := first.prepared.result
  have ends := both next.fields next.both (trail pre.sites) _ row ready.side
  exact ⟨ready.side,ready.lane,check false _ (ends false),check true _ (ends true),
    keys_of_candidate ready.keys⟩

end SweepNames

end DCH.Unified.Merger.PhysMergerFinal.Finish
