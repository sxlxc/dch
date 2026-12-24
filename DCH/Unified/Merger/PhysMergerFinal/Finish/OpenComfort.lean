module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRetreat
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

def Accessible (job : Work root I J K G u b flip p xs h f src out) (left : Bool) (handle : Word) :=
  left = true → ∃ v ∈ job.data.lane (!b), handle = .ptr v.addr ∧ ¬scalarTag (floorHeap job) v.addr

def Recovered (job : Work root I J K G u b flip p xs h f src out) (left : Bool)
    (handle result : Word) :=
  left = true → ∀ᶠ t in levels, ∀ v ∈ job.data.lane (!b), handle = .ptr v.addr →
    ∃ j ∈ job.data.lane (!b), result = .ptr j.addr ∧
      Cursor.Walk (floorHeap job) false 34 v j ∧
      ∀ (_geo : Cursor.Model job.data (!b) t (oldInner job t) (job.x.family t (!b)))
        (l : ℝ) (u : Loc), Bracket t (oldInner job t) u v l →
        ∀ i : SiteEnd (edited job t) (oldInner job t) (job.x.family t (!b)),
          DCH.Merger.closedColumns (UpperChain (discretize (oldInner job t)
            (job.x.family t (!b)))) i.point.1 l ≤ 32 → (j.eval t).1 ≤ i.point.1

def back (left : Bool) : Routine 6 10 :=
  if left then Cursor.march false 34 else Routine.skip _ _

theorem back_runs (inc : Contains (floorHeap job) g)
    (st : Store 6 10) (mem : st.heap = g) (ptr : st.reg 1 = handle)
    (ok : Accessible job left handle) :
    ∃ next, (back left).Runs st next 578 st.size ∧ next.heap = g ∧
      Recovered job left handle (next.reg 1) := by
  subst g
  cases left with
  | false =>
    exact ⟨st,(Routine.skip_runs _).mono (by decide) le_rfl,rfl,fun h => Bool.noConfusion h⟩
  | true =>
    obtain ⟨v,mv,at_,safe⟩ := ok rfl
    have p : Cursor.Physical job.data (floorHeap job) (!b) := physical (floor_support job) _
    obtain ⟨q,mq,ok_,hop,step⟩ := p.step false mv safe
    obtain ⟨j,mj,walk,path⟩ := p.walk false 33 mq ok_
    have run : Cursor.Walk (floorHeap job) false 34 v j := .cons hop walk
    obtain ⟨next,call,heap,word,_⟩ := Cursor.march_runs (s:=st) (east:=false)
      (ptr.trans at_) (run.mono inc) rfl
    refine ⟨next,call,heap,?_⟩
    intro _
    filter_upwards [step,path] with t one rest
    intro u mu same
    have eq := List.inj_on_of_nodup_map (job.post.lanes _).unique mv mu
      (Word.ptr.inj (at_.symm.trans same))
    subst u
    exact ⟨j,mj,word,run,fun model _ _ br i space =>
      catch_span i (catch_edge br model mq (one model)) space (rest model)⟩

end Excursion
end DCH.Unified.Merger.PhysMergerFinal.Finish
