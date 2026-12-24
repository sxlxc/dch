module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordPlan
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
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

open BackPrep (Source storeReg)
variable {M : ℕ} (v : Fin M → Word)

open BackPrep (FreshSites)
open WireToBack
open BackChain (BackChainWidth)
variable {P : Invariant} {D : Directory} {k A n fr ph : ℕ} {u' : Name}
  {j : Bool → LaneInputs M} {w : SpineBack.Window}
variable (c : Records q)

theorem equal_mids {x : Data} {z : ℕ} (locality : Locality x w I J G xs c.plan z) :
    ∀ d, (w.cuts d).mid.map Loc.addr = (picked q d).vs.map Loc.addr := by
  intro d
  cases d
  · exact locality.west.trans (congrArg (List.map Loc.addr) c.inputs.left.plan.1)
  exact locality.east.trans (congrArg (List.map Loc.addr) c.inputs.right.plan.1)

theorem source_eq (memo : Remembered h (u p) root (savedHull r))
    (pub : Publication P D k fr ph job u' c.plan w) (ok : Provided q v c j w) :
    Dock.data (sourceArgs b j) (signals q v) =
      clearSrc c.plan w (Finish.saved job) c.west c.east := by
  have lanes := lanePair_eq q v j ok.lanes (equal_mids q c pub.locality) pub.right ok.fresh
  have hull := contour_eq q v c.read memo
  unfold sourceArgs clearSrc
  rw [append_eq,append_eq,append_eq,append_eq,outer_eq,outer_eq,hull,lanes,one_word,
    c.wl.plain,c.er.plain]
  rfl

theorem back_eq (memo : Remembered h (u p) root (savedHull r))
    (pub : Publication P D k fr ph job u' c.plan w) (ok : Provided q v c j w) :
    Apart id (Dock.data (backArgs b j) (signals q v))
      (backInput (w:=w) (p:=c.plan) c.inputs.l c.inputs.r (Finish.saved job)
        c.west c.east (regs q) reserves).reg := by
  have west := work_eq q v false c.left (j false) ok.low q.selected.wire.heap
  have east := work_eq q v true c.right (j true) ok.high c.inputs.l.output.heap
  change _ = (c.left.work (Context.original q).wire.heap).reg at west
  change _ = (c.right.work _).reg at east
  rw [← c.inputs.left.bank] at west
  rw [← c.inputs.right.bank] at east
  rw [backArgs,append_eq,append_eq,append_eq,destination_eq,source_eq q v c memo pub ok,west,east]
  exact ready_eq (p:=c.plan) w _ _ _ _ _ (regs q)

def resultStore (q : Routed r y events div initial final s a elapsed work)
    (v : Fin M → Word) (j : Bool → LaneInputs M) :=
  postTwoPhaseStore (emitted events) div (wireFrame q.selected.archive q.selected.base f)
    (Dock.data (backArgs b j) (signals q v))

private theorem storeJoin {m n : ℕ} (x : Fin m → Word) (y : Fin n → Word) (k : Heap) :
    Store.mk (storeReg x y) k = Banks.store x y k := rfl

private theorem reg_join {es : List Event} {div base : Heap} (z : Fin BackChainWidth → Word)
    {H : Heap} (eq : H = div ∪ (CrossingWire.eventHeap es ∪ base)) :
    Store.mk (storeReg z (Function.update (fun _ : Fin 24 => .nil) 0 (headE es))) H =
    postTwoPhaseStore es div base z := by
  rw [eq,storeJoin,postTwoPhaseStore]
  unfold CrossingWire.wireArgs
  rfl

theorem result_eq (j : Bool → LaneInputs M) :
    (⟨Dock.data (loadArgs b j) (signals q v),q.output.heap⟩ : Store WireToBackWidth 10)
      = resultStore q v j := by
  rw [loadArgs,append_eq,one_word]
  exact reg_join _ q.selected.batch.scrub.after_.eq

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
