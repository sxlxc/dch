module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeRecordValues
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

namespace Before
open Block
open Retiring
variable {r : Block.Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

open BackPrep (Source storeReg)
variable {M : ℕ} (v : Fin M → Word)

open BackPrep (FreshSites)
open WireToBack
open BackChain (BackChainWidth)
variable {P : Invariant} {D : Directory} {k A n fr ph : ℕ} {u' : Name}
  {j : Bool → LaneInputs M} {w : SpineBack.Window}
variable (c : Records q)

theorem staging (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (memo : Remembered h (u p) root (savedHull r))
    (search : Bridge.Searches job events div)
    (pub : Publication P D k fr ph job u' c.plan w)
    (ok : Provided q v c j w) (right : w.right = job.right)
    (saved_eq : pub.recorded = Finish.saved job) (entry : n ≤ fr + ph + A*units I J xs)
    (commit : Repair.PreparedCommit pub.run.log pub.run.book flip c.win.pre (regs q) pub.run.t.heap pub.committed)
    (accept : pub.setup.accepts (regs q ∘ Repair.serviceSlot)) :
    ∃ st : Staged P D k A n job (emitted events) q.selected.wire q.selected.items
      (Dock.data (backArgs b j) (signals q v)), st.pub.setup.code = pub.setup.code := by
  obtain ⟨_,boxes,_⟩ := q.selected.batch.propose actual edit c.inputs c.wl c.er search c.win
  obtain ⟨lo,hi⟩ := q.selected.batch.fresh_ready actual edit c.inputs c.wl c.er c.disjoint
  exact ⟨⟨c.plan,w,u',fr,ph,entry,pub,rfl,boxes,c.lane,c.inputs.l,c.inputs.r,rfl,rfl,
    c.west,c.east,c.wl.crossing,c.er.crossing,lo,hi,rfl,regs q,commit,accept,reserves,
    by rw [saved_eq]; exact back_eq q v c memo pub ok right⟩,rfl⟩

theorem wire_ok (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (memo : Remembered h (u p) root (savedHull r))
    (search : Bridge.Searches job events div)
    (pub : Publication P D k fr ph job u' c.plan w)
    (ok : Provided q v c j w) (right : w.right = job.right)
    (saved_eq : pub.recorded = Finish.saved job) (entry : n ≤ fr + ph + A*units I J xs)
    (commit : Repair.PreparedCommit pub.run.log pub.run.book flip c.win.pre (regs q) pub.run.t.heap pub.committed)
    (accept : pub.setup.accepts (regs q ∘ Repair.serviceSlot)) :
    WireInput P D k A n job (resultStore q v j) pub.setup.code := by
  have batch := q.selected.batch
  refine ⟨_,_,_,_,rfl,batch.input,_,_,_,_,?_,batch.after_,
    staging q v c actual edit memo search pub ok right saved_eq entry commit accept⟩
  have eq : (resultStore q v j).size = y.size := by rw [← result_eq]; exact q.size
  rw [eq]
  exact batch.run

end Before

end DCH.Unified.Merger.PhysMergerFinal.Finish
