module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SupplyRun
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
open BackPrep (Source storeReg)
open RegisterMap (gather store)
open WireToBack (WireToBackWidth)
variable {M : ℕ} {r : Frame (A M)}
  (q : Routed r y events div initial final s a elapsed work) (z : Lookup M)


theorem supply_price (a b c d n : ℕ) :
    a+1+(b+1+n+1+c)+d = a+1+(b+1+1+c)+n+d := by omega

theorem program_runs {v : Fin M → Word} {n : ℕ}
    (ev : z.call.Runs (z.start q) ⟨v,q.output.heap⟩ n y.size) :
    ∃ t, (z.program b).Runs q.output t (z.fixed b+n) y.size ∧
      bank t = resultStore q v z.inputs := by
  obtain ⟨t,place,last⟩ := place_runs q z v
  let i := bundle (extraSpace M) nilIx
  have whole := Routine.seq_runs i (form_runs q) (Routine.seq_runs i (read_runs q z ev) place)
  have price := supply_price formCost (Dock.cost fromRim z.args)
    (transferCost (origin M nilIx) blankIx (loadArgs b z.inputs)) 0 n
  rw [Nat.add_zero,Nat.add_zero] at price
  exact ⟨t,whole.mono price.le (max_le le_rfl (max_le le_rfl le_rfl)),last⟩

structure Published (P : Invariant) (D : Directory) (k A' total : ℕ)
    (q : Routed r y events div initial final s a elapsed work) (z : Lookup M) where
  info : Records q
  front : ℕ
  phase : ℕ
  names : Name
  window : SpineBack.Window
  pub : Publication P D k front phase job names info.plan window
  commit : Repair.PreparedCommit pub.run.log pub.run.book flip info.win.pre (regs q) pub.run.t.heap pub.committed
  accepts : pub.setup.accepts (regs q ∘ Repair.serviceSlot)
  values : Fin M → Word
  cost : ℕ
  run : z.call.Runs (z.start q) ⟨values,q.output.heap⟩ cost y.size
  ok : Provided q values info z.inputs window
  entry : total+(z.fixed b+cost) ≤ front + phase + A'*units I J xs

theorem Published.supply {P : Invariant} {D : Directory} {k A' total : ℕ}
    (a : Published P D k A' total q z)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (memo : Remembered h (u p) root (savedHull r)) (search : Bridge.Searches job events div) :
    ∃ t m, (z.program b).Runs q.output t m y.size ∧ WireInput P D k A' (total+m) job (bank t) a.pub.setup.code := by
  obtain ⟨_,go,eq⟩ := program_runs q z a.run
  refine ⟨_,_,go,?_⟩
  rw [eq]
  exact wire_ok q a.values a.info actual edit memo search a.pub a.ok a.entry a.commit a.accepts

end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
