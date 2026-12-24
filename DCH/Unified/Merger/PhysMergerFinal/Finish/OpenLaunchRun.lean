module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLaunch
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


namespace Block.Opened
open EnclosedSpan.SweepEdges.SideRun
open EnclosedSpan.SweepEdges.SideRun.Board (Compact DeviceWidth)
open WingChain
open BackPrep (Source storeReg)
open ArchivePath (archives)
open FingerTree24Mut (Step)


private theorem sequential {m n k j : ℕ}
    {p : Routine (n+k) 10} {f : Routine (n+k+j) 10} (guard : Fin (n+k+j))
    {a b : Fin n → Word} {x y : Fin k → Word} {z w : Fin j → Word}
    (u : Fin m → Word) {h g : Heap} {l peak steps : ℕ}
    (run : p.Runs (Banks.store a x h) (Banks.store b y g) l peak)
    (end_ : f.Runs (Banks.store (storeReg b y) z g)
      (Banks.store (storeReg b y) w g) steps g.keys.card) :
    (RegisterMap.program (.seq guard (p.bank j) f) (Banks.right m (n+k+j))).Runs
      ⟨storeReg u (storeReg (storeReg a x) z),h⟩
      ⟨storeReg u (storeReg (storeReg b y) w),g⟩ (l+1+steps) peak := by
  have first_ : (p.bank j).Runs (Banks.store (storeReg a x) z h)
      (Banks.store (storeReg b y) z g) l peak := Routine.bank_runs p z run
  have limit : g.keys.card ≤ peak := run.output_size
  have both := Routine.seq_runs guard first_ end_
  rw [max_eq_left limit] at both
  exact Banks.right_runs (a:=u) (b:=storeReg (storeReg a x) z) (h:=h)
    (t:=Banks.store (storeReg b y) w g) both

variable {r : Frame (A Width)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Margin.Scope job) (device : Fin DeviceWidth → Word)

theorem launch_runs {left right : Bool} {n peak : ℕ}
    (same : device ∘ Board.packet = q.packet)
    (sp : Split sc.recorded.heap sc.ext archive)
    (run : (Board.mounted b left right).Runs
      (Banks.store (seed q) (fun _ => .nil) q.output.heap)
      (Banks.store device sc.recorded.reg sc.recorded.heap) n peak) :
    (launch b left right).Runs
      ⟨Dock.data arguments (callers q),q.output.heap⟩
      ⟨populated sc device,sc.recorded.heap⟩ (n + 1 + toll) peak := by
  have rhs := collect_runs sc device (fun _ => .nil) ((congrFun same _).trans q.nil_) sp
  rw [start_eq]
  exact sequential (Fin.castAdd 8 deadIx) (fun _ : Fin 3072 => .nil) run rhs

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish
