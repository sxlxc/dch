module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenAdapt
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenFloorAfter
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSupply
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLaunchRun
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenRelay
public import DCH.Unified.Merger.PhysMergerFinal.Finish.BeforeOpenCase
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardMatch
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

open EnclosedSpan.SweepEdges
variable {r : Frame (A Width)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Margin.Scope job) (device : Fin DeviceWidth → Word)
  {left right : Bool} {n : ℕ}

def inner (b left right : Bool) : Routine Width 10 :=
  .seq (Fin.castAdd Room (0 : Fin 3072)) (launch b left right) (Excursion.adapt b left right)

def dest (b left right : Bool) := backArgs b left right (inputs b left)

/-- The boundary routine uses the same registers for both kinds of edit.
The final repair selects the appropriate reporting routine separately. -/
def code : Before.CaseRoutine Room := fun _ b left right =>
  relay arguments (inner b left right) (dest b left right)

def overhead (b left right : Bool) := 1 + toll + 1 + 580 + charge arguments (dest b left right)

private theorem room_bound :
    q.output.size + 4*MachineArc.allowance I xs ≤ openPeak q := by
  apply Nat.add_le_add_left
  change 4 * (roundSpace * _) ≤ (4 * roundSpace + 2 * 4096 + 4096) * _
  rw [← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (le_trans (Nat.le_add_right ..) (Nat.le_add_right ..))

private theorem serial {w m l peak : ℕ} (i : Fin w) {f g : Routine w 10} {s t u : Store w 10}
    (one : f.Runs s t m peak) (two : g.Runs t u l t.size) :
    (Routine.seq i f g).Runs s u (m+1+l) peak :=
  (Routine.seq_runs i one two).mono le_rfl (max_le le_rfl one.output_size)

set_option maxRecDepth 32768 in
theorem execute (same : device ∘ Board.packet = q.packet)
    (sp : Split sc.recorded.heap sc.ext archive)
    (run : Board.Executed q left right (seed q) (fun _ => .nil) sc device n)
    (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (ok : Excursion.Accessible job left (device (Board.tabs left right 2))) :
    ∃ pads t, (code flip b left right).Runs q.output t (n + overhead b left right) (openPeak q) ∧
      bank t = ⟨Dock.data (upload (dest b left right)) (liveWords q sc device pads),sc.recorded.heap⟩ ∧
      Excursion.Recovered job left (device (Board.tabs left right 2)) (pads 1) := by
  have one := launch_runs q sc device same sp run
  obtain ⟨pads,two,rec_⟩ := Excursion.adapt_runs sc device (floor sc actual edit sp) ok
  have combined := serial (Fin.castAdd Room (0 : Fin 3072)) one two
  obtain ⟨t,go,eq⟩ := relay_runs q (issued sc device pads) sc.recorded.heap arguments
    (inner b left right) (dest b left right) combined
  refine ⟨pads,t,go.mono ?_ (room_bound q),eq,rec_⟩
  simp only [overhead,Nat.add_assoc,le_refl]

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish
