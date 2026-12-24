module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutUndoBatch
import Mathlib.Tactic

/-! Read the old queue before opening and hold its shortcut routes, omitting the obsolete cut during writeback. -/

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

open CrossingWire (Item WireStore wireArgs wireCrossingsRoutine)
variable {wire : WireStore} {post boxes : Heap} {ps : List Item} {jobs : List Job}

open Retiring
variable {low_ : Choice job false} {high_ : Choice job true} {g : Heap}
  {u' : Store (16+16) 10}

open TieBookWrapper (Row)
variable {i : ℕ} {v : Loc} {d : Bool} {tab : IncidentTable}
  {x : Data} {cs : List Cut} {r : Row} {k : Heap} {idx : IncidentRec}

open GuardWindow
open LocalSearch (Clipped Fence)
open CrossingWire (restrictRows restrictRows_lookup QueueRows)
open SymbolicBridgeSearch (SymSepRow TaggedPointRow)
variable {finalHeap phy : Heap} {e : Event} {ys : List Event}

open ArchivePath (Walk)
open BackPrep (FreshSites siteLinkHeap)
open CrossingWire (sideSites)
variable {first : First a target elapsed τ} {sta change : List SiteData}
  {l r' : DisjointCoreBack.Segment}
  {west : low_.Input} {east : high_.Input} {lane : Fin 16 → Word}

open BackChain (Preparation)
open RenewPrep (laneTail)
variable {w : FreshSites l} {e' : FreshSites r'}

variable {plan : Plan} {win : Hull.Window} {qs : List GuardWindow.Queue.Ticket} {rs : List SearchResult}

open SpineFront ArchivePath TaggedLane CutList Extract Crossing Sweep
namespace CutUndo

variable {base old owned beforeHeap ext dst : Heap} {us : List Loc}
  {z : Loc} {lo hi : Loc} {rows : List (Bool × SiteData)} {ls rg : List ℕ}
  {mk : Anchors} {s₀ : SpineFront.Machine} {ws : Port → Word}

open FingerTree24Mut (Step)

variable {c : Cut} {m n : Store 80 10} {id : Fin 24}

variable {is : List (Fin 24)} {zs : List SiteData} {z' : SiteData} {reg : Regs}

def feed (r : Fin ((140+R_win)+124) → Word) (j : Reg) : Word :=
  match j.val with
  | 1 => r (SpineFront.arg 1)
  | 2 => r (SpineFront.arg 126)
  | 3 => r (SpineFront.arg 131)
  | 4 => r (SpineFront.arg 132)
  | 5 => r (SpineFront.arg 133)
  | 6 => r (SpineFront.arg 119)
  | _ => .nil

def inputs (job : Work root I J K G u b flip p xs h f src out) := feed job.t.reg

def decideBy : Step 80 10 :=
  .ifEq 4 3 (.clear 7) (.ifEq 4 5 (.clear 7) (.ifEq 6 2 (.clear 7) (.copy 4 7)))

def sample : Step 80 10 := .seq (.const 1 2) decideBy

theorem decideBy_exec (m : Scratch) :
    decideBy.exec (m.put 2 (.scalar 1)) =
    some ((m.put 2 (.scalar 1)).put 7 (gate (m.reg 3) (m.reg 4) (m.reg 5) (m.reg 6))) := by
  simp +decide [decideBy,Step.exec,gate,Store.put]
  split_ifs <;> rfl

def frame (job : Work root I J K G u b flip p xs h f src out) : Scratch :=
  ⟨inputs job,job.t.heap⟩

theorem sample_exec (actual : Start.Built job) :
    ∃ m, sample.exec (frame job) = some m ∧ m.heap = job.t.heap ∧ m.reg 0 = .nil ∧
      m.reg 1 = front (ids job.rows) ∧ m.reg 7 = skip job := by
  obtain ⟨left,mid,right⟩ := candidates actual
  refine ⟨((frame job).put 2 (.scalar 1)).put 7 (skip job),?_,rfl,rfl,job.post.head,rfl⟩
  rw [sample,Step.exec,Step.exec,Option.bind_some,decideBy_exec]
  have eq : gate ((frame job).reg 3) ((frame job).reg 4) ((frame job).reg 5) ((frame job).reg 6) =
      skip job := by
    change gate (job.t.reg (SpineFront.arg 131)) (job.t.reg (SpineFront.arg 132))
      (job.t.reg (SpineFront.arg 133)) (job.t.reg (SpineFront.arg 119)) = _
    rw [left,mid,right,report actual];rfl
  rw [eq]

structure Saved (job : Work root I J K G u b flip p xs h f src out) (reg : Regs) : Prop where
  nil : reg 0 = .nil
  gate : reg 7 = skip job
  test : ∀ {d : Bool} {c : Cut}, c ∈ job.x.cuts d → (skip job ≠ .ptr c.addr ↔ c ∈ surviving job d)
  data : Taken reg (List.finRange 24) (job.rows.map Prod.snd)

def capture := Routine.seq 0 (sample.toRoutine 0) (collect (List.finRange 24))
def captureCost := 800

theorem capture_runs (actual : Start.Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (old : SpineFront.HistoricalTips job.x I K b) :
    ∃ t, capture.Runs ⟨inputs job,job.t.heap⟩ t captureCost job.t.size ∧ t.heap = job.t.heap ∧
      Saved job t.reg := by
  obtain ⟨m,ev,hp,nil,head,saved⟩ := sample_exec actual
  have ok : Ready m.heap (job.rows.map Prod.snd) := by
    rw [hp]
    refine ⟨job.post.queue,?_⟩
    intro z mz high l ml
    have bd : (z.endAt high).stored job.x job.t.heap := by
      cases high
      · exact (job.post.closed _ mz).lo
      exact (job.post.closed _ mz).hi
    exact (bd.2.2 l ml).2.2.1
  have len : (job.rows.map Prod.snd).length ≤ (List.finRange 24).length := by
    simpa using job.post.small.2
  obtain ⟨t,run,same,kept,data⟩ := collect_runs ok nil head len (List.nodup_finRange _)
  refine ⟨_,(Routine.seq_runs 0 (Step.sound _ 0 ev).1 run).mono ?_ ?_,same.trans hp,
    (kept.small _ (by decide) (by decide)).trans nil,(kept.small _ (by decide) (by decide)).trans saved,
    fun {_ _} mc => bypass actual edit old mc,data⟩
  · simp [captureCost,sample,decideBy,Step.cost]
  change max job.t.size m.size ≤ job.t.size
  simp [Store.size,hp]

end CutUndo

end DCH.Unified.Merger.PhysMergerFinal.Finish
