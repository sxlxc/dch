module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenLaunchRun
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


open RegisterMap (gather store)
open WireToBack (WireToBackWidth postTwoPhaseStore)
open BackChain (BackChainWidth)

variable {M : ℕ} {r : Frame (A M)} (q : Routed r y events div initial final s a elapsed work)
  (v : Fin M → Word) (g : Heap)
  (args : Fin M → Source (WindowSize+8)) (c : Routine M 10)
  (back : Fin BackChainWidth → Source (Space M))

def upload (back : Fin BackChainWidth → Source (Space M)) :=
  append back (firstArg M 24 0)

def relay (args : Fin M → Source (WindowSize+8)) (c : Routine M 10)
    (back : Fin BackChainWidth → Source (Space M)) : Routine (W M) 10 :=
  let i := bundle (extraSpace M) nilIx
  let read := Dock.load _ _ (members_off M) fromRim args c
  let send := transfer _ _ (hold_off M) _ (send_off M) (origin M nilIx) blankIx (upload back)
  .seq i (form M) (.seq i read send)

def charge (args : Fin M → Source (WindowSize+8)) (back : Fin BackChainWidth → Source (Space M)) :=
  formCost + 1 + (Dock.cost fromRim args + 1 + 1 +
    transferCost (origin M nilIx) blankIx (upload back))

def loaded :=
  store (members M) (derived q).reg ⟨v,g⟩

theorem live : (loaded q v g).reg ∘ supplying M = signals q v := signals_eq q v

private theorem empty_wire (reg : Fin (Space M) → Word) :
    Dock.data (upload back) reg blankIx = .nil := by
  rw [upload,append_eq]
  refine (Banks.right_reg (Dock.data back reg) (Dock.data (firstArg M 24 0) reg) ∅ 8).trans ?_
  rfl

private theorem store_size {m n : ℕ} (e : Fin m ↪ Fin n) (x : Fin n → Word)
    (y : Fin m → Word) (s : Store n 10) : (store e x ⟨y,s.heap⟩).size = s.size := rfl

theorem relay_runs {n peak : ℕ}
    (ev : c.Runs ⟨Dock.data args (callers q),q.output.heap⟩ ⟨v,g⟩ n peak) :
    ∃ t, (relay args c back).Runs q.output t (n + charge args back) peak ∧
      bank t = ⟨Dock.data (upload back) (signals q v),g⟩ := by
  have cap : q.output.size ≤ peak := ev.input_size
  have stop : g.keys.card ≤ peak := ev.output_size
  have nil : (derived q).reg (reading M fromRim) = .nil := by
    refine (congrFun (reading_eq q) _).trans ?_
    exact (Banks.left_reg q.packet (edges job) ∅ nilIx).trans q.nil_
  have read := Dock.load_runs _ _ (members_off M) fromRim args (s:=derived q) nil
    (c:=c) (t:=⟨v,g⟩) (time:=n) (peak:=peak) (by rw [reading_eq]; exact ev)
  have off : (loaded q v g).reg (supplying M (origin M nilIx)) = .nil :=
    (congrFun (live q v g) _).trans ((earlier q v _).trans q.nil_)
  obtain ⟨t,run,eq⟩ := transfer_runs _ _ (hold_off M) _ (send_off M) (origin M nilIx)
    blankIx (upload back) (loaded q v g) off (empty_wire ..)
  rw [live] at eq
  let i := bundle (extraSpace M) nilIx
  have go := Routine.seq_runs i (form_runs q) (Routine.seq_runs i read run)
  refine ⟨t,go.mono ?_ ?_,eq⟩
  · unfold charge
    omega
  apply max_le
  · exact q.size ▸ cap
  have first : (derived q).size = q.output.size := store_size (rims M) q.output.reg (edges job) q.output
  have last : (loaded q v g).size = g.keys.card := rfl
  rw [first,last]
  exact max_le (max_le cap le_rfl) stop

private theorem join {n m : ℕ} (a : Fin n → Word) (b : Fin m → Word) (k : Heap) :
    Store.mk (storeReg a b) k = Banks.store a b k := rfl

theorem upload_eq {base : Heap}
    (eq : g = div ∪ (CrossingWire.eventHeap (emitted events) ∪ base)) :
    (⟨Dock.data (upload back) (signals q v),g⟩ : Store WireToBackWidth 10) =
      postTwoPhaseStore (emitted events) div base (Dock.data back (signals q v)) := by
  rw [upload,append_eq,one_word,eq,join,postTwoPhaseStore]
  unfold CrossingWire.wireArgs
  rfl

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish
