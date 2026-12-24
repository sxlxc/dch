module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenInputs
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MarginPins
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardRun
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


variable {r : Frame (3+N)} (q : Routed r y events div initial final s a elapsed work)
  (sc : Margin.Scope job) (device : Fin DeviceWidth → Word) (pads : Fin 3072 → Word)
  (ctx : Context q) (left right : Bool)

def bookArgs (i : Fin 80) : Source (Space Width) :=
  if h : 8 ≤ i.val ∧ i.val < 56 then
    .copy (portIx (Board.journal ⟨i.val-8,by omega⟩)) else .nil

def serviceArgs (left right : Bool) (i : Fin 4096) : Source (Space Width) :=
  if i = 3074 then .copy (origin Width (argIx 31)) else
  if ok : 3075 ≤ i.val ∧ i.val < 3081 then
    .copy (portIx (Board.tabs left right ⟨i.val - 3075,by omega⟩)) else noteSource Width i

theorem book_eq :
    Dock.data bookArgs (liveWords q sc device pads) = Margin.payload (device ∘ Board.journal) := by
  funext i
  unfold Dock.data bookArgs Margin.payload
  split
  · exact port_eq q sc device pads _
  rfl

theorem service_eq :
    Dock.data (serviceArgs left right) (liveWords q sc device pads) =
      pinNotes q (device ∘ Board.tabs left right) := by
  funext i
  unfold Dock.data serviceArgs pinNotes
  split
  · exact (earlier q (issued sc device pads) _).trans q.rootReg
  split
  · exact port_eq q sc device pads _
  exact noteSource_eq q (issued sc device pads) _

def overlay {n m k : ℕ} (e : Fin n ↪ Fin m) (a : Fin m → Source k)
    (b : Fin n → Source k) (i : Fin m) : Source k :=
  if h : ∃ j, e j = i then b h.choose else a i

theorem overlay_eq {n m k : ℕ} (e : Fin n ↪ Fin m) (a : Fin m → Source k)
    (b : Fin n → Source k) (v : Fin k → Word) :
    Dock.data (overlay e a b) v = RegisterMap.words e (Dock.data a v) (Dock.data b v) := by
  funext i
  unfold Dock.data overlay RegisterMap.words
  split <;> rfl

def policies (left right : Bool) :=
  overlay Repair.serviceSlot (overlay Repair.sweepSlot (policy Width) bookArgs)
    (serviceArgs left right)

theorem policies_eq (book : ctx.book = device ∘ Board.journal) :
    Dock.data (policies left right) (liveWords q sc device pads) =
      withPins q (device ∘ Board.tabs left right) ctx := by
  rw [policies,overlay_eq,overlay_eq,service_eq,book_eq,withPins,Context.registers,book]
  unfold liveWords
  rw [policy_eq]

end Block.Opened

end DCH.Unified.Merger.PhysMergerFinal.Finish
