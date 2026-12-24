module

public import DCH.Hull.ChartEpochTicketCleanLeaf
public import DCH.Hull.ChartEpochTicketCleanErase
public import DCH.Hull.ChartEpochTicketLogPaid
public import DCH.Hull.ChartEpochTicketLogInspect
import Mathlib.Tactic

/-! A common program for visible, leaf and hidden deletion with a physical pending-set return value. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

open Buckets.Renew.JournalAdapter (launch routed invoke invoke_runs)
open Buckets.Seek.Up.Flat.Feed (bootstrap work growth reserved)
local notation "navTime" => NavigationCompare.clock
local notation "keyTime" => PageKeyMachine.clock
variable {i : ℕ} {r : Driver.Row}

open Buckets.Seek.Up (Parent Layout)
variable {z : Parent} {tab : Layout} {cap : ℕ}

variable {B : ArchiveRows} {own rest : Rows 6}
open Buckets.First (retain recover extract)


open JoinDelete (inputsAt)
open Epoch.Group
variable {S T : Finset Point} {right : Bool} {live : p∈a.data.live}
  {scope : Option (Finset ℕ)}


open Slot.Primary.Grove (packet)
open Slot.Primary.Grove.Upward (reports prepaid)
open JoinDelete.ReplyPath (remaining)

open Slot.Primary.Grove (Archived tombstones)
open Slot.Primary.Grove.Cleanup (time space Bill)
variable {past : Archived rep j}

open Slot.Primary.Grove.Cleanup (perPath)

open Merger.Physical.BridgeCode (Atom)
open Slot.Primary.Grove.Cleanup (Log)
abbrev LogWidth := 9+(Buckets.Renew.width+105)
abbrev LogCode := Routine (LogWidth+1) 6
def inspectTime (j : ℕ) := TicketTree.issueRate*(j+1)+8*j+57

theorem inspectTime_bound : ∃ rate, ∀j,256≤j → inspectTime j≤rate*(j+1) := by
  refine ⟨TicketTree.issueRate+65,fun j _ => ?_⟩
  rw [inspectTime,Nat.add_mul]
  omega

def outputSlot : Fin (LogWidth+1) := Fin.natAdd LogWidth 0
def testSlot (i : Fin 39) : Fin (LogWidth+1) := Fin.castAdd 1 (slot (bank.saved i))
def hiddenTest : Comparison (LogWidth+1) := .equal (testSlot 9) (testSlot 3)
def leafTest : Comparison (LogWidth+1) := .equal (testSlot 2) (testSlot 8)
def respond (hidden : Bool) : Atom (LogWidth+1) 6 :=
  if hidden then .assignment (.constant 1 outputSlot) else .assignment (.clear outputSlot)
def selecting (ordinary high : LogCode) : LogCode :=
  .branch hiddenTest
    (.seq 0 (respond true).code ordinary)
    (.seq 0 (respond false).code (.branch leafTest ordinary high))
def nextBody := selecting ((cleanErase Owner.hidden).bank 1) loggedPositive
def loggedErase : LogCode := .seq 0 (bank.inspect.bank 1) nextBody

theorem response_runs (s : Work 105) (init : Word) (hidden : Bool) :
    (respond hidden).code.Runs (recordState s init)
      (recordState s (if hidden then .scalar 1 else .nil)) 1 s.size := by
  have update (w : Word) : (recordState s init).put outputSlot w=recordState s w := by
    simp only [recordState,Store.extend,Store.put]
    congr 1
    funext i
    refine Fin.addCases (m:=LogWidth) (n:=1) (fun j => ?_) (fun j => ?_) i
    · have ne : Fin.castAdd 1 j≠outputSlot := by
        intro eq
        have h := congrArg Fin.val eq
        simp [outputSlot] at h
        omega
      rw [Function.update_of_ne ne];simp
    · fin_cases j
      simp [outputSlot]
  cases hidden
  · rw [show (if false then Word.scalar 1 else .nil)=.nil from rfl,←update .nil]
    exact (Atom.sound (show (respond false).exec (recordState s init)=some
      ((recordState s init).put outputSlot .nil) from rfl)).1
  rw [show (if true then Word.scalar 1 else .nil)=.scalar 1 from rfl,←update (.scalar 1)]
  exact (Atom.sound (show (respond true).exec (recordState s init)=some
    ((recordState s init).put outputSlot (.scalar 1)) from rfl)).1

theorem reading (s : Work 105) (w : Word) (i : Fin 39) :
    (recordState s w).reg (testSlot i) = bank.check s i := by
  simp only [recordState,testSlot,Store.extend,Fin.addCases_left]
  rfl

structure ProbeResult (a : State hs baseHeap j) (p : Point) (live : p∈a.data.live)
    (s : Work 105) : Prop where
  miss : ∀w,hiddenTest.target (recordState s w)=some (decide (¬Visible a p live))
  leaf : Visible a p live → leafTest.target (recordState s .nil)=some (decide (Owner.rankZero a p live))

theorem Stamped.inspect (start : Stamped a s h c f A past) (eq : s.heap=h ∪ frame)
    (dis : h.Disjoint frame) (arg : Argument s p) (big : 256≤j) (live : p∈a.data.live) :
    ∃r,bank.inspect.Runs s r (TicketTree.issueRate*(j+1)+8*j+52) s.size ∧ r.heap=h ∪ frame ∧
      Argument r p ∧ Stamped a r h c f A past ∧ ProbeResult a p live r := by
  obtain ⟨scope,staged⟩ := start.stored
  obtain ⟨r,run,heap,arg_,held,keep,miss,leaf⟩ := staged.inspect_runs eq dis arg big live
  refine ⟨r,run,heap.trans eq,arg_,⟨⟨scope,held⟩,(protected_operands keep 1).trans start.root,
    by rw [protected_operands keep 2];exact start.index⟩,?_,?_⟩
  · intro w
    simp only [hiddenTest,Comparison.target,reading,miss]
  intro seen
  simp only [leafTest,Comparison.target,reading,leaf seen]

def selected (ordinary high : LogCode) (a : State hs baseHeap j) (p : Point) (live : p∈a.data.live) : LogCode :=
  if Visible a p live then
    if Owner.rankZero a p live then ordinary else high
  else ordinary

def actualArm (a : State hs baseHeap j) (p : Point) (live : p∈a.data.live) :=
  selected ((cleanErase Owner.hidden).bank 1) loggedPositive a p live

theorem selecting_runs (ordinary high : LogCode) {r : Work 105} {status : Word} {w : ℕ}
    (init : Word) (go : bank.inspect.Runs s r (TicketTree.issueRate*(j+1)+8*j+52) s.size)
    (result : ProbeResult a p live r)
    (run : (selected ordinary high a p live).Runs (recordState r (if Visible a p live then .nil else .scalar 1))
      (recordState t status) w (r.size+w)) :
    (Routine.seq 0 (bank.inspect.bank 1) (selecting ordinary high)).Runs (recordState s init) (recordState t status) (w+inspectTime j)
      (s.size+(w+inspectTime j)) := by
  have small := go.output_size
  have tail : (selecting ordinary high).Runs (recordState r init) (recordState t status) (w+4) (r.size+w) := by
    let plain := ordinary
    let no := Routine.seq 0 (respond true).code plain
    let yes := Routine.seq 0 (respond false).code (Routine.branch leafTest plain high)
    by_cases seen : Visible a p live
    · rw [selected,ite_eq_left seen,ite_eq_left seen] at run
      have choice := result.leaf seen
      have test := result.miss init
      rw [decide_eq_false (not_not_intro seen)] at test
      have branch := Routine.branch_runs (P:=plain) (Q:=high) choice
        (t:=recordState t status) (k:=w) (peak:=r.size+w) (by simpa [plain] using run)
      have ready := Routine.seq_runs 0 (response_runs r init false) branch
      have full_ := Routine.branch_runs (P:=no) (Q:=yes) test ready
      exact full_.mono (by omega) (by change max r.size (max r.size (max r.size (r.size+w)))≤_;omega)
    rw [selected,ite_eq_right seen,ite_eq_right seen] at run
    have test := result.miss init
    rw [decide_eq_true seen] at test
    have ready := Routine.seq_runs 0 (response_runs r init true) run
    have full_ := Routine.branch_runs (P:=no) (Q:=yes) test ready
    exact full_.mono (by omega) (by change max r.size (max r.size (r.size+w))≤_;omega)
  have full_ := Routine.seq_runs 0 (bank.inspect.bank_runs (fun _ : Fin 1 => init) go) tail
  exact full_.mono (by unfold inspectTime;omega) (by omega)

theorem dispatched {r : Work 105} {status : Word} {w : ℕ}
    (init : Word) (go : bank.inspect.Runs s r (TicketTree.issueRate*(j+1)+8*j+52) s.size)
    (result : ProbeResult a p live r)
    (run : (actualArm a p live).Runs (recordState r (if Visible a p live then .nil else .scalar 1))
      (recordState t status) w (r.size+w)) :
    loggedErase.Runs (recordState s init) (recordState t status) (w+inspectTime j)
      (s.size+(w+inspectTime j)) :=
  selecting_runs _ _ init go result run

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
