module

public import DCH.Hull.ChartBucketRisePatchCascadeLogInspect
import Mathlib.Tactic

/-! Use the visibility bits in the borrowed registers to select the ordinary or logged retirement, preserving the returned stack head. -/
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


namespace Mutable
open Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor (Endpoint)
open Buckets.Renew.JournalAdapter.InPlace (degreeLane)
open Buckets.Renew.JournalAdapter.InPlace.Unified (Available Accepts command_runs)
variable {keep : BlockImage j → Prop} {N : ℕ}
local notation "IP" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.Published
local notation "amount" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.amount
local notation "capacity" => Buckets.Seek.Up.Flat.Rise.ChildEdit.Ancestor.InPlacePort.capacity

variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}


open Slot.Primary
open Grove (Archived ArchivedForest)
open Grove.Cleanup (time space Bill)
variable {past : Archived rep j} {big : 256≤j} {live : p∈a.data.live}


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
variable {wide : WideStore 105} {tag : Word}
open Grove.Cleanup (Log perPath)

open Merger.Physical.BridgeCode (Atom)

namespace Announce
abbrev LogWidth := 9+(width+JournalAdapter.InPlace.Expanded.W 105)
abbrev LogCode := Routine (LogWidth+1) 6
def outputSlot : Fin (LogWidth+1) := Fin.natAdd LogWidth 0
def testSlot (i : Fin 39) : Fin (LogWidth+1) := Fin.castAdd 1 (mapped (slot (bank.saved i)))
def hiddenTest : Comparison (LogWidth+1) := .equal (testSlot 9) (testSlot 3)
def leafTest : Comparison (LogWidth+1) := .equal (testSlot 2) (testSlot 8)
def respond (hidden : Bool) : Atom (LogWidth+1) 6 :=
  if hidden then .assignment (.constant 1 outputSlot) else .assignment (.clear outputSlot)
def selecting (ordinary high : LogCode) : LogCode :=
  .branch hiddenTest
    (.seq 0 (respond true).code ordinary)
    (.seq 0 (respond false).code (.branch leafTest ordinary high))

theorem response_runs (s : WideStore 105) (init : Word) (hidden : Bool) :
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


theorem reading (s : WideStore 105) (w : Word) (i : Fin 39) :
    (recordState s w).reg (testSlot i) = bank.check (narrow s) i := by
  simp only [recordState,testSlot,Store.extend,Fin.addCases_left]
  rfl

theorem miss (result : ProbeResult a p live (narrow wide)) (w : Word) :
    hiddenTest.target (recordState wide w)=some (decide (¬Visible a p live)) := by
  have h := result.miss w
  simp only [Terminal.hiddenTest,hiddenTest,Comparison.target,reading,Terminal.reading] at h ⊢
  exact h

theorem leaf (result : ProbeResult a p live (narrow wide)) (seen : Visible a p live) :
    leafTest.target (recordState wide .nil)=some (decide (Owner.rankZero a p live)) := by
  have h := result.leaf seen
  simp only [Terminal.leafTest,leafTest,Comparison.target,reading,Terminal.reading] at h ⊢
  exact h

def selected (ordinary high : LogCode) (a : State hs baseHeap j) (p : Point) (live : p∈a.data.live) : LogCode :=
  if Visible a p live then
    if Owner.rankZero a p live then ordinary else high
  else ordinary


theorem selecting_runs (ordinary high : LogCode) {s r t : WideStore 105} {status : Word} {w : ℕ}
    (init : Word) (go : (RegisterMap.program probeErase mapped).Runs s r (TicketTree.issueRate*(j+1)+8*j+54) s.size)
    (result : ProbeResult a p live (narrow r))
    (run : (selected ordinary high a p live).Runs (recordState r (if Visible a p live then .nil else .scalar 1))
      (recordState t status) w (r.size+w)) :
    (Routine.seq 0 ((RegisterMap.program probeErase mapped).bank 1) (selecting ordinary high)).Runs (recordState s init) (recordState t status) (w+(inspectTime j+2))
      (s.size+(w+(inspectTime j+2))) := by
  have small := go.output_size
  have tail : (selecting ordinary high).Runs (recordState r init) (recordState t status) (w+4) (r.size+w) := by
    let plain := ordinary
    let no := Routine.seq 0 (respond true).code plain
    let yes := Routine.seq 0 (respond false).code (Routine.branch leafTest plain high)
    by_cases seen : Visible a p live
    · rw [selected,ite_eq_left seen,ite_eq_left seen] at run
      have choice := leaf result seen
      have test := miss result init
      rw [decide_eq_false (not_not_intro seen)] at test
      have branch := Routine.branch_runs (P:=plain) (Q:=high) choice
        (t:=recordState t status) (k:=w) (peak:=r.size+w) (by simpa [plain] using run)
      have ready := Routine.seq_runs 0 (response_runs r init false) branch
      have full_ := Routine.branch_runs (P:=no) (Q:=yes) test ready
      exact full_.mono (by omega) (by change max r.size (max r.size (max r.size (r.size+w)))≤_;omega)
    rw [selected,ite_eq_right seen,ite_eq_right seen] at run
    have test := miss result init
    rw [decide_eq_true seen] at test
    have ready := Routine.seq_runs 0 (response_runs r init true) run
    have full_ := Routine.branch_runs (P:=no) (Q:=yes) test ready
    exact full_.mono (by omega) (by change max r.size (max r.size (r.size+w))≤_;omega)
  have full_ := Routine.seq_runs 0 ((RegisterMap.program probeErase mapped).bank_runs (fun _ : Fin 1 => init) go) tail
  exact full_.mono (by unfold inspectTime;omega) (by omega)



def loggedErase := Routine.seq 0 ((RegisterMap.program probeErase mapped).bank 1)
  (selecting (cascadeRemove.bank 1) loggedCascade)

end Announce

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
