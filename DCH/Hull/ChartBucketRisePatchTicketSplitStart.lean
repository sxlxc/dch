module

public import DCH.Hull.ChartBucketRisePatchTicketSplitRemove
import Mathlib.Tactic

/-! Choose cold creation or warm insertion from the actual root lane and use one common credit schedule. -/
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


local notation "WideStore" => JournalAdapter.InPlace.Expanded.Wide
open Perturb Filter
open Buckets.Seek.Up.Flat.Rise.Adapter.Probe (accepts)
local notation "PP" => Buckets.Seek.Up.Flat.Rise.Adapter.Probe.Published
local notation "ProbeClock" => Buckets.Seek.Up.Flat.Rise.clock
local notation "ProbePast" => Buckets.Seek.Up.Flat.Rise.past
local notation "narrow" => JournalAdapter.InPlace.Expanded.project
variable {wide next_ : WideStore 105}

open JournalAdapter.InPlace.Expanded (callerLane loaded public_port port_unchanged degree_unchanged caller)
local notation "newRate" => JournalAdapter.InPlace.Expanded.multiplier
variable {b : State hs baseHeap j} {src_ after oldFrame : Rows 6}
  {more : BlockImage j → Prop}

open Slot.Primary
open Grove (Archived ArchivedForest original)
open Grove.Historical (Fresh)
open Grove.Cleanup (perPath time space Bill)
variable {past target : Archived rep j} {big : 256≤j} {live : p∈a.data.live}
local notation "mapped" => JournalAdapter.InPlace.Expanded.regs 105
local notation "lift_runs" => JournalAdapter.InPlace.Expanded.bank_runs


def splitCreate := RegisterMap.program createMarked mapped
def splitCheck : Comparison (9+(width+JournalAdapter.InPlace.Expanded.W 105)) :=
  .equal (mapped (Epoch.slot (operand 105 1))) (mapped (port 0))
def splitZero (u : WideStore 105) := u.put (port 0) .nil
def splitInsert := Routine.seq (port 0) ((Assignment.clear (port 0)).routine 6)
  (Routine.branch splitCheck splitCreate splitAppend)

theorem narrow_zero (wide : WideStore 105) : narrow (splitZero wide)=zero (narrow wide) :=
  JournalAdapter.InPlace.Expanded.put_port ..

private theorem mapped_test {U V : ℕ} (ι : Fin U ↪ Fin V) (s : PointerMachine.Store V 6)
    (i j : Fin U) :
    (Comparison.equal (ι i) (ι j)).target s=(Comparison.equal i j).target (RegisterMap.gather ι s) :=
  rfl

theorem split_choose {value : Bool} (test : checkRoot.target (zero (narrow wide))=some value)
    (exec : (if value then splitCreate else splitAppend).Runs (splitZero wide) next_ n cap) :
    splitInsert.Runs wide next_ (n+3) (wide.size+(n+3)) := by
  have clear : ((Assignment.clear (port 0)).routine 6).Runs wide (splitZero wide) 1 wide.size :=
    Assignment.runs (a:=.clear (port 0)) (s:=wide) rfl
  rw [←narrow_zero] at test
  have actual : splitCheck.target (splitZero wide)=some value := by
    rw [splitCheck,mapped_test]
    exact test
  have run := Routine.branch_runs (P:=splitCreate) (Q:=splitAppend) actual exec
  have bound : wide.size≤cap := exec.input_size
  exact ((Routine.seq_runs (port 0) clear run).mono
    (by omega : 1+1+(n+1)≤n+3) (max_le bound (max_le bound le_rfl))).peak_by_time

theorem first_reserve (hs : Merger.Spec ops rep φ C) (M j : ℕ) (idx : Buckets.Epoch) :
    reserveSplit M j idx≤reserveSplit M j (startState hs j).data.idx := by
  have h : Shallow (startState hs j).data.idx := by
    intro n t ptr
    change Sentinels.Symbolic.Root.empty=.live _ _ at ptr
    contradiction
  simp only [reserveSplit,ite_eq_left h]
  split <;> omega

private theorem first_step {x y fee n front price rate clock j pre post extra cost v : ℕ}
    (bound : x≤fee)
    (more : v≤(rate+21)*clock)
    (paid : n+y≤price*(j+1)+80075*front+1592+x+v+48*(j+1)+13)
    (limit : price*(j+1)+80075*front+1591+1+(0+fee+(rate+21)*clock+48*(j+1)+13)+(0+post+extra)≤pre+cost) :
    n+(y+post+extra)≤pre+cost := by omega

theorem split_first_credit (hs : Merger.Spec ops rep φ C) (limit : PageKeyMachine.clock=N)
    (compareTime : NavigationCompare.clock=M) (p : Point) (big : 256≤j) (room fresh) (n y : ℕ) :
    let a := startState hs j
    let b := (a.add p big room fresh).ret
    let front := (emitAdd a p big room fresh).primary
    let clock := (one b emptyIndex (.publish [] [singletonReport p])).time
    n+y≤firstCharge j front clock →
    n+credit (splitRate N M) M b y≤credit (splitRate N M) M a 0+
      insertRate hs (splitRate N M) M*(j+1) := by
  intro a b front clock paid
  unfold firstCharge at paid
  rw [limit,compareTime] at paid
  let job := emitAdd a p big room fresh
  let cost := (batch b a.data.idx job.journal.ret).time
  let fee := supplement M b a.data.idx job.journal.ret
  have enough : Buckets.Stream.cost M j 1 1 0≤fee := by
    unfold fee job a
    rw [seed_journal];exact first_supplement b p M
  have clock_eq : clock=cost := by
    unfold cost job a
    rw [seed_journal]
    exact (singletonFinal b (.publish [] [singletonReport p])).2.symm
  rw [clock_eq] at paid
  have more := Nat.mul_le_mul_right cost (Nat.add_le_add_right (early_rate_bound N M) 21)
  have budget := insertion_charge (splitRate N M) M a p big room fresh 0 0
    (0+fee+(rate (splitRate N M) M+21)*cost+48*(j+1)+13) (Nat.add_zero _).le
  unfold credit at budget ⊢
  exact first_step enough more paid budget

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
