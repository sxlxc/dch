module

public import DCH.Hull.ChartBucketRisePatchTicketAdd
import Mathlib.Tactic

/-! The initial publication and later ones use the same potential and insertion budget. The first command pays explicitly for initialization from the header. -/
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


theorem first_supplement (a : State hs baseHeap j) (p : Point) (M : ℕ) :
    Buckets.Stream.cost M j 1 1 0≤supplement M a emptyIndex [.publish [] [singletonReport p]] := by
  rw [supplement,invoice,item,invoice,Nat.add_zero]
  generalize eq : (bookConfig a.book j)=c
  have level : c.exponent=j := by rw [←eq];rfl
  unfold allowance
  dsimp only
  rw [level]
  generalize (Buckets.Batch.failures ..).length=n
  have monotone (n : ℕ) : Buckets.Stream.cost M j 1 1 0≤Buckets.Stream.cost M j 1 1 n := by
    unfold Buckets.Stream.cost
    rw [Nat.zero_mul];omega
  exact monotone _

private theorem first_adjust {x y fee n front price rate clock j : ℕ}
    (bound : x≤fee)
    (paid : n+y≤price*(j+1)+80075*front+1592+x+(rate+21)*clock+48*(j+1)+13) :
    n+y≤price*(j+1)+80075*front+1591+1+(0+fee+(rate+21)*clock+48*(j+1)+13) := by omega

private theorem rebracket {n y cost b a : ℕ} (bound : n+y≤cost) :
    n+(y+b+a)≤cost+(0+b+a) := by omega

theorem first_credit (hs : Merger.Spec ops rep φ C) (limit : PageKeyMachine.clock=N)
    (compareTime : NavigationCompare.clock=M) (p : Point) (big : 256≤j) (room fresh) (n y : ℕ) :
    let a := startState hs j
    let b := (a.add p big room fresh).ret
    let front := (emitAdd a p big room fresh).primary
    let clock := (one b emptyIndex (.publish [] [singletonReport p])).time
    n+y≤firstCharge j front clock →
    n+credit N M b y≤credit N M a 0+insertRate hs N M*(j+1) := by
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
  have bound := first_adjust enough paid
  have budget := insertion_charge N M a p big room fresh 0 0
    (0+fee+(rate N M+21)*cost+48*(j+1)+13) (Nat.add_zero _).le
  apply le_trans _ budget
  unfold credit
  exact rebracket bound

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
