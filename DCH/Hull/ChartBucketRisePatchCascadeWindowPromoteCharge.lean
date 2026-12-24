module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPromoteBegin
import Mathlib.Tactic

/-! Charge the marker writes to the same primary work budget already reserved for catalog publication. -/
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


open Slot.Primary.Grove (original)
variable {target : Archived rep j}

open Rise.Adapter.FullEdit (accountIndex)

def windowFirstCharge (j front clock : ℕ) :=
  (Epoch.Registry.rate+2169)*(j+1)+80119*front+1723+
    Buckets.Stream.cost navTime j 1 1 0+(rate keyTime navTime+21)*clock+48*(j+1)+13

private theorem combine_window {actual front work pre post fee clock before after budget N M : ℕ}
    (extra : actual≤2*front)
    (run : work+post≤pre+priceMultiple M*fee+(cascadeRate N M+21)*clock+8)
    (pay : front+(fee+(rate (cascadeRate N M) M+21)*clock+8)+after≤before+budget) :
    actual+work+(post+priceMultiple M*after)≤pre+priceMultiple M*before+priceMultiple M*budget := by
  have increase : cascadeRate N M ≤ rate (cascadeRate N M) M :=
    split_rate_bound (accountIndex N) M
  have more := Nat.mul_le_mul_right clock (Nat.add_le_add_right increase 21)
  have units : actual+(rate (cascadeRate N M) M+21)*clock+8 ≤
      priceMultiple M*(front+(rate (cascadeRate N M) M+21)*clock+8) := by
    apply le_trans _ (Nat.mul_le_mul_right _ (show 2≤priceMultiple M by
      unfold priceMultiple Rise.splitFactor Rise.moveFactor;omega))
    omega
  have paid := Nat.mul_le_mul_left (priceMultiple M) pay
  simp only [Nat.mul_add] at paid units
  omega

theorem window_insertion (N M : ℕ) (a : State hs baseHeap j) (p : Point) (big room fresh)
    (before after w : ℕ) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let clock := (batch b a.data.idx plan.journal.ret).time
    w+after≤before+priceMultiple M*supplement M b a.data.idx plan.journal.ret+(cascadeRate N M+21)*clock+8 →
    (Epoch.Registry.rate+2169)*(j+1)+80119*plan.primary+1722+1+w+weighted N M b after≤
      weighted N M a before+priceMultiple M*(insertRate hs (cascadeRate N M) M*(j+1)) := by
  intro b plan clock run
  refine combine_window (front:=(Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1591+1)
    (by omega) run ?_
  apply insertion_charge _ _ _ _ big room fresh 0 0 _
  simp only [Nat.zero_add,Nat.add_zero,clock,plan,b]
  omega

private theorem first_window_bill {x y fee n front price rate clock j pre post cost v u r z : ℕ}
    (pos : 0<z) (bound : x≤fee) (seed : u≤r+z*fee)
    (more : v≤(rate+21)*clock)
    (paid : n+y≤price*(j+1)+80119*front+1723+x+v+48*(j+1)+13)
    (limit : price*(j+1)+80075*front+1591+1+(0+fee+(rate+21)*clock+48*(j+1)+13)+post≤pre+cost*(j+1)) :
    n+(y+u+(z+1)*post)≤0+r+(z+1)*pre+(z+1)*cost*(j+1) := by
  have gap := Nat.le_mul_of_pos_left (80075*front) pos
  have one := Nat.le_mul_of_pos_left 1591 pos
  have added := Nat.mul_le_mul_left z limit
  simp only [Nat.mul_add z,Nat.mul_zero] at added
  rw [Nat.succ_mul,Nat.succ_mul,Nat.succ_mul,Nat.add_mul (z*cost),Nat.mul_assoc z cost]
  omega

theorem window_first (hs : Merger.Spec ops rep φ C) (limit : PageKeyMachine.clock=N)
    (compareTime : NavigationCompare.clock=M) (p : Point) (big : 256≤j) (room fresh) (n y : ℕ) :
    let a := startState hs j
    let b := (a.add p big room fresh).ret
    let front := (emitAdd a p big room fresh).primary
    let clock := (one b emptyIndex (.publish [] [singletonReport p])).time
    b.data.idx.tree=Buckets.First.target emptyIndex (singletonReport p) →
    n+y≤windowFirstCharge j front clock →
    n+weighted N M b (y+Rise.splitFund M j b.data.idx)≤weighted N M a (0+Rise.splitFund M j a.data.idx)+
      priceMultiple M*insertRate hs (cascadeRate N M) M*(j+1) := by
  intro a b front clock pair paid
  unfold windowFirstCharge at paid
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
  have fund : Rise.splitFund M j b.data.idx≤Rise.splitFund M j a.data.idx+Rise.splitFactor M*fee := by
    unfold fee job a
    rw [seed_journal];exact seed_reserve b p M big pair
  have faster : rate N M≤rate (cascadeRate N M) M := by
    apply le_trans _ (split_rate_bound (accountIndex N) M)
    unfold rate splitRate JournalAdapter.InPlace.multiplier JournalAdapter.InPlace.Expanded.multiplier
      Rise.Adapter.Probe.rate accountIndex Rise.ChildEdit.Ancestor.InPlacePort.rate Buckets.Seek.factor
    omega
  have more := Nat.mul_le_mul_right cost (Nat.add_le_add_right faster 21)
  have budget := insertion_charge (cascadeRate N M) M a p big room fresh 0 0
    (0+fee+(rate (cascadeRate N M) M+21)*cost+48*(j+1)+13) (Nat.add_zero _).le
  exact first_window_bill (by unfold Rise.splitFactor Rise.moveFactor;omega) enough fund more paid budget

end Mutable
end Terminal
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
