module

public import DCH.Hull.ChartEpochTicketPosted
public import DCH.Hull.ChartEpochTicketLowBank
import Mathlib.Tactic

/-! Combine the physical bucket potential, the tagged primary credit and the allowance for additional transfers. The resulting insertion coefficient is independent of the number of promotions. -/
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

def Rates.fullCredit (r : Rates) (a : State hs baseHeap j) (bank : ℕ) :=
  r.credit a bank+extraCredit a r.comparison

def Rates.addRate (r : Rates) (hs : Merger.Spec ops rep φ C) :=
  r.scale*Tagged.factor hs baseHeap.toVerticalHeap+Epoch.Registry.rate+2169+1600+extraRate r.comparison

private theorem combined {before after pre post x y time front clock fee add k j price scale v w : ℕ}
    (paid : w+after≤before+fee+(v+21)*clock+8)
    (step : fee+y≤x+add*j)
    (bound : front+clock≤time)
    (factor : 80075+(v+21)≤scale)
    (cost : time+post≤pre+k*(j+1)) :
    price*(j+1)+80075*front+1591+1+w+(after+scale*post+y)≤
      before+scale*pre+x+(scale*k+price+1600+add)*(j+1) := by
  have one := Nat.mul_le_mul_left (v+21) (show clock≤time by omega)
  have two := Nat.mul_le_mul_right time factor
  rw [Nat.add_mul] at two
  have mul := Nat.mul_le_mul_left scale cost
  rw [Nat.mul_add,Nat.mul_add,←Nat.mul_assoc] at mul
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_succ add]
  omega

theorem Rates.insertion (r : Rates) (a : State hs baseHeap j) (p : Point) (big room fresh)
    (before after w : ℕ) :
    let b := (a.add p big room fresh).ret
    let plan := emitAdd a p big room fresh
    let clock := (batch b a.data.idx plan.journal.ret).time
    w+after≤before+supplement navTime b a.data.idx plan.journal.ret+(r.later+21)*clock+8 →
    (Epoch.Registry.rate+2169)*(j+1)+80075*plan.primary+1591+1+w+r.fullCredit b after≤
      r.fullCredit a before+r.addRate hs*(j+1) := by
  intro b plan clock paid
  have size := (add_exact a p big room fresh).price
  change plan.front+clock+1≤(a.add p big room fresh).time at size
  have bounded : plan.primary+clock≤(a.add p big room fresh).time := by
    unfold Plan.front at size
    omega
  rw [r.compare_eq] at paid
  unfold fullCredit credit addRate
  rw [Nat.add_assoc _ Epoch.Registry.rate 2169]
  exact combined paid (extraCredit.add a r.comparison p big room fresh) bounded
    (by unfold scale insertionScale;omega)
    (a.add_ok p big room fresh base_mono).2.2

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
