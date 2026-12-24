module

public import DCH.Hull.ChartEpochTicketLow
import Mathlib.Tactic

/-! Compare the two prices with the measured insertion of the existing symbolic epoch. The additive term is linear in the epoch exponent. -/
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

def insertionScale (u v : ℕ) := 80075+u+(v+21)
def insertionSlack (M : ℕ) := Epoch.Registry.rate+2169+
  ((2*M+27)*20+92+(6*Buckets.Write.ordinary M+58)+6)+1603

def insertionRoom (j tm : ℕ) := 7*initialSpace j tm tm

private theorem log_le (j : ℕ) : logBudget j≤j+1 := by
  have clog := Nat.clog_le_of_le_pow (b:=2) (x:=j+1) (y:=j) Nat.lt_two_pow_self
  unfold logBudget
  omega

private theorem line_math (a b j d : ℕ) (h : logBudget j≤j+1) :
    1*(a*(20*j+1)+92)+1*(b*logBudget j)+0*d+6≤(a*20+92+b+6)*(j+1) := by
  have nav := Nat.mul_le_mul_left a (show 20*j+1≤20*(j+1) by omega)
  have put := Nat.mul_le_mul_left b h
  rw [Nat.zero_mul,Nat.add_mul _ 6 (j+1),Nat.add_mul _ b (j+1),
    Nat.add_mul _ 92 (j+1),Nat.mul_assoc _ 20]
  omega

private theorem charge_line (M j : ℕ) :
    Buckets.Stream.cost M j 1 1 0 ≤
      ((2*M+27)*20+92+(6*Buckets.Write.ordinary M+58)+6)*(j+1) :=
  line_math _ _ _ _ (log_le j)

private theorem price (j front clock time scale base line : ℕ)
    (size : front+clock≤time)
    (bound : line≤base*(j+1)) (rate : ℕ) :
    rate*(j+1)+80075*front+1592+line+scale*clock+11≤
      (80075+scale)*time+(rate+base+1603)*(j+1) := by
  have mul := Nat.mul_le_mul_left scale (show clock≤time by omega)
  rw [Nat.add_mul 80075, Nat.add_mul (_+_) 1603, Nat.add_mul rate]
  omega

private theorem combine {b c d e n : ℕ} (le : n≤(80075+d)*c+e) :
    n≤(80075+(d+b))*c+e ∧ n≤(80075+b+d)*c+e := by
  have larger := Nat.mul_le_mul_right c (show 80075+d≤80075+(d+b) by omega)
  have also := Nat.mul_le_mul_right c (show 80075+d≤80075+b+d by omega)
  omega

theorem initial_bill {front clock tm j : ℕ} (size : front+clock≤tm)
    {u v M : ℕ} (first : plantRate keyTime navTime=u) (compareTime : navTime=M) :
    initialPrice j front clock+3 ≤ insertionScale u v*tm+insertionSlack M*(j+1) := by
  unfold initialPrice insertionScale insertionSlack
  rw [first,compareTime]
  have h := price j front clock tm u _ _ size (charge_line M j) (Epoch.Registry.rate+2169)
  have left := (combine (b:=v+21) h).1
  rw [←Nat.add_assoc 80075] at left
  exact (Nat.add_le_add_left (show 3≤11 by decide) _).trans left

theorem repeated_bill {front clock tm j : ℕ} (size : front+clock≤tm)
    {u v M : ℕ} (compareTime : navTime=M) :
    addPrice v j front clock+3 ≤ insertionScale u v*tm+insertionSlack M*(j+1) := by
  unfold addPrice insertionScale insertionSlack
  rw [compareTime]
  have h := price j front clock tm (v+21) _ _ size (charge_line M j) (Epoch.Registry.rate+2169)
  exact (combine (b:=u) h).2

private theorem time_cons (a : State hs baseHeap j) (idx : Buckets.Epoch) (cmd : SCall) :
    (batch a idx [cmd]).time=(one a idx cmd).time := rfl

theorem initial_clock (hs : Merger.Spec ops rep φ C) (p : Point) (big : 256≤j) (room fresh) :
    let a := startState hs j
    let b := (a.add p big room fresh).ret
    (emitAdd a p big room fresh).primary+(one b emptyIndex (.publish [] [singletonReport p])).time≤
      (a.add p big room fresh).time := by
  let a := startState hs j
  have slot : HasSlot a := Nat.lt_of_lt_of_le (show 1<2 by decide)
    (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1)
  have bound := add_clock a p big room fresh slot
  dsimp only at bound
  rw [time_cons] at bound
  exact bound

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
