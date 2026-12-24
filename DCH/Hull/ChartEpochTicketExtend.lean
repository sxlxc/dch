module

public import DCH.Hull.ChartEpochTicketShortCall
public import DCH.Hull.ChartEpochTicketLowEdit
import Mathlib.Tactic

/-! Cold and nonempty calls use the same fixed insertion program even across a carry. Historical count is constrained only by the epoch capacity. -/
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

def Rates.insertBudget (r : Rates) (hs : Merger.Spec ops rep φ C) :=
  r.scale*Tagged.factor hs baseHeap.toVerticalHeap+insertionSlack r.comparison+
    extraRate r.comparison+(r.addRate hs+3)

theorem first_pay {w before after old new bill k v l j : ℕ}
    (paid : w+after≤before+k*(j+1)) (plus : bill+new≤old+v*j) :
    w+(after+new)≤before+old+(k+v+l)*(j+1) := by
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_succ v]
  omega

theorem next_pay {w before after k l j : ℕ}
    (paid : w+after≤before+k*(j+1)) :
    w+3+after≤before+(l+(k+3))*(j+1) := by
  rw [Nat.add_mul,Nat.add_mul k]
  omega

set_option maxRecDepth 4096 in
theorem Low.expand (old : Low hs j s frame a cap fee) (rates : Rates) (p : Point)
    (big : 256≤j) (room : a.data.count+1≤2^(j+1)) (fresh : p∉a.data.live)
    (arg : Argument s p) (few : a.data.live.card+1<2*rankBudget j) :
    let b := (a.add p big room fresh).ret
    ∃t m w q space,add.Runs s t w (space+frame.keys.card) ∧ Low hs j t frame b m q ∧
      w+rates.fullCredit b q≤rates.fullCredit a fee+rates.insertBudget hs*(j+1) := by
  cases old with
  | initial cold eq =>
    let init := startState hs j
    have small : init.data.count+1<degree j := Nat.lt_of_lt_of_le (show 1<2 by decide)
      (Nat.pow_le_pow_right (by decide : 0<2) (epoch_scales big).1)
    obtain ⟨_,t,m,w,q,run,next,_,_,paid⟩ :=
      (Low.initial (hs:=hs) cold eq).insert_paid rates (single_start hs j) p big fresh arg small
    have plus := extraCredit.add init rates.comparison p big room fresh
    exact ⟨t,m,w,q,_,run,next,first_pay paid plus⟩
  | live eq dis active paired =>
    obtain ⟨t,k,d,g,n,B,run,heap,sep,next,pair,_,_,_,paid⟩ :=
      active.zeroed.add_short rates eq dis p big room fresh (zero_arg arg) paired few
    have full := add_branch (active.check paired) run
    exact ⟨t,_,_,_,_,full,.live heap sep next pair,next_pay paid⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
