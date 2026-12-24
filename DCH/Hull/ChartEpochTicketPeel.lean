module

public import DCH.Hull.ChartEpochTicketRecovered
public import DCH.Hull.ChartSlotGroveBottomMass
import Mathlib.Tactic

/-! One visible deletion after promotion, including the last point. The old chart and its residual credit are the inputs to the call. -/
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

open LowHistory (Request Runs result issued)
open Parametric.Outer Kinetic.Tournament
namespace Mixed

def eraseAllowance (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  rates.eraseBudget hs j+58744*(degree j*(degree j+1))

private theorem chain_limit (X : Finset Point) : (UpperChain X).length≤X.card := by
  simp only [UpperChain,List.length_mergeSort,Finset.length_toList]
  exact Finset.card_le_card fun _ h => upperVertices_subset _ (mem_vertexFinset.mp h)


/-- Upper bound using the lines of the affected slot and the depth bound
from the leaf count. No other slot is visited by the repair. -/
def highBudget (rates : Rates) (hs : Merger.Spec ops rep φ C) (j n h : ℕ) :=
  rates.eraseBudget hs j+58744*(n*(h+1))

set_option maxRecDepth 4096 in
theorem erase_high (rates : Rates) (big : 256≤j) {cap fee n height : ℕ}
    (old : RootedChart hs j s frame (forest a) a cap fee)
    (arg : Argument s p) (seen : Visible a p live) (high : ¬Owner.rankZero a p live)
    (few : (Owner.removedLines a p live).card<2*rankBudget j)
    (limit : (Owner.removedLines a p live).card≤n)
    (depth : Nat.log 2 a.data.count≤height) :
    let b := (a.erase p big live).ret
    ∃t m w q,eraseTree.Runs s t w (s.size+w) ∧
      RootedChart hs j t frame (forest b) b m q ∧
      w+rates.fullCredit b q+13922*(Slot.Primary.Grove.packet (Owner.removedLines a p live) p).length≤
        rates.fullCredit a fee+highBudget rates hs j n height := by
  have small : Owner.Solo.Short a p live := (chain_limit _).trans_lt few
  have bound : (Owner.Solo.changed a p big live).length<2*rankBudget j := by
    rw [Owner.Solo.after_chain]
    exact (chain_limit _).trans_lt ((Finset.card_le_card (Finset.erase_subset _ _)).trans_lt few)
  obtain ⟨h,c,f,A,heap,dis,mark,pair,same⟩ := marked_full old live
  have many : Deep a p live := .inr ⟨high,Owner.rank_positive a p live high⟩
  obtain ⟨t,m,w,q,ys,call,_,ready,_,len,sub,bill⟩ :=
    mark.erase_tree rates heap dis big arg seen many small bound pair
  have amount := (Slot.Primary.Grove.Upward.bounded ((Nat.le_log_of_pow_le (by decide) len).trans depth) sub).1
  have extra := amount.trans (Nat.mul_le_mul_left 58744 (Nat.mul_le_mul_right _ limit))
  refine ⟨t,m,w,q,call.peak_by_time,ready,?_⟩
  rw [same,highBudget]
  omega

set_option maxRecDepth 4096 in
theorem peel_one (rates : Rates) (big : 256≤j)
    (few : degree j<2*rankBudget j) {cap fee : ℕ}
    (old : RootedChart hs j s frame (forest a) a cap fee)
    (count : a.data.count=degree j) (limit : a.data.live.card≤degree j)
    (seen : p∈UpperChain a.data.live) (live : p∈a.data.live) :
    let b := (a.erase p big live).ret
    ∃t m n q,eraseTree.Runs (nextRequest s p) t n (s.size+n) ∧
      RootedChart hs j t frame (forest b) b m q ∧
      n+rates.fullCredit b q+13922*(Slot.Primary.Grove.packet a.data.live p).length≤
        rates.fullCredit a fee+eraseAllowance rates hs j := by
  have eq := promoted_lines a big count p live
  have seen' : Visible a p live := by
    change p∈UpperChain (Owner.removedLines a p live)
    rw [eq];exact seen
  have high : ¬Owner.rankZero a p live := by
    simp [Owner.rankZero,promoted_rank a big count p live]
  have size : (Owner.removedLines a p live).card≤degree j := eq.symm ▸ limit
  have result := erase_high rates big (old.argument p) (next_argument s p)
    seen' high (size.trans_lt few) size ((Nat.log_le_self _ _).trans count.le)
  rw [eq] at result
  exact result

end Mixed

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
