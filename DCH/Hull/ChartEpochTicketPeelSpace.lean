module

public import DCH.Hull.ChartEpochTicketPeeling
import Mathlib.Tactic

/-! Reuse the actual heap of the promoting insertion for every subsequent visible deletion. -/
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

def combined (rates : Rates) (hs : Merger.Spec ops rep φ C) (j n : ℕ) :=
  rates.insertBudget hs*(degree j*(j+1))+eraseAllowance rates hs j*n

def Replay (hs : Merger.Spec ops rep φ C) (j : ℕ) (s : Work 105)
    (ps ds : List Point) (peak : ℕ) :=
  ∃t w u v,∃b : State hs baseHeap j,∃m q,
    Runs s t w peak (insertions ps) ∧ Deletions t u v peak ds ∧
    RootedChart hs j u s.heap (forest b) b m q ∧
    b.data.live=ps.toFinset \ ds.toFinset ∧ b.data.count=degree j ∧
    w+v+measured.fullCredit b q+13922*replyVolume ps.toFinset ds≤
      measured.credit (startState hs j) 0+combined measured hs j ds.length

set_option maxRecDepth 4096 in
theorem burst_peel (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (few : degree j<2*rankBudget j) (old : Cold s j) (ps : List Point)
    (distinct : ps.Nodup) (len : ps.length=degree j)
    (ds : List Point) (seen : VisibleOrder ps.toFinset ds) :
    Replay hs j s ps ds (initialRate measured hs*(4*j^4)+combined measured hs j ds.length+
      s.heap.keys.card) := by
  obtain ⟨t,w,a,m,q,run,root,set_,count,paid⟩ :=
    forest_burst hs big old ps distinct (len ▸ few)
  rw [price_list,len] at paid
  have limit : a.data.live.card≤degree j := by
    rw [set_,List.toFinset_card_of_nodup distinct,len]
  obtain ⟨u,v,b,m',q',tail,next,result,num,bill⟩ :=
    peel measured big few root (count.trans len) limit ds (by rw [set_];exact seen)
  rw [set_] at result bill
  have total : w+v+measured.fullCredit b q'+13922*replyVolume ps.toFinset ds≤
      measured.credit (startState hs j) 0+combined measured hs j ds.length := by
    unfold combined
    omega
  have space := actual_work measured hs b big ((Nat.le_add_right _ _).trans total)
  have output := output_size run
  change w+v≤_ at space
  refine ⟨t,w,u,v,b,m',q',run.enlarge ?_,tail.enlarge ?_,next,result,num,total⟩ <;>
    change _≤_+s.size <;> omega

end Mixed

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
