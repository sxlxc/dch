module

public import DCH.Hull.ChartEpochTicketCleanTrace
import Mathlib.Tactic

/-! Charge each insertion and deletion on a single trace of the marked chart programs. -/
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

open Slot.Primary.Grove (original Archived Postponed tombstones)
open Slot.Primary.Grove.Cleanup (perPath)
open Parametric.Outer Kinetic.Tournament
open LowHistory (Request issued)
namespace DeferredEdits
variable {past : Archived rep j} {R : Finset Point} {xs : List Request}


open Mixed.Forest (Fits unitPrice)

def deleted (S R : Finset Point) : List Request → Finset Point
  | [] => R
  | (false,p)::rs => deleted (Insert.insert p S) R rs
  | (true,p)::rs => deleted (S.erase p) (suspended (S.erase p) (Insert.insert p R)) rs

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem execute (rates : Rates) (big : 256≤j)
    (old : StampedChart hs j s frame past a cap fee)
    (inside : Within a past R) (ok : Allowed j a.data.live R a.data.count xs) :
    ∃t w,∃ b : State hs baseHeap j,∃m q future,
      Trace s t w (s.size+w) xs ∧ StampedChart hs j t frame future b m q ∧
      b.data.live=LowHistory.result a.data.live xs ∧ b.data.count=issued a.data.count xs ∧
      Within b future (deleted a.data.live R xs) ∧
      w+rates.cleanCredit b q (2*rankBudget j) future≤
        rates.cleanCredit a fee (2*rankBudget j) past+unitPrice rates hs j*xs.length := by
  induction xs generalizing s a cap fee past R with
  | nil => exact ⟨s,0,a,_,_,past,⟨rfl,rfl,le_rfl⟩,old,rfl,rfl,inside,by simp⟩
  | cons x xs ih =>
    obtain ⟨d,p⟩ := x
    cases d with
    | false =>
      obtain ⟨fresh,room,few,seen,tail⟩ := ok
      obtain ⟨u,m,n,q,arch,step,next,sub,paid⟩ :=
        insert_paid rates big old inside p fresh room few seen
      have right := a.add_ok p big room fresh base_mono
      obtain ⟨t,w,b,m',q',future,loop,done,set_,cnt,current,cost⟩ :=
        ih next sub (by rw [right.2.1,right.1];exact tail)
      rw [right.2.1] at set_ current
      rw [right.1] at cnt
      refine ⟨t,n+w,b,m',q',future,loop.prepend step,done,set_,cnt,current,?_⟩
      rw [List.length_cons,Nat.mul_succ]
      omega
    | true =>
      obtain ⟨live,⟨i,small,lim⟩,tail⟩ := ok
      have few := (Balance.width a big p live small).trans_lt lim
      have max_ := (Balance.weight_width a big p live small).trans lim.le
      obtain ⟨u,m,n,q,nextPast,step,next,sub,paid⟩ := (old.argument p).erase_paid rates big
        (next_argument s p) live few max_
      have right := a.erase_ok p big live base_mono
      obtain ⟨t,w,b,m',q',future,loop,done,set_,cnt,current,cost⟩ :=
        ih next ((inside.remove big live sub).shrink (chart_projection next)) (by rw [right.2.1,right.1];exact tail)
      rw [right.2.1] at set_ current
      rw [right.1] at cnt
      refine ⟨t,n+w,b,m',q',future,loop.prepend step,done,set_,cnt,current,?_⟩
      rw [List.length_cons,Nat.mul_succ]
      have bound := clean_price rates hs big
      omega

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
