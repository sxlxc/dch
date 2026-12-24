module

public import DCH.Hull.ChartEpochTicketCleanStep
import Mathlib.Tactic

/-! Interleave vertical and contact queries while the same heap may retain deleted points. -/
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


open Mixed.Forest (unitPrice)
open Mixed.Forest.Session (Action ProgramCalls writeWith enter enter_arg)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {u v : DeskState} {actions : List Action}


set_option maxRecDepth 4096 in
theorem with_queries (rates : Rates) (big : 256≤j)
    (old : StampedChart hs j (inside u) frame past a cap fee)
    (ends : Within a past R) (ok : Allowed j a.data.live R a.data.count (Mixed.Forest.Session.updates actions)) :
    ∃v w,∃ b : State hs baseHeap j,∃m q future,
      Calls j (u.size+w+pathTime j) a.data.live u v w actions ∧
      StampedChart hs j (inside v) frame future b m q ∧
      b.data.live=LowHistory.result a.data.live (Mixed.Forest.Session.updates actions) ∧
      b.data.count=LowHistory.issued a.data.count (Mixed.Forest.Session.updates actions) ∧
      Within b future (deleted a.data.live R (Mixed.Forest.Session.updates actions)) ∧
      w+rates.cleanCredit b q (2*rankBudget j) future≤rates.cleanCredit a fee (2*rankBudget j) past+
        unitPrice rates hs j*(Mixed.Forest.Session.updates actions).length := by
  induction actions generalizing u a past R cap fee with
  | nil => exact ⟨u,0,a,_,_,past,.done (Nat.le_add_right _ _),old,rfl,rfl,ends,by simp [Mixed.Forest.Session.updates]⟩
  | cons cmd xs ih =>
    cases cmd with
    | update d p =>
      rw [Mixed.Forest.Session.updates] at ok
      obtain ⟨now,tail⟩ := uncons ok
      obtain ⟨v,m,b,x,y,arch,go,next,live,count,within_,paid⟩ := step rates big d p old ends now
      obtain ⟨t,w,c,k,g,future,seq,last,eq,number,final_,cost⟩ := ih next within_ (by rw [live,count];exact tail)
      rw [live] at eq seq final_
      rw [count] at number
      refine ⟨t,m+w,c,k,g,future,.update (go.mono le_rfl ?_) (seq.enlarge ?_),last,eq,number,?_,?_⟩
      · omega
      · have le := go.output_size
        omega
      · cases d <;> exact final_
      · rw [Mixed.Forest.Session.updates,List.length_cons,Nat.mul_succ]
        omega
    | vertical q =>
      have ready := change old (t:=inside (enter u (q.num,q.den))) rfl (Mixed.Forest.Session.kept ..)
      obtain ⟨v,ans,go,heap,regs,out,correct⟩ :=
        ready.low.readable.read_max (u:=enter u (q.num,q.den)) big q (enter_arg ..)
      obtain ⟨t,w,c,k,g,future,seq,last,eq,number,final_,cost⟩ :=
        ih (u:=v) (change ready heap regs) ends ok
      have size : v.size=u.size := congrArg (fun h : Rows 6 => h.keys.card) heap
      rw [size] at seq
      refine ⟨t,w,c,k,g,future,.vertical q (go.mono le_rfl ?_) heap out correct seq,last,eq,number,final_,cost⟩
      exact Nat.add_le_add_right (Nat.le_add_right ..) _
    | contact p =>
      have ready := change old (t:=inside (enter u p)) rfl (Mixed.Forest.Session.kept ..)
      obtain ⟨v,ans,go,heap,regs,out,correct⟩ :=
        ready.low.readable.read_contact (u:=enter u p) big p (enter_arg ..)
      obtain ⟨t,w,c,k,g,future,seq,last,eq,number,final_,cost⟩ :=
        ih (u:=v) (change ready heap regs) ends ok
      have size : v.size=u.size := congrArg (fun h : Rows 6 => h.keys.card) heap
      rw [size] at seq
      refine ⟨t,w,c,k,g,future,.contact p (go.mono le_rfl ?_) heap out correct seq,last,eq,number,final_,cost⟩
      exact (Nat.le_add_right u.size w).trans (Nat.le_add_right ..)

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
