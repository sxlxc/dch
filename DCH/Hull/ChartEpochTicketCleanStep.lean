module

public import DCH.Hull.ChartEpochTicketCleanBatch
public import DCH.Hull.ChartEpochTicketSessionSpace
import Mathlib.Tactic

/-! Place both update instructions in the common register layout used for queries. -/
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
open Mixed.Forest.Session (Action updates ProgramCalls writeWith enter kept enter_arg)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {u v : DeskState} {actions : List Action}

abbrev Calls := ProgramCalls command

theorem change (old : StampedChart hs j s frame past a cap fee) (heap : t.heap=s.heap)
    (regs : t.extra=s.extra) : StampedChart hs j t frame past a cap fee := by
  cases old with
  | initial cold eq clear =>
    refine .initial ⟨?_,?_⟩ (heap.trans eq) clear
    · rw [regs];exact cold.level
    · rw [regs];exact cold.empty
  | live eq sep marked paired => exact .live (heap.trans eq) sep (marked.same regs) paired

theorem uncons {d : Bool} (ok : Allowed j S R n ((d,p)::xs)) :
    Allowed j S R n [(d,p)] ∧ Allowed j ((editOp d p).apply S) (deleted S R [(d,p)]) (editsCount d n) xs := by
  cases d with
  | false => exact ⟨⟨ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,trivial⟩,ok.2.2.2.2⟩
  | true => exact ⟨⟨ok.1,ok.2.1,trivial⟩,ok.2.2⟩

theorem step (rates : Rates) (big : 256≤j) (d : Bool) (p : Point)
    (old : StampedChart hs j (inside u) frame past a cap fee)
    (ends : Within a past R) (ok : Allowed j a.data.live R a.data.count [(d,p)]) :
    ∃v w,∃ b : State hs baseHeap j,∃m q future,
      (writeWith command d).Runs (enter u p) v w (u.size+w) ∧
      StampedChart hs j (inside v) frame future b m q ∧
      b.data.live=(editOp d p).apply a.data.live ∧ b.data.count=editsCount d a.data.count ∧
      Within b future (deleted a.data.live R [(d,p)]) ∧
      w+rates.cleanCredit b q (2*rankBudget j) future≤
        rates.cleanCredit a fee (2*rankBudget j) past+unitPrice rates hs j := by
  obtain ⟨t,w,b,m,q,future,trace,ready,live,count,current,paid⟩ := execute rates big old ends ok
  obtain ⟨z,k,l,eq,run,last⟩ := trace
  have same : z=t ∧ l=0 ∧ z.size≤(inside u).size+w := last
  rw [same.1,←Mixed.Forest.Session.convert] at run
  obtain ⟨v,go,heap,regs⟩ := ChartIndex.edit_runs (command d) (enter u p) run
  rw [List.length_singleton,Nat.mul_one] at paid
  exact ⟨v,w,b,m,q,future,go.mono (by omega) le_rfl,change ready heap regs,live,count,current,paid⟩

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
