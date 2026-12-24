module

public import DCH.Hull.ChartEpochTicketCleanQueries
import Mathlib.Tactic

/-! Combine the marked edit bound and the worst-case query times, retaining the heap and its exact live set. -/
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


open Mixed (actual_work initialRate quartic)
open Mixed.Forest (price_capped)

/-- The bound does not depend on the number of queries between edits. -/
theorem session (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{j : ℕ},256≤j → ∀{u : DeskState},Cold (inside u) j →
      ∀xs : List Action,Allowed j ∅ ∅ 0 (Mixed.Forest.Session.updates xs) → j^10*(Mixed.Forest.Session.updates xs).length≤2^j →
      ∃v w,∃ b : State hs baseHeap j,∃m q future,
        Calls j (u.size+rate*2^j) ∅ u v w xs ∧
        StampedChart hs j (inside v) u.heap future b m q ∧
        b.data.live=LowHistory.result ∅ (Mixed.Forest.Session.updates xs) ∧ b.data.count=LowHistory.issued 0 (Mixed.Forest.Session.updates xs) ∧
        Within b future (deleted ∅ ∅ (Mixed.Forest.Session.updates xs)) ∧
        w+measured.cleanCredit b q (2*rankBudget j) future≤
          measured.credit (startState hs j) 0+unitPrice measured hs j*(Mixed.Forest.Session.updates xs).length := by
  obtain ⟨C,unit⟩ := price_capped measured hs
  refine ⟨initialRate measured hs*4+C+40*(36*baseHeap.factor+13),?_⟩
  intro j big u old xs ok small
  obtain ⟨v,w,b,m,q,future,seq,ready,live,count,current,paid⟩ :=
    with_queries measured big (u:=u) (.initial old (hs:=hs) (frame:=u.heap) rfl rfl) (from_original _) ok
  have first : measured.cleanCredit (startState hs j) 0 (2*rankBudget j) (original (startState hs j))=
      measured.credit (startState hs j) 0 := by
    rw [Rates.cleanCredit,outstanding_original,Nat.zero_mul,Nat.add_zero,Rates.fullCredit,
      extraCredit.zero (startState hs j) _ big rfl rfl,Nat.add_zero]
  rw [first] at paid
  refine ⟨v,w,b,m,q,future,seq.enlarge ?_,ready,live,count,current,paid⟩
  have bound : unitPrice measured hs j*(Mixed.Forest.Session.updates xs).length≤C*2^j := by
    apply (Nat.mul_le_mul_right _ (unit j big)).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ small
  have real_ := actual_work measured hs b big
    ((Nat.add_le_add_left (show measured.fullCredit b q≤measured.cleanCredit b q (2*rankBudget j) future
      from Nat.le_add_right ..) _).trans paid)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_assoc u.size]
  refine Nat.add_le_add_left (Nat.add_le_add (real_.trans ?_) ?_) _
  · rw [Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (quartic big))) bound
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
