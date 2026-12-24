module

public import DCH.Hull.ChartEpochTicketCleanRun
import Mathlib.Tactic

/-! From an empty chart, bound all intermediate heap sizes with one constant across exponents. -/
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


open Mixed (actual_work initialRate quartic)
open Mixed.Forest (unitPrice price_capped quartic_length)

theorem start (hs : Merger.Spec ops rep φ C) (big : 256≤j)
    (old : Cold s j) (ok : Allowed j ∅ ∅ 0 xs) :
    ∃t w,∃ b : State hs baseHeap j,∃m q future,
      Trace s t w (s.size+w) xs ∧ StampedChart hs j t s.heap future b m q ∧
      b.data.live=LowHistory.result ∅ xs ∧ b.data.count=issued 0 xs ∧ Within b future (deleted ∅ ∅ xs) ∧
      w+measured.cleanCredit b q (2*rankBudget j) future≤
        measured.credit (startState hs j) 0+unitPrice measured hs j*xs.length := by
  have run := execute measured big
    (.initial old (hs:=hs) (frame:=s.heap) rfl rfl) (from_original _) ok
  have first : measured.cleanCredit (startState hs j) 0 (2*rankBudget j) (original (startState hs j))=
      measured.credit (startState hs j) 0 := by
    rw [Rates.cleanCredit,outstanding_original,Nat.zero_mul,Nat.add_zero,Rates.fullCredit,
      extraCredit.zero (startState hs j) _ big rfl rfl,Nat.add_zero]
  rw [first] at run
  exact run

theorem space (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{j : ℕ},256≤j → ∀{s : Work 105},Cold s j →
      ∀xs : List Request,Allowed j ∅ ∅ 0 xs → j^10*xs.length≤2^j →
      ∃t w,∃ b : State hs baseHeap j,∃m q future,
        Trace s t w (rate*2^j+s.heap.keys.card) xs ∧ StampedChart hs j t s.heap future b m q ∧
        b.data.live=LowHistory.result ∅ xs ∧ b.data.count=issued 0 xs ∧ Within b future (deleted ∅ ∅ xs) ∧
        w+measured.cleanCredit b q (2*rankBudget j) future≤
          measured.credit (startState hs j) 0+unitPrice measured hs j*xs.length := by
  obtain ⟨C,unit⟩ := price_capped measured hs
  refine ⟨initialRate measured hs*4+C,?_⟩
  intro j big s old xs ok small
  obtain ⟨t,w,b,m,q,future,run,ready,set_,count,inside,paid⟩ := start hs big old ok
  have bound : unitPrice measured hs j*xs.length≤C*2^j := by
    apply (Nat.mul_le_mul_right _ (unit j big)).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ small
  have actual := actual_work measured hs b big
    ((Nat.add_le_add_left (show measured.fullCredit b q≤measured.cleanCredit b q (2*rankBudget j) future
      from Nat.le_add_right ..) _).trans paid)
  have amount : w≤(initialRate measured hs*4+C)*2^j := by
    rw [Nat.add_mul,Nat.mul_assoc]
    exact actual.trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (quartic big))) bound)
  refine ⟨t,w,b,m,q,future,run.enlarge ?_,ready,set_,count,inside,paid⟩
  rw [Nat.add_comm s.size]
  exact Nat.add_le_add_right amount _

end DeferredEdits

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
