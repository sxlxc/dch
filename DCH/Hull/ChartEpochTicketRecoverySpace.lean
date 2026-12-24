module

public import DCH.Hull.ChartEpochTicketRecoveryStart
import Mathlib.Tactic

/-! Peak space from a cold chart. Queries contribute one search path
regardless of how many occur between consecutive edits. -/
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
open Parametric.Outer Kinetic.Tournament
open TicketTree (Wide)
open TicketTree.Flags (Status flags)
open Merger.Physical.BridgeCode (Script Atom assign load)
namespace Restoration
variable {past : Archived rep j} {R : Finset Point} {ps : List Point}
variable {u v z : Machine} {status : Point → Status} {w : Word}

open LowHistory (Request)
open Mixed.Forest.Session (Action)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}

open Mixed (actual_work initialRate quartic Capped)
open Mixed.Forest (price_capped quartic_length)
variable {xs : List Request}

def Complete (hs : Merger.Spec ops rep φ C) (j : ℕ) (u : Machine)
    (rate : ℕ) (xs : List Action) : Prop :=
  ∃v w,∃b : State hs baseHeap j,∃m q future U l,
    Calls j (u.size+rate*2^j) ∅ u v w xs ∧ Ready v u.heap future b m q U l ∧
    b.data.live ∪ U=LowHistory.result ∅ (edits xs) ∧
    b.data.count+U.card≤LowHistory.issued 0 (edits xs) ∧
    l+(pendingPoints b future).card≤2*(edits xs).length ∧
    w+credit measured b q future U≤measured.credit (startState hs j) 0+
      bill measured hs j (edits xs)

theorem session (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{j : ℕ},256≤j → ∀{u : Machine},ColdStart u j →
      ∀xs : List Action,Legal ∅ (edits xs) → Within j (LowHistory.issued 0 (edits xs)) →
      j^10*(edits xs).length≤2^j → Complete hs j u rate xs := by
  obtain ⟨C,unit⟩ := price_bound measured hs
  refine ⟨initialRate measured hs*4+C+40*(36*baseHeap.factor+13),?_⟩
  intro j big u old xs ok room small
  obtain ⟨v,w,b,m,q,future,U,l,seq,ready,live,count,left,paid⟩ := start hs big old ok room small
  refine ⟨v,w,b,m,q,future,U,l,seq.enlarge ?_,ready,live,count,left,paid⟩
  have bound : bill measured hs j (edits xs)≤C*2^j := by
    apply (bill_le measured hs j (edits xs)).trans
    apply (Nat.mul_le_mul_right _ (unit j big)).trans
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ small
  have lower : measured.fullCredit b q≤credit measured b q future U :=
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have real_ := actual_work measured hs b big ((Nat.add_le_add_left lower _).trans paid)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_assoc u.size]
  refine Nat.add_le_add_left (Nat.add_le_add (real_.trans ?_) ?_) _
  · rw [Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 (quartic big))) bound
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le)

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
