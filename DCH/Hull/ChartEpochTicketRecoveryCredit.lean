module

public import DCH.Hull.ChartEpochTicketRecoveryDirect
import Mathlib.Tactic

/-! Count a logically restored point against the insertion allowance until
it returns to the physical chart. Each pending point pays for a log entry. -/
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

open Mixed.Forest (unitPrice)
open DeferredEdits (Small)

def Ready (u : Machine) (frame : Rows 6) (past : Archived rep j) (a : State hs baseHeap j)
    (cap fee : ℕ) (R : Finset Point) (n : ℕ) :=
  R⊆pendingPoints a past ∧ Indexed u frame past a cap fee (flags (pendingPoints a past) R) n

def credit (rates : Rates) (a : State hs baseHeap j) (fee : ℕ) (past : Archived rep j)
    (R : Finset Point) :=
  rates.cleanCredit a fee (2*rankBudget j) past+(probeTime j+100)*(pendingPoints a past).card+
    deposit rates hs j*R.card

def insertPrice (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  deposit rates hs j+probeTime j+8

theorem insertPrice_linear (rates : Rates) (hs : Merger.Spec ops rep φ C) :
    ∃C,∀j,insertPrice rates hs j≤C*(j+1) := by
  refine ⟨rates.insertBudget hs+TicketTree.Flags.budget+12,?_⟩
  intro j
  unfold insertPrice deposit probeTime
  rw [Nat.add_mul,Nat.add_mul]
  omega

def price (rates : Rates) (hs : Merger.Spec ops rep φ C) (j : ℕ) :=
  unitPrice rates hs j+2*probeTime j+200

def Within (j n : ℕ) := n≤2^(j+1) ∧ Small j n

theorem Within.weaken {m : ℕ} (ok : Within j n) (le : m≤n) : Within j m := by
  obtain ⟨room,i,bound,few⟩ := ok
  exact ⟨le.trans room,i,le.trans_lt bound,few⟩

theorem Ready.initial (hs : Merger.Spec ops rep φ C) (start : Cold (work u) j)
    (root_ : u.reg (mount 0)=.nil) (count : u.reg (mount 16)=.nil)
    (power : u.reg (mount 17)=.nil) :
    Ready u u.heap (original (startState hs j)) (startState hs j) 0 0 ∅ 0 := by
  refine ⟨Finset.empty_subset _,∅,Finmap.disjoint_empty _, .initial start (by simp [work,bank,inside,
      RegisterMap.gather,Store.base]) rfl,?_⟩
  have empty : pendingPoints (startState hs j) (original (startState hs j))=∅ :=
    Finset.card_eq_zero.mp ((pending_count (.start _)).trans (outstanding_original _))
  rw [empty]
  exact TicketTree.Flags.initial root_ count power

theorem revive_one (T R : Finset Point) (p : Point) :
    Function.update (flags T R) p Status.revived=flags T (Insert.insert p R) := by
  funext q
  by_cases eq : q=p
  · subst q;simp [flags]
  simp [flags,eq]

theorem suspend_one (T R : Finset Point) (mem : p∈T) :
    Function.update (flags T R) p Status.stale=flags T (R.erase p) := by
  funext q
  by_cases eq : q=p
  · subst q;simp [flags,mem]
  simp [flags,eq]

theorem clear_one (T R : Finset Point) (p : Point) :
    Function.update (flags T R) p Status.absent=flags (T.erase p) (R.erase p) := by
  funext q
  by_cases eq : q=p
  · subst q;simp [flags]
  simp [flags,eq]

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
