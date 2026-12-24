module

public import DCH.Hull.ChartEpochTicketRecoverySpace
public import DCH.Merger.Machine.ReplaceSymbolicPublic
import Mathlib.Tactic

/-! No visibility assumptions, no limit on the number of queries and
no condition on when a deleted point may be inserted again. -/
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

theorem before_second (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{j : ℕ},256≤j → degree j<2*rankBudget j → ∀{u : Machine},ColdStart u j →
      ∀xs : List Action,Legal ∅ (edits xs) → LowHistory.issued 0 (edits xs)<degree j^2 →
      Complete hs j u rate xs := by
  obtain ⟨rate,run⟩ := session hs
  refine ⟨rate,?_⟩
  intro j big few u old xs ok lim
  have degreeBound := Nat.pow_le_pow_left (epoch_scales big).2.2.2.2 2
  have enough : 2≤j^2 := by nlinarith
  have bound := Nat.mul_le_mul_left (j^2) enough
  have factor : j^4=j^2*j^2 := by ring
  have room : LowHistory.issued 0 (edits xs)≤2^(j+1) := by
    apply le_trans _ ((quartic big).trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ j)))
    omega
  apply run big old xs ok ⟨room,1,lim,by simpa using few⟩
  apply quartic_length big
  have price := ok.length 0
  rw [Finset.card_empty] at price
  omega

theorem session_1023 (hs : Merger.Spec ops rep φ C) :
    ∃rate,∀{u : Machine},ColdStart u 256 →
      ∀xs : List Action,Legal ∅ (edits xs) → LowHistory.issued 0 (edits xs)≤1023 →
      Complete hs 256 u rate xs := by
  obtain ⟨rate,run⟩ := before_second hs
  exact ⟨rate,fun {_} old xs ok few => run le_rfl (by decide) old xs ok (few.trans_lt (by decide))⟩

open Merger.Physical.PaperReplace.Direct.Symbolic.Online.Search (specification)

def empty : Machine := ⟨fun _ => .nil,∅⟩

theorem from_empty :
    ∃rate,∀xs : List Action,Legal ∅ (edits xs) → LowHistory.issued 0 (edits xs)≤1023 →
      Complete specification 256 empty rate xs := by
  obtain ⟨rate,run⟩ := session_1023 specification
  exact ⟨rate,run (u:=empty) ⟨Cold.start (fun _ => rfl),rfl,rfl,rfl⟩⟩

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
