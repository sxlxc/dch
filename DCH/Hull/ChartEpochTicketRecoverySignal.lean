module

public import DCH.Hull.ChartEpochTicketRecoveryReplay
public import DCH.Hull.ChartEpochTicketLogRoute
import Mathlib.Tactic

/-! Use the first scratch word as the return status of the logged deletion.
The ticket pointer is in the upper bank, so it remains available after the call. -/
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

open Slot.Primary.Grove.Cleanup (Log)
open Merger.Physical.BridgeCode renaming ops → instructions
variable {xs : List Point} {row : Fin 6 → Word}
set_option maxRecDepth 6000

def protect (u : Machine) := Store.extra (R:=depth+1) (K:=49) u
def result (u : Machine) (t : Work 105) (w : Word) : Machine :=
  (recordState t w).extend (protect u)

theorem extract (u : Machine) :
    recordState (work u) (cursor u)=Store.base (R:=depth+1) (K:=49) u := by
  have eq : (fun _ : Fin 1 => cursor u)=Store.extra (R:=depth) (K:=1)
      (Store.base (R:=depth+1) (K:=49) u) := by
    funext i;fin_cases i;rfl
  unfold recordState
  rw [eq]
  exact Store.extend_base (R:=depth) (K:=1) _

theorem result_runs {time peak : ℕ} {op : Routine (depth+1) 6}
    (go : op.Runs (recordState (work u) (cursor u)) (recordState t w) time peak) :
    (op.bank 49).Runs u (result u t w) time peak := by
  have run := op.bank_runs (protect u) go
  rw [extract] at run
  unfold protect at run
  rw [Store.extend_base] at run
  exact run

theorem result_cursor (t : Work 105) (w : Word) (u : Machine) :
    cursor (result u t w)=w := by
  change ((recordState t w).extend (protect u)).reg
    (Fin.castAdd 49 (Fin.natAdd depth (0 : Fin 1)))=w
  simp [recordState,Store.extend]

theorem result_work (t : Work 105) (w : Word) (u : Machine) :
    work (result u t w)=t := by
  change Store.base (R:=depth) (K:=1)
    (Store.base (R:=depth+1) (K:=49) ((recordState t w).extend (protect u)))=t
  rw [Store.base_extend,recordState,Store.base_extend]

theorem result_word (t : Work 105) (w : Word) (u : Machine) (i : Fin 49) :
    (result u t w).reg (Fin.natAdd (depth+1) i)=u.reg (Fin.natAdd (depth+1) i) := by
  simp [result,Store.extend,protect,Store.extra]

theorem result_index (start : TicketTree.Flags.Ready h (dict u) status n p)
    (sep : h.Disjoint frame) (after : StampedChart hs j t (h ∪ frame) past a cap fee) (w : Word) :
    Indexed (result u t w) frame past a cap fee status n (some p) := by
  have keep : TicketTree.Flags.Keeps (dict u) (dict (result u t w)) :=
    ⟨result_word t w u 25,result_word t w u 41,result_word t w u 42⟩
  refine ⟨h,sep,?_,start.transfer keep (result_word t w u 43)⟩
  rw [result_work];exact after

end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
