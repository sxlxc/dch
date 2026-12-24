module

public import DCH.Hull.ChartEpochTicketReserveCold
import Mathlib.Tactic

/-! Keep the old release head and live roster while clearing the private bank. -/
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
open Slot.Primary.Lift hiding Host logical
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

open LowHistory (Request issued)
open Mixed.Forest.Session (Action updates)
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
variable {actions : List Action} {time peak count : ℕ}




namespace LocalArena
open ArenaChart
open PointerMachine.Reserve (Sealed high entryState)
variable {foreign outside : Finset ℕ} {x y : Tracked.Memory8}

variable {caller new_ region : Rows 10} {home dest base₀ : Home}

namespace Replay
set_option maxRecDepth 6000





variable {z : Extra}
def oldHead (s : Home) := s.reg (Arena.head arity)
def first (s : Home) := (core s).reg (mount 1)
def retained (s : Home) (j : ℕ) : Extra := ![oldHead s,first s,.nil,.scalar j]

def hold : Steps := Merger.Physical.BridgeCode.ops
  [.assignment (.copy (base_ (Arena.head arity)) (pos 0)),
    .assignment (.copy (slot (mount 1)) (pos 1)),.assignment (.clear (pos 2))]

def install : Steps := Merger.Physical.BridgeCode.ops
  [.assignment (.copy (pos 3) (slot Tracked.Rebuild.level)),.assignment (.clear (pos 3))]
def prepare : Program :=
  .seq 0 (hold.code 0) (.seq 0 (wipe.bank 4) (install.code 0))

theorem base_reg (s : Home) (z : Extra) (i : Fin width) :
    (s.extend z).reg (base_ i)=s.reg i := by simp [Store.extend,base_]

theorem hold_exec (s : Home) (new_ : z 3=.scalar j) :
    hold.exec (s.extend z)=some (s.extend (retained s j)) := by
  have eq : Function.update (Function.update (Function.update z 0 (oldHead s)) 1 (first s)) 2
      .nil=retained s j := by
    funext i
    fin_cases i <;> first | rfl | exact new_
  simp [hold,Merger.Physical.BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,
    save,base_reg,slot]
  exact congrArg s.extend eq

theorem install_exec (s : Home) (j : ℕ) :
    install.exec ((zero s).extend (retained s j))=
      some ((cold s j).extend (stream (oldHead s) (first s))) := by
  have eq : Function.update (retained s j) 3 .nil=stream (oldHead s) (first s) := by
    funext i;fin_cases i <;> rfl
  simp [install,Merger.Physical.BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,
    load_slot,slot,put,save,eq]
  rfl

theorem prepare_runs (s : Home) (new_ : z 3=.scalar j) :
    prepare.Runs (s.extend z) ((cold s j).extend (stream (oldHead s) (first s)))
      (2*width+12) s.size := by
  have hold_ : (hold.code 0).Runs (s.extend z) (s.extend (retained s j)) 6 s.size :=
    (hold.sound 0 (hold_exec s new_)).1
  have wipe_ := wipe.bank_runs (retained s j) (wipe_runs s)
  have install_ : (install.code 0).Runs ((zero s).extend (retained s j))
      ((cold s j).extend (stream (oldHead s) (first s))) 4 s.size :=
    (install.sound 0 (install_exec s j)).1
  exact (Routine.seq_runs 0 hold_ (Routine.seq_runs 0 wipe_ install_)).mono (by omega) (by simp)


end Replay

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
