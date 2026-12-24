module

public import DCH.Hull.ChartEpochTicketReserveRenew
import Mathlib.Tactic

/-! Bound the full scan, replay, and retirement by the charged roster and budget. -/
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

set_option maxRecDepth 6000
namespace Replay

private theorem cost_le (A B c j l n rate : ℕ) (bound : rate≤c*(j+1)) :
    688*(A*(4*j^4))+rate*l+5+1384*n+(B+331)≤
      (688*A*4+(B+336)+c+1384)*(1+n+j^4+(j+1)*l) := by
  let a := 688*A*4
  let b := B+336
  have low := Nat.mul_le_mul_right l bound
  rw [Nat.mul_assoc] at low
  have pay : 688*(A*(4*j^4))=a*j^4 := by simp only [a,Nat.mul_assoc]
  rw [pay]
  conv_rhs => rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  have x := Nat.mul_le_mul_right n (by omega : 1384≤a+b+c+1384)
  have y := Nat.mul_le_mul_right (j^4) (by omega : a≤a+b+c+1384)
  have z := Nat.mul_le_mul_right ((j+1)*l) (by omega : c≤a+b+c+1384)
  unfold a b at *
  omega

theorem cost_bound (hs : Merger.Spec ops rep φ C) :
    ∃C,∀j l n,totalPrice hs j l n ≤ C*(1+n+j^4+(j+1)*l) := by
  obtain ⟨c,h⟩ := unit_bound hs
  exact ⟨_,fun j l n => cost_le (Mixed.initialRate measured hs) (4*scratchList.length+2*width) c j l n _ (h j)⟩
end Replay

def discard : Program :=
  .seq 0 ((ClearRegisters.code scratchList).code 0) (Arena.sweep arity 8)

variable {budget cr : ℕ}

theorem Model.discard (ok : Model hs j count budget S cr (localCore home region))
    (join : home.heap=region ∪ caller) (dis : region.Disjoint caller) :
    ∃t,LocalArena.discard.Runs home t (cr+2*scratchList.length+2) home.size ∧
      t.heap=caller ∧ t.reg (Arena.head arity)=.nil := by
  obtain ⟨a,past,cap,fee,R,n,prior,rfl,rfl,cnt,lim⟩ := ok
  obtain ⟨ready,credit,_⟩ := enter_frame prior join dis
  obtain ⟨t,free,heap,clear,_⟩ := ready.listed.dispose
  have init := ClearRegisters.runs home scratchList 0
  rw [←credit]
  exact ⟨t,(Routine.seq_runs 0 init free).mono (by unfold reserve;omega)
    (max_le le_rfl le_rfl),heap,clear⟩

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
