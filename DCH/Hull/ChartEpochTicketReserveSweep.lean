module

public import DCH.Hull.ChartEpochTicketReservePrepare
import Mathlib.Tactic

/-! Retire the old chart and all scratch from the live-set scan, preserving the new chart. -/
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




def release : Program := (ArenaChart.reclaim arity 8).bank 3
def tail : Fin 3 → Word := ![.nil,.nil,.scalar 1]

theorem staged_eq (s : Home) (w : Word) :
    (staged s w).extend tail=s.extend (closed w) := by
  simp only [staged,Store.extend,PointerMachine.Store.mk.injEq,and_true]
  funext i
  refine Fin.addCases (m:=arity+4) (n:=4) (fun k => ?_) (fun k => ?_) i
  · change Fin.addCases (motive:=fun _ => Word) (fun i => Fin.addCases s.reg
      (fun _ : Fin 1 => w) i) tail (Fin.castAdd 3 (Fin.castAdd 1 k))=_
    simp
  · refine Fin.cases ?_ (fun j => ?_) k
    · change Fin.addCases (motive:=fun _ => Word) (fun i => Fin.addCases s.reg
        (fun _ : Fin 1 => w) i) tail (Fin.castAdd 3 (Fin.natAdd (arity+4) (0 : Fin 1)))=_
      simp [closed]
    · have eq : Fin.natAdd (arity+4) j.succ=Fin.natAdd (arity+4+1) j := by
        apply Fin.ext;simp [Nat.add_assoc,add_comm]
      simp
      rw [eq,Fin.addCases_right]
      fin_cases j <;> rfl


def sweep : Program :=
  .seq 0 (((ClearRegisters.code scratchList).code 0).bank 4) release
variable {budget cr : ℕ}

theorem sweep_runs {base : Home} (old : Listed base caller)
    (active : Model hs j count budget S cr (localCore home region))
    (join : home.heap=region ∪ base.heap) (dis : region.Disjoint base.heap) :
    ∃t next,sweep.Runs (home.extend (closed (oldHead base))) (t.extend (closed .nil))
        (2*scratchList.length+1+(payment base caller+8)) home.size ∧
      t.heap=next ∪ caller ∧ next.Disjoint caller ∧
      Model hs j count budget S cr (localCore t next) := by
  obtain ⟨a,past,cap,fee,R,n,prior,rfl,rfl,cnt,lim⟩ := active
  obtain ⟨ready,credit,_⟩ := enter_frame prior join dis
  obtain ⟨t,run,post,pay⟩ := ready.reclaim old
  have go := (ArenaChart.reclaim arity 8).bank_runs tail run
  rw [staged_eq,staged_eq] at go
  have clean := ClearRegisters.runs home scratchList 0
  have init := Routine.bank_runs _ (closed (oldHead base)) clean
  obtain ⟨next,heap,sep,model⟩ := leave_frame post cnt lim
  have eq : reserve t caller past a fee R=reserve (scrub home) base.heap past a fee R :=
    congrArg (_+·) pay
  rw [eq,credit] at model
  exact ⟨t,next,(Routine.seq_runs 0 init go).mono le_rfl (max_le le_rfl le_rfl),
    heap,sep,model⟩

end Replay

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
