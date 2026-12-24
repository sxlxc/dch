module

public import DCH.Hull.ChartEpochTicketArenaPrepare
import Mathlib.Tactic

/-! Retire the older arena with the new chart mounted in the same registers. -/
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

namespace Tracked
open ArenaChart
variable {caller : Rows 8} {source dest : Memory8}


namespace Rebuild



def release : Program := (ArenaChart.reclaim total).bank 3
def tail : Fin 3 → Word := ![.nil,.nil,.scalar 1]

theorem staged_eq (s : Memory8) (w : Word) :
    (staged s w).extend tail=s.extend (closed w) := by
  simp only [staged,Store.extend,PointerMachine.Store.mk.injEq,and_true]
  funext i
  refine Fin.addCases (m:=total+4) (n:=4) (fun k => ?_) (fun k => ?_) i
  · change Fin.addCases (motive:=fun _ => Word) (fun i => Fin.addCases s.reg
      (fun _ : Fin 1 => w) i) tail (Fin.castAdd 3 (Fin.castAdd 1 k))=_
    simp
  · refine Fin.cases ?_ (fun j => ?_) k
    · change Fin.addCases (motive:=fun _ => Word) (fun i => Fin.addCases s.reg
        (fun _ : Fin 1 => w) i) tail (Fin.castAdd 3 (Fin.natAdd (total+4) (0 : Fin 1)))=_
      simp [closed]
    · have eq : Fin.natAdd (total+4) j.succ=Fin.natAdd (total+4+1) j := by
        apply Fin.ext;simp [Nat.add_assoc,add_comm]
      simp
      rw [eq,Fin.addCases_right]
      fin_cases j <;> rfl

theorem release_runs {base : Memory8} (old : Listed base caller)
    (active : Ready source base.heap past a cap fee R n) :
    ∃t,release.Runs (source.extend (closed (oldHead base))) (t.extend (closed .nil))
        (payment base caller+8) source.size ∧ Ready t caller past a cap fee R n ∧
      ∀rates,potential rates t caller past a fee R=potential rates source base.heap past a fee R := by
  obtain ⟨t,run,post,_,pay⟩ := active.reclaim old
  have go := (ArenaChart.reclaim total).bank_runs tail run
  rw [staged_eq,staged_eq] at go
  exact ⟨t,go,post,pay⟩

end Rebuild

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
