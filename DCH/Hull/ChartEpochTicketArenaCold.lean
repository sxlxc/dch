module

public import DCH.Hull.ChartEpochTicketArenaReplay
import Mathlib.Tactic

/-! The old arena and list heads survive a fixed register reset. The new exponent is passed as a scalar in register three of the caller bank. -/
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


def level : Fin total := Fin.castAdd 24 (ChartIndex.persistent 26 wires.header.level)
def zero (s : Memory8) : Memory8 := ⟨fun _ => .nil,s.heap⟩
def cold (s : Memory8) (j : ℕ) := (zero s).put (Arena.port level) (.scalar j)

set_option maxRecDepth 5000 in
theorem startup (hs : Merger.Spec ops rep φ C) (s : Memory8) (j : ℕ) :
    Ready (cold s j) s.heap (original (startState hs j)) (startState hs j) 0 0 ∅ 0 := by
  have keep (i : Fin total) (ne : i≠level) : (logical (cold s j)).reg i=.nil :=
    by simp [logical,cold,Store.put,zero,Arena.port,ne]
  have ext (i : Fin 24) : (logical (cold s j)).reg (mount i)=.nil := keep _ (away i _)
  have miss (i : Fin 4) : Fin.natAdd (total) i≠Arena.port level := by
    intro eq
    have eq := congrArg Fin.val eq
    simp [Arena.port] at eq
    omega
  refine Ready.initial hs ⟨.inr (Function.update_self ..),?_⟩ (ext _) (ext _) (ext _)
    ?_ ?_ ?_
  · intro i ne
    exact keep (Fin.castAdd 24 (ChartIndex.persistent 26 i)) (by simp [level,ChartIndex.persistent,ne])
  · simp only [cold,Store.put,Arena.head,Function.update_of_ne (miss 0)];rfl
  · simp only [cold,Store.put,Arena.null,Function.update_of_ne (miss 3)];rfl
  · intro i
    by_cases eq : i=level
    · subst i
      have eq : (logical (cold s j)).reg level=.scalar j := Function.update_self ..
      rw [eq];exact Protection.scalar_avoids _ _
    rw [keep _ eq]
    exact Protection.nil_avoids _

def wipe : Routine width 8 := (ClearRegisters.code (List.finRange width)).code 0

theorem wipe_runs (s : Memory8) : wipe.Runs s (zero s) (2*width) s.size := by
  have run := ClearRegisters.runs s (List.finRange width) 0
  have clear : ClearRegisters.clean s (List.finRange width)=zero s := by
    simp [ClearRegisters.clean,zero]
  rw [clear,List.length_finRange] at run
  exact run

end Rebuild

end Tracked
end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
