module

public import DCH.Hull.ChartEpochTicketReserveReplay
import Mathlib.Tactic

/-! Clear the complete retained bank and set the new exponent. -/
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

open Tracked.Rebuild (allowance0 locked)
local notation "powerReg" => Tracked.Rebuild.level
def zero (s : Home) : Home := ⟨fun _ => .nil,s.heap⟩
def cold (s : Home) (j : ℕ) := (zero s).put (io powerReg) (.scalar j)
def wipe : Routine width 10 := (ClearRegisters.code (List.finRange width)).code 0

theorem wipe_runs (s : Home) : wipe.Runs s (zero s) (2*width) s.size := by
  have run := ClearRegisters.runs s (List.finRange width) 0
  have clear : ClearRegisters.clean s (List.finRange width)=zero s := by
    simp [ClearRegisters.clean,zero]
  rw [clear,List.length_finRange] at run
  exact run

theorem startup (hs : Merger.Spec ops rep φ C) (s : Home) (j : ℕ) :
    Resident (cold s j) s.heap (original (startState hs j)) (startState hs j) 0 0 ∅ 0 := by
  have keep (i : Fin total) (ne : i≠powerReg) : (core (cold s j)).reg i=.nil := by
    change (cold s j).reg (io i)=_
    simp [cold,io,Store.put,zero,ne]
  have ext (i : Fin 24) : (core (cold s j)).reg (mount i)=.nil := keep _ (away i _)
  have miss (i : Fin 4) : Fin.natAdd arity i≠io powerReg := by
    intro eq
    have eq := congrArg Fin.val eq
    simp [io,arity] at eq
    omega
  refine Resident.initial hs ⟨.inr ?_,?_⟩ (ext _) (ext _) (ext _) ?_ ?_ ?_
  · change (cold s j).reg (io powerReg)=_
    exact Function.update_self ..
  · intro i ne
    exact keep (Fin.castAdd 24 (ChartIndex.persistent 26 i)) (by simp [Tracked.Rebuild.level,ChartIndex.persistent,ne])
  · simp only [cold,Store.put,Arena.head,Function.update_of_ne (miss 0)];rfl
  · simp only [cold,Store.put,Arena.null,Function.update_of_ne (miss 3)];rfl
  intro i k eq
  change Function.update (zero s).reg (io powerReg) (.scalar j) (Arena.port i)=_ at eq
  by_cases h : Arena.port i=io powerReg
  · rw [h,Function.update_self] at eq;contradiction
  rw [Function.update_of_ne h] at eq;contradiction

theorem loaded (hs : Merger.Spec ops rep φ C) (s : Home) (big : 256≤j) :
    ∃region cr,(cold s j).heap=region ∪ s.heap ∧ region.Disjoint s.heap ∧
      Model hs j 0 0 ∅ cr (localCore (cold s j) region) ∧ cr≤688*allowance0 hs j := by
  obtain ⟨r,join,dis,ok⟩ := leave_frame (startup hs s j)
    (count:=0) (budget:=0) (by simp; rfl) (by simp [pending_start])
  rw [Finset.union_empty,show (startState hs j).data.live=∅ from rfl] at ok
  refine ⟨r,_,join,dis,ok,?_⟩
  rw [reserve,initial_credit hs big,payment]
  rw [show (cold s j).size=s.heap.keys.card from rfl,Nat.sub_self,Nat.mul_zero,Nat.add_zero]
  exact Nat.mul_le_mul_left 688 (by unfold locked;omega)

end Replay

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
