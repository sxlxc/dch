module

public import DCH.Hull.ChartEpochTicketReserveEdit
import Mathlib.Tactic

/-! The external caller heap is not counted towards local potential. -/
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

def localHeap (s : Home) (frame : Rows 10) : Home := ⟨s.reg,mask s.heap frame.keys⟩

theorem Resident.split (ok : Resident home caller past a cap fee R n) :
    home.heap=(localHeap home caller).heap ∪ caller ∧
    (localHeap home caller).heap.Disjoint caller ∧
    Resident (localHeap home caller) ∅ past a cap fee R n ∧
    reserve (localHeap home caller) ∅ past a fee R=reserve home caller past a fee R := by
  have keys : (localHeap home caller).heap.keys=home.heap.keys \ caller.keys := mask_keys ..
  have dis : (localHeap home caller).heap.Disjoint caller := by
    intro i h hit
    have mem : i∈(localHeap home caller).heap.keys := h
    rw [keys] at mem
    exact (Finset.mem_sdiff.mp mem).2 hit
  have same (i : ℕ) (hi : i∈home.heap.keys \ caller.keys) :
      (localHeap home caller).heap.lookup i=home.heap.lookup i := by
    simp only [localHeap,mask_lookup,ite_eq_right (Finset.mem_sdiff.mp hi).2]
  refine ⟨?_,dis,ok.move rfl (by intro i hi; exact False.elim ((show i∉(∅ : Rows 10).keys by simp) hi)) (by simp [keys]) same,?_⟩
  · apply Finmap.ext_lookup
    intro i
    by_cases hit : i∈caller
    · rw [Finmap.lookup_union_right (show i∉(localHeap home caller).heap from fun h => dis _ h hit),
        ok.listed.read i hit]
    rw [Finmap.union_comm_of_disjoint dis,Finmap.lookup_union_right hit]
    simp only [localHeap,mask_lookup,ite_eq_right (show i∉caller.keys from hit)]
  simp [reserve,payment,Store.size,keys,Finset.card_sdiff_of_subset ok.listed.subset]

theorem Resident.attach (ok : Resident home ∅ past a cap fee R n)
    (regs : dest.reg=home.reg) (join : dest.heap=home.heap ∪ caller)
    (dis : home.heap.Disjoint caller) :
    Resident dest caller past a cap fee R n ∧
    reserve dest caller past a fee R=reserve home ∅ past a fee R ∧
    dest.size=home.size+caller.keys.card := by
  have keys : dest.heap.keys \ caller.keys=home.heap.keys := by
    ext i
    have off : i∈home.heap → i∉caller := dis i
    simp only [Finset.mem_sdiff,Finmap.mem_keys,join,Finmap.mem_union]
    tauto
  have sub : caller.keys⊆dest.heap.keys := by
    rw [join]
    exact fun _ h => Finmap.mem_union.mpr (.inr h)
  have size : dest.size=home.size+caller.keys.card := by
    have eq := congrArg Finset.card keys
    rw [Finset.card_sdiff_of_subset sub] at eq
    exact (Nat.sub_add_cancel (Finset.card_le_card sub)).symm.trans (congrArg (·+_) eq)
  refine ⟨ok.move regs ?_ (by simpa using keys) ?_,?_,size⟩
  · intro i hi
    rw [join,Finmap.lookup_union_right (show i∉home.heap from fun h => dis _ h hi)]
  · intro i hi
    rw [join,Finmap.lookup_union_left (show i∈home.heap from (Finset.mem_sdiff.mp hi).1)]
  simp [reserve,payment,size]

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
