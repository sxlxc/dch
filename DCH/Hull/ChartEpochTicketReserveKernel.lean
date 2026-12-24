module

public import DCH.Hull.ChartEpochTicketReserveConsult
import Mathlib.Tactic

/-! A single-chart ABI which accepts arbitrary values in unused public registers. -/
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
abbrev Core := PointerMachine.Store regs 10

def loadCore (m : Core) : Home :=
  scrub ((⟨fun _ => .nil,m.heap⟩ : PointerMachine.Store 9 10).extend m.reg)

def localCore (home : Home) (region : Rows 10) : Core :=
  ⟨home.extra (R:=9) (K:=regs),region⟩

theorem load_reg (home : Home) (region : Rows 10) :
    (loadCore (localCore home region)).reg=(scrub home).reg := by
  funext i
  unfold loadCore
  rw [cleaned,cleaned]
  split_ifs with h
  · obtain ⟨j,eq⟩ : ∃j : Fin regs,i=Fin.natAdd 9 j := by
      have le := input_index h
      refine ⟨⟨i.val-9,?_⟩,?_⟩
      · have := i.isLt
        simp only [arity,total,depth,regs] at this ⊢
        omega
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    rw [eq];simp [Store.extend,localCore,Store.extra]
  rfl

theorem load_full (home : Home) : loadCore (localCore home home.heap)=scrub home :=
  congrArg (fun g => PointerMachine.Store.mk g home.heap) (load_reg _ _)

def initList : List (Fin slots) :=
  (Finset.univ.filter (fun i => ¬Used i ∧ i≠1 ∧ i≠2)).toList
def wrapped (P : Program) : Program :=
  .seq 0 ((ClearRegisters.code initList).code 0) P
def shift := 2*initList.length+1

def kernel : SingleChart.Program regs 10 where
  edit d₀ := wrapped (edit d₀)
  vertical := wrapped (query (readMax.bank 24))
  contact := wrapped (query (readContact.bank 24))

theorem prepared (s : Home) (p : Point) (arg : Argument (K:=regs) s p) :
    ClearRegisters.clean s initList=input (scrub s) p := by
  have eq : (ClearRegisters.clean s initList).reg=(input (scrub s) p).reg := by
    funext i
    change (if i∈initList then Word.nil else s.reg i)=
      Function.update (Function.update (scrub s).reg 1 (.scalar p.1)) 2 (.scalar p.2) i
    by_cases one : i=1
    · subst i;rw [Function.update_of_ne (show (1:Fin slots) ≠ 2 by decide),Function.update_self];simpa [initList] using (show s.reg 1=.scalar p.1 from arg.1)
    by_cases two : i=2
    · subst i;simpa [initList] using (show s.reg 2=.scalar p.2 from arg.2)
    rw [Function.update_of_ne two,Function.update_of_ne one,cleaned]
    by_cases h : Used i <;> simp [initList,h,one,two]
  exact congrArg (fun g => PointerMachine.Store.mk g s.heap) eq

theorem wrapped_runs (P : Program) (arg : Argument (K:=regs) home p)
    (go : P.Runs (input (scrub home) p) dest time peak) :
    (wrapped P).Runs home dest (shift+time) peak := by
  have init := ClearRegisters.runs home initList 0
  rw [prepared home p arg] at init
  exact (Routine.seq_runs _ init go).mono (by unfold shift; omega)
    (max_le go.input_size le_rfl)

end LocalArena


end Restoration
end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
