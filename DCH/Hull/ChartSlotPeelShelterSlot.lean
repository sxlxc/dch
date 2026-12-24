module

public import DCH.Hull.ChartSlotPeelShelterCreation
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Allocate a physical singleton in the same 37-register bank used for joins and deletions. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open Upward (reports)

open Upward (price prepaid activation)
open JoinDelete.ReplyPath (remaining credit balance)
variable {coins : ℕ} {a₁ a₂ : ExtractorMove.Mem}

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve : ℕ}

open Peeling
variable {r : Block rep} {src_ dst_ : Lift.Host 16}
local notation "indexJoin" => Prepare.Operand.Index.join

variable {a₀ b₀ : LinkedState hs ranks d frame node}
namespace FreshSlot
open Descent (Fragment)

def clearPorts : Fragment := ops [
  .assignment (.clear 2),.assignment (.clear 3),.assignment (.clear 4),
  .assignment (.clear 5),.assignment (.clear 6),.assignment (.clear 7),
  .assignment (.clear 8),.assignment (.clear 9),.assignment (.clear 10),
  .assignment (.clear 11),.assignment (.clear 12),.assignment (.clear 13),
  .assignment (.clear 14),.assignment (.clear 15),.assignment (.clear 16),
  .assignment (.clear 17),.assignment (.clear 18),.assignment (.clear 19),
  .assignment (.clear 20),.assignment (.clear 21),.assignment (.clear 22),
  .assignment (.clear 23)]

def prepared (s : Machine) :=
  let s := ((((s.put 2 .nil).put 3 .nil).put 4 .nil).put 5 .nil)
  let s := ((((s.put 6 .nil).put 7 .nil).put 8 .nil).put 9 .nil)
  let s := ((((s.put 10 .nil).put 11 .nil).put 12 .nil).put 13 .nil)
  let s := ((((s.put 14 .nil).put 15 .nil).put 16 .nil).put 17 .nil)
  let s := ((((s.put 18 .nil).put 19 .nil).put 20 .nil).put 21 .nil)
  ((s.put 22 .nil).put 23 .nil)

def single : Descent.Program :=
  .seq 0 (clearPorts.code 0) ((Lift.compile Mint.program).bank 11)

def local_ (s : Machine) : Lift.Host 24 := Store.base (R:=26) (K:=11) s

set_option maxRecDepth 4096 in
theorem start (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H)
    (x : src.reg 0=.scalar p.1) (y : src.reg 1=.scalar p.2) :
    Lift.Start (local_ (prepared src)) m frame H mate := by
  refine ⟨⟨closed,?_⟩,ok.heap,ok.dis,ok.release,ok.packed_,fun _ => rfl⟩
  have no : Lift.Live H .nil := by intro _ eq;cases eq
  have a : Lift.Live H (src.reg 0) := by rw [x];intro _ eq;cases eq
  have b : Lift.Live H (src.reg 1) := by rw [y];intro _ eq;cases eq
  intro i
  fin_cases i <;> first | exact no | exact a | exact b

end FreshSlot

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
