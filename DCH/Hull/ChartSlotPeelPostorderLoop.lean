module

public import DCH.Hull.ChartSlotPeelShelterNull
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
public import DCH.Machine.Until
import Mathlib.Tactic

/-! A single postfix stream on six-word rows builds arbitrarily deep primary trees.
Each entry uses its last three words for the result pointer, the stack link and the base handle. -/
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

namespace Postorder
open Descent (Fragment Program)
open Cleanup (frame_read)
variable {p q : Point} {ps qs : List Point} {fr : Rows 6}
  {row : Slot.Row} {tail prev : Word} {peak cost len level : ℕ}
def unpack : Fragment := ops [.assignment (.copy 27 5),.read 28 3 36,.read 28 4 10,
  .read 10 3 4,.read 10 4 10]
def restore : Fragment := ops [.assignment (.copy 5 27),.assignment (.copy 10 28),
  .assignment (.clear 3)]
def fork : Descent.Program := .seq 0 (unpack.code 0) (.seq 0 Mint.pair (restore.code 0))
def tip : Descent.Program := .seq 0 (Atom.read 27 1 1).code
  (.seq 0 FreshSlot.single (Atom.assignment (.copy 22 4)).code)
def commit : Fragment := ops [.write 27 3 4,.write 27 4 28,.write 27 5 3,
  .assignment (.copy 27 28),.read 27 2 27,.assignment (.clear 29)]
def isJoin : Comparison 37 := .equal 0 29
def finished : Comparison 37 := .equal 27 29
def step : Descent.Program :=
  .seq 0 (Atom.read 27 0 0).code (.seq 0 (.branch isJoin fork tip) (commit.code 0))
def build : Descent.Program := .repeatUntil finished 0 step

def Partial (s t : Machine) (cost peak : ℕ) :=
  ∀u n k,build.Runs t u n k → build.Runs s u (cost+n) (max peak k)

theorem Partial.then {src dst end_ : Machine} {p₁ p₂ c₁ c₂ : ℕ}
    (a : Partial src dst c₁ p₁) (b : Partial dst end_ c₂ p₂) :
    Partial src end_ (c₁+c₂) (max p₁ p₂) := by
  intro u n k hk
  rw [Nat.add_assoc,max_assoc]
  exact a _ _ _ (b _ _ _ hk)

theorem Partial.of_step (cur : src.reg 27=.ptr node) (nil_ : src.reg 29=.nil)
    (run : step.Runs src dst cost peak) : Partial src dst (cost+2) peak := by
  intro u n k hk
  have off : finished.target src=some false := by simp [finished,Comparison.target,cur,nil_]
  have full := Routine.until_step off run hk
  rwa [max_eq_right run.input_size,max_eq_right hk.input_size] at full

theorem Partial.done (run : Partial src dst cost peak)
    (nil_ : dst.reg 29=.nil) (stop : dst.reg 27=.nil) (cap : dst.size≤peak) :
    build.Runs src dst (cost+1) peak := by
  have on : finished.target dst=some true := by simp [finished,Comparison.target,stop,nil_]
  have full := run _ _ _ (Routine.until_done on)
  rwa [max_eq_left cap] at full

structure Entry (frame : Rows 6) (i : ℕ) (x y t : Word) : Prop where
  read : ∃r,frame.lookup i=some r ∧ r 0=x ∧ r 1=y ∧ r 2=t
structure Top (frame : Rows 6) (i node : ℕ) (previous base : Word) : Prop where
  read : ∃r,frame.lookup i=some r ∧ r 3=.ptr node ∧ r 4=previous ∧ r 5=base

def stamp (r : Slot.Row) (node : ℕ) (prev handle : Word) : Slot.Row :=
  Function.update (Function.update (Function.update r 3 (.ptr node)) 4 prev) 5 handle


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
