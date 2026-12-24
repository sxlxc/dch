module

public import DCH.Hull.ChartSlotPeelPostorderRuns
public import DCH.Hull.ChartSlotPeelMintPair
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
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
variable {idx lhs rhs : ℕ} {cells used : Finset ℕ} {addr : Point → ℕ}
    {e_ : JoinDelete.Physical.Directory}
theorem Tape.count (tape : Tape frame addr n ps i tail j cells) :
    ps.length=2^n ∧ cells.card+1=2*ps.length := by
  induction tape with
  | tip => simp
  | fork _ _ dis fresh _ left right =>
    rw [List.length_append,Finset.card_insert_of_notMem fresh,
      Finset.card_union_of_disjoint dis,pow_succ]
    omega

theorem Tape.height (tape : Tape frame addr n ps i tail j cells) :
    Nat.log 2 ps.length=n := by rw [tape.count.1,Nat.log_pow (by decide)]

def start (frame : Rows 6) (i : ℕ) : Machine :=
  ⟨fun j => if j=27 then .ptr i else .nil,frame⟩

theorem start_ok (frame : Rows 6) (i : ℕ) :
    Descent.Ready (start frame i) ∅ (fun _ => 0) ∅ frame ∧ Lift.Closed ∅ ∧
      Control (start frame i) (.ptr i) .nil := by
  obtain ⟨ok,closed⟩ := FreshSlot.blank (0,0) (0,0)
  exact ⟨⟨by simp [start],Finmap.disjoint_empty _,Packed.empty _,ok.release⟩,
    closed,rfl,rfl,rfl⟩

def costBound (f len : ℕ) : ℕ := (4710*f+58000)*(Nat.log 2 len+1)*len

private theorem reserve_cells (n f v w : ℕ) (t : w+1=2*2^n) :
    budget f n+400*w+1≤(4710*f+58000)*(n+1)*2^n+v := by
  unfold budget
  have a : 0<2^n := by positivity
  have c : 0≤n*2^n := Nat.zero_le _
  linarith only [a,c,t,Nat.zero_le v]

theorem Paid.input (invoice : Paid hs n l funds cost peak (start frame i).size)
    (tape : Tape frame addr n ps i tail j cells) (exact_ : frame.keys=cells) :
    cost+1+funds+400*peak≤costBound (BlockState.primary hs).factor ps.length := by
  have size : (start frame i).size=cells.card := congrArg Finset.card exact_
  unfold Paid at invoice
  rw [size] at invoice
  have cn := tape.count.2
  rw [tape.count.1] at cn
  have room := reserve_cells n (BlockState.primary hs).factor 0 cells.card cn
  rw [costBound,tape.height,tape.count.1]
  omega


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
