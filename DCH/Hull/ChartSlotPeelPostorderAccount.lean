module

public import DCH.Hull.ChartSlotPeelPostorderTape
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
def budget (c n : ℕ) : ℕ := (4710*c+57000)*(n+1)*2^n

def Paid (hs : Merger.Spec op rep φ C) (n : ℕ) (b : Block rep) (funds cost peak entry : ℕ) :=
  cost+funds+4710*(BlockState.primary hs).bank b+400*peak≤
    budget (BlockState.primary hs).factor n+400*entry

theorem Paid.singleton (hs : Merger.Spec op rep φ C) (p : Point) (a : ℕ) :
    Paid hs 0 ((BlockState.primary hs).singleton p).ret 0 352 (a+6) a := by
  have price := (BlockState.primary hs).leaf_cost p
  unfold Paid budget
  simp only [pow_zero,mul_one]
  omega

theorem Paid.combine {a b c u v x y fuel : ℕ}
    (one : Paid hs n l leftCash x u a) (two : Paid hs n r rightCash y v b)
    (sizes : a≤u ∧ b≤u ∧ b≤v ∧ c≤v)
    (w : l.weight=2^n) (w' : r.weight=2^n)
    (due : let z := (BlockState.primary hs).join l r
           134*z.time+fuel≤leftCash+rightCash+1506*z.time+56000*(l.weight+r.weight)) :
    let z := (BlockState.primary hs).join l r
    Paid hs (n+1) z.ret fuel (x+y+(938*z.time+112+2)) (max (max u v) (c+6*z.time)) a := by
  let f := (BlockState.primary hs).factor
  let z := (BlockState.primary hs).join l r
  have bank : z.time+(BlockState.primary hs).bank z.ret≤(BlockState.primary hs).bank l+
      (BlockState.primary hs).bank r+f*(l.weight+r.weight) :=
    (BlockState.primary hs).join_cost l r
  have cap : max (max u v) (c+6*z.time)+b≤u+v+6*z.time := by
    omega
  have more : budget f (n+1)=budget f n+budget f n+
      4710*(f*(l.weight+r.weight))+57000*(l.weight+r.weight) := by
    rw [w,w',budget,budget,pow_succ]
    ring
  have pos : 0<l.weight := by rw [w];positivity
  unfold Paid at *
  dsimp only at due ⊢
  rw [more]
  dsimp only [z,f] at bank cap ⊢
  linarith only [pos,one,two,bank,due,cap]


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
