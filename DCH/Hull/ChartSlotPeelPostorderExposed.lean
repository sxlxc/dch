module

public import DCH.Hull.ChartSlotPeelPostorderEncode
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
open LinkedState (Many Legal outputLength search)
open LinkedState (Exposed)

theorem convex (hs : Merger.Spec op rep φ C)
    (len : ps.length=2^(n+1)) (nd : ps.Nodup) (convex : Exposed ps.toFinset)
    (once : qs.Nodup) (inside : qs.toFinset⊆ps.toFinset) :
    ∃frame addr i j, Tape frame addr (n+1) ps i .nil j frame.keys ∧
      frame.keys.card+1=2*ps.length ∧
      ∃f d node,∃a b : LinkedState hs ∅ d f node,∃cost peak work cap,
        build.Runs (start frame i) a.mem cost peak ∧
        a.mem.reg 4=.ptr node ∧ a.lines=ps.toFinset ∧
        Returned a.mem.heap addr d ps ∧ Returned b.mem.heap addr d ps ∧
        Many hs ∅ d f node a qs b work cap ∧ b.lines=ps.toFinset\qs.toFinset ∧
        cost+work+b.funds+13144*outputLength ps.toFinset qs+7700*qs.length+400*max peak cap ≤
          costBound (BlockState.primary hs).factor ps.length := by
  obtain ⟨frame,addr,i,j,tape⟩ := exists_tape nd len
  obtain ⟨legal,free⟩ := convex.order once inside
  obtain ⟨f,d,node,a,b,cost,peak,work,cap,issued,root,before,returned,_,sequence,after_,paid⟩ :=
    history hs tape nd legal
  rw [free,mul_zero,add_zero] at paid
  refine ⟨frame,addr,i,j,tape,tape.count.2,f,d,node,a,b,cost,peak,work,cap,issued,
    root,before,?_,?_,sequence,after_,paid⟩
  · intro x hx
    obtain ⟨r,h,v⟩ := returned x hx
    exact ⟨_,frame_read a.ready h,v⟩
  intro x hx
  obtain ⟨r,h,v⟩ := returned x hx
  exact ⟨_,frame_read b.ready h,v⟩


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
