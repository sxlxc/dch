module

public import DCH.Hull.ChartSlotPeelPostorderScale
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
theorem build_runs (hs : Merger.Spec op rep φ C)
    (tape : Tape frame addr (n+1) ps i .nil j frame.keys) (nd : ps.Nodup) :
    ∃f d node,∃a : LinkedState hs ∅ d f node,∃cost peak,
      build.Runs (start frame i) a.mem cost peak ∧
      a.mem.reg 4=.ptr node ∧ a.lines=ps.toFinset ∧
      Returned f addr d ps ∧ f.keys=frame.keys ∧
      cost+a.funds+400*peak≤costBound (BlockState.primary hs).factor ps.length := by
  let d : JoinDelete.Physical.Directory := ⟨fun _=>0,fun _=>0,fun _=>none⟩
  obtain ⟨start_,closed,ctrl⟩ := start_ok frame i
  obtain ⟨u,k,J,next,f,e,b,node,Y,fuel,_,c,r,trace,_,cap,ok,
    _,alive,_,held,_,end_,root,tree,_,points,amount,_,returns,pay⟩ :=
    run hs d start_ closed (Finset.empty_subset _) ctrl tape nd
  let a : LinkedState hs ∅ e f node :=
    ⟨u,b,Y,fuel,J,next,k,tree,ok,alive,by
      rw [amount,pow_succ]
      have h : 0<2^n := by positivity
      omega⟩
  exact ⟨f,e,node,a,_,_,trace.done end_.zero end_.command cap,root,points,
    returns,held.same,pay.input tape rfl⟩

theorem history (hs : Merger.Spec op rep φ C)
    (tape : Tape frame addr (n+1) ps i .nil j frame.keys) (nd : ps.Nodup)
    (legal : Legal ps.toFinset qs) :
    ∃f d node,∃a b : LinkedState hs ∅ d f node,∃cost peak work cap,
      build.Runs (start frame i) a.mem cost peak ∧
      a.mem.reg 4=.ptr node ∧ a.lines=ps.toFinset ∧
      Returned f addr d ps ∧ f.keys=frame.keys ∧
      Many hs ∅ d f node a qs b work cap ∧ b.lines=ps.toFinset\qs.toFinset ∧
      cost+work+b.funds+13144*outputLength ps.toFinset qs+7700*qs.length+400*max peak cap ≤
        costBound (BlockState.primary hs).factor ps.length+2240*search ps.toFinset qs := by
  obtain ⟨f,d,node,a,cost,peak,issued,root,points,returns,rows,payment⟩ :=
    build_runs hs tape nd
  obtain ⟨b,work,cap,calls⟩ := a.sequence (points.symm ▸ legal)
  refine ⟨f,d,node,a,b,cost,peak,work,cap,issued,root,points,returns,rows,calls,?_,?_⟩
  · rw [calls.result.1,points]
  have pay := calls.bill
  rw [points] at pay
  have inside := issued.output_size
  have bounded := calls.start
  rcases le_total peak cap with h|h
  · rw [max_eq_right h];omega
  rw [max_eq_left h];omega


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
