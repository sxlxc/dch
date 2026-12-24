module

public import DCH.Hull.ChartSlotPeelPostorderTip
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
variable {idx lhs rhs : ℕ}

def fetched (s : Machine) (lhs i j : ℕ) (prev : Word) :=
  ((((s.put 5 (s.reg 27)).put 36 (.ptr j)).put 10 (.ptr lhs)).put 4 (.ptr i)).put 10 prev

theorem unpack_runs (ok : Descent.Ready src H mate m frame)
    (cur : src.reg 28=.ptr rhs)
    (left : Top frame lhs i prev lo) (right : Top frame rhs j (.ptr lhs) hi) :
    let a := fetched src lhs i j prev
    (unpack.code 0).Runs src a 10 src.size ∧ Descent.Ready a H mate m frame := by
  obtain ⟨u,first,addr,link,_⟩ := left.read
  obtain ⟨v,second,addr',link',_⟩ := right.read
  have ev : unpack.exec src=some (fetched src lhs i j prev) := by
    simp [fetched,unpack,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,cur,
      frame_read ok first,frame_read ok second,addr,link,addr',link']
  exact ⟨(unpack.sound 0 ev).1,⟨ok.heap,ok.dis,ok.packed_,ok.release⟩⟩

def restored (u : Machine) := ((u.put 27 (u.reg 5)).put 28 (u.reg 10)).put 3 .nil

set_option maxRecDepth 4096 in
theorem run_fork (one : InstalledTree hs ranks d H l i A leftCash)
    (two : InstalledTree hs ranks d H r j B rightCash)
    (left : Present l) (right : Present r) (dis : Disjoint l.lines r.lines)
    (balanced : l.weight=r.weight)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H)
    (control : Control src (.ptr idx) (.ptr rhs))
    (cmd : Entry frame idx .nil w tail)
    (first : Top frame lhs i prev lo) (second : Top frame rhs j (.ptr lhs) hi) :
    let z := (BlockState.primary hs).join l r
    ∃u k J next f node Y fuel,step.Runs src u (938*z.time+112) (src.size+6*z.time) ∧
      Descent.Ready u J next k f ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Extends H J ∧ Retains frame f {idx} ∧
      Top f idx node prev .nil ∧ Control u tail (.ptr idx) ∧ u.reg 4=.ptr node ∧
      InstalledTree hs ranks d J z.ret node Y fuel ∧ Present z.ret ∧
      134*z.time+fuel≤leftCash+rightCash+1506*z.time+56000*(l.weight+r.weight) := by
  obtain ⟨start,ready_,test⟩ := open_cmd ok cmd control
  let a := src.put 0 .nil
  let b := fetched a lhs i j prev
  obtain ⟨reach,safe⟩ := unpack_runs ready_ control.stack first second
  obtain ⟨t,k,J,next,node,Y,fuel,go,issued,kept,alive,more,saved_,tree,top,present,due⟩ :=
    linked_pair_runs one two left right dis balanced safe closed rfl rfl
  let v := restored t
  have ev : restore.exec t=some v := rfl
  have cur : v.reg 27=.ptr idx := (saved_ 5 (by simp)).trans control.command
  have stack : v.reg 28=prev := saved_ 10 (by simp)
  have post_ : Descent.Ready v J next k frame :=
    ⟨issued.heap,issued.dis,issued.packed_,issued.release⟩
  obtain ⟨u,f,finish,_,post,ret,pushed,position,root⟩ :=
    commit_runs post_ cmd cur (node:=node) top
  have branch : isJoin.target a=some true := by simpa using test
  have joined : fork.Runs a v _ _ := Routine.seq_runs 0 reach
    (Routine.seq_runs 0 go (restore.sound 0 ev).1)
  have chosen := Routine.branch_runs (P:=fork) (Q:=tip) branch joined
  have run := Routine.seq_runs 0 start (Routine.seq_runs 0 chosen finish)
  have size : t.size≤src.size+6*((BlockState.primary hs).join l r).time := go.output_size
  have same : (src.put 0 .nil).size=src.size := rfl
  have link : (fetched (src.put 0 .nil) lhs i j prev).size=src.size := rfl
  have eq : v.size=t.size := rfl
  rw [same,link,eq] at run
  have payment : restore.cost=6 := by decide
  rw [stack] at pushed
  exact ⟨_,_,_,_,_,_,_,_,run.mono (by omega) (by omega),post,kept,alive,
    more,ret,pushed,position,root,tree,present,due⟩


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
