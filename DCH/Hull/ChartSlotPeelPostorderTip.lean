module

public import DCH.Hull.ChartSlotPeelPostorderResume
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
theorem open_cmd {x y : Word} (ok : Descent.Ready src H mate m frame)
    (cmd : Entry frame i x y tail)
    (control : Control src (.ptr i) prev) :
    let a := src.put 0 x
    (Atom.read 27 0 0).code.Runs src a 1 src.size ∧ Descent.Ready a H mate m frame ∧
      isJoin.target a=some (decide (x=.nil)) := by
  obtain ⟨r,hit,eq,_,_⟩ := cmd.read
  have ev : (Atom.read 27 0 0).exec src=some (src.put 0 x) := by
    simp [Atom.exec,control.command,frame_read ok hit,eq]
  exact ⟨(Atom.sound ev).1,⟨ok.heap,ok.dis,ok.packed_,ok.release⟩,by
    simp [isJoin,Comparison.target,Store.put,control.zero]⟩

set_option maxRecDepth 4096 in
theorem run_tip (hs : Merger.Spec op rep φ C) (d : JoinDelete.Physical.Directory)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H) (old : ranks⊆H.keys)
    (control : Control src (.ptr i) prev)
    (cmd : Entry frame i (.scalar p.1) (.scalar p.2) tail) :
    ∃u k J next f node base slot,step.Runs src u 350 (src.size+6) ∧
      Descent.Ready u J next k f ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Extends H J ∧ Retains frame f {i} ∧
      Top f i node prev (.ptr base) ∧ Control u tail (.ptr i) ∧
      u.reg 4=.ptr node ∧ InstalledTree hs ranks (withLeaf d p node base slot) J
        ((BlockState.primary hs).singleton p).ret node [⟨slot,base,p⟩] 0 := by
  obtain ⟨first,_,test⟩ := open_cmd ok cmd control
  obtain ⟨r,hit,_,y,_⟩ := cmd.read
  let a := src.put 0 (.scalar p.1)
  let b := a.put 1 (.scalar p.2)
  have second : (Atom.read 27 1 1).exec a=some b := by
    simp [a,b,Store.put,Atom.exec,control.command,frame_read ok hit,y]
  have entered : Descent.Ready b H mate m frame := ⟨ok.heap,ok.dis,ok.packed_,ok.release⟩
  obtain ⟨t,k,J,next,node,base,slot,go,issued,kept,alive,more,_,tree,top,handle,_,_,cur,stack⟩ :=
    FreshSlot.single_runs hs d entered closed old (p:=p) rfl rfl
  let v := t.put 4 (t.reg 22)
  have cp : (Atom.assignment (.copy 22 4)).exec t=some v := rfl
  have safe : Descent.Ready v J next k frame :=
    ⟨issued.heap,issued.dis,issued.packed_,issued.release⟩
  obtain ⟨u,f,finish,_,post,ret,pushed,position,root⟩ :=
    commit_runs safe cmd (cur.trans control.command) (node:=node) top
  have branch : isJoin.target a=some false := by simpa using test
  have leaf : tip.Runs a v _ _ := Routine.seq_runs 0 (Atom.sound second).1
    (Routine.seq_runs 0 go (Atom.sound cp).1)
  have chosen := Routine.branch_runs (P:=fork) (Q:=tip) branch leaf
  have run := Routine.seq_runs 0 first (Routine.seq_runs 0 chosen finish)
  have size := go.output_size
  have same : a.size=src.size ∧ b.size=src.size ∧ v.size=t.size := ⟨rfl,rfl,rfl⟩
  have state : v.reg 28=prev := stack.trans control.stack
  have actual : v.reg 3=.ptr base := handle
  rw [state,actual] at pushed
  exact ⟨_,_,_,_,_,_,_,_,run.mono (by omega) (by omega),post,kept,alive,
    more,ret,pushed,position,root,tree⟩


end Postorder
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
