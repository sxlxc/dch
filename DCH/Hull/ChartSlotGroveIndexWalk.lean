module

public import DCH.Hull.ChartSlotGroveIndexOne
import Mathlib.Tactic

/-! Wiring via private occurrence anchors costs twenty-one steps per report and constant overhead. It skips all untouched input intervals. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ}


namespace Prepare
open JoinDelete.Physical.ForkPath (Packet)
open Merger.Physical (head Chain)
open JoinDelete.Physical.ForkPath.Borrowed.Compact.Zig.Trim (Receipt)

variable {v : Layer hs ranks d p H} {s t u : Store 16 9} {skipped : List Point} {loc : Point → ℕ}

open SingletonEdit.Upper (side)
open JoinDelete.Physical.ReplyCopy (Passed)
variable {b : Store 16 9} {name : Point → ℕ}

local notation "report_" => (packet v.lines p)
local notation "input_" => (packet v.chosen.lines p)

open SingletonEdit (Counted)
open SingletonEdit.Upper (scope)
open SingletonEdit.Patch (Installed)
open Merger.Physical.SourceSplice (build_chain Chain.hasPayload firstWord ptr headAddr)
open Merger.Physical.SharedHandle (base_copy)

variable {pre post Xs Ys : List Merger.Physical.Cell} {ls : List Point}

open Merger.Physical.BridgeCode (Script Atom ops)
variable {Y E F : List Merger.Physical.Cell}


namespace Operand
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




open JoinDelete.Physical
open JoinDelete.Physical.ForkPath.Borrowed
open JoinDelete (inputsAt)
open Merger.Physical (Base)


local notation "left_" => (v.leftBlock.lines.erase p)
local notation "right_" => (v.rightBlock.lines.erase p)

namespace Index

open Merger.Physical.SharedHandle (Owners)
open Merger.Physical.SharedHandle.Creation (Ready)
open Merger.Physical.SharedHandle.Alignment (Item)
open Merger.Physical.BridgeCode (assign)
open Wire (Fixed Begun Scanned)
variable {m : FingerTree.Code.Memory} {I : Merger.Inputs} {entries : List Merger.Physical.SharedHandle.Alignment.Item}
    {P Q : List Vertex}

theorem walk_runs (on_ : Begun s X) (chain : Merger.Physical.Chain s.heap 1 X)
    (all_ : ∀x∈X,Hop s.heap A B x) :
    ∃t,walk.Runs s t (21*X.length+1) s.size ∧ Wire.Fixed s t ∧
      Scanned s.heap t.heap X ∧ Below t.heap A B X := by
  induction X generalizing s with
  | nil =>
    have halt : Wire.gate.target s=some false := by
      rw [Wire.gate,Comparison.target,on_.2.1,on_.2.2];rfl
    exact ⟨s,Routine.while_done halt,fun _ _ => rfl,Scanned.same _,by simp [Below]⟩
  | cons x X ih =>
    have go : Wire.gate.target s=some true := by
      rw [Wire.gate,Comparison.target,on_.2.1,on_.2.2];rfl
    obtain ⟨u,one,kept,ready,early,placed⟩ :=
      step_runs on_ chain (all_ x List.mem_cons_self)
    obtain ⟨t,loop,fixed,more,written⟩ := ih ready (early.path chain.tail)
      (fun y hy => (all_ y (.tail _ hy)).copy early)
    have size : u.size=s.size := congrArg Finset.card early.1
    refine ⟨t,(Routine.while_step (reg:=0) go one loop).mono (by simp;omega) (by omega),
      kept.trans fixed,early.append more,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|later
    · obtain ⟨d,z,hz,pt,slot⟩ := placed _ List.mem_cons_self
      refine ⟨d,z,hz,pt,?_⟩
      unfold Wire.word FingerTree.Code.read
      rw [more.2.1 _ (List.nodup_cons.mp chain.nodup).1]
      exact slot
    exact written y later

def start : Script 16 9 := .seq
  (ops [.assignment (.copy 0 10),.assignment (.copy 15 9),.assignment (.clear 2)]) Wire.setGate

def traverse : Routine 16 9 :=
  .seq 0 (start.code 0) (.seq 0 walk (restore.code 0))

theorem traverse_runs (low : Lower v s t skipped loc)
    (part : Piece d t.heap report_ (t.reg 0) X loc)
    (paths : ∀x∈X,Hop t.heap A B x) :
    ∃u,traverse.Runs t u (21*(report_).length+13) t.size ∧ Lower v s u skipped loc ∧
      Piece d u.heap report_ (u.reg 0) X loc ∧ Below u.heap A B X ∧ Scanned t.heap u.heap X := by
  let a := ((t.put 10 (t.reg 0)).put 9 (t.reg 15)).put 2 .nil
  let b := a.put 3 (Wire.gateBit (t.reg 0))
  have first : (ops [.assignment (.copy 0 10),.assignment (.copy 15 9),
      .assignment (.clear 2)]).exec t=some a := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,Store.put,a]
  have init : start.exec t=some b := by
    rw [start,Script.exec,first];exact Wire.gate_exec a rfl
  have go := (start.sound 0 init).1
  obtain ⟨z,act,fixed,frame,below⟩ := walk_runs (s:=b)
    ⟨part.front,rfl,congrArg Wire.gateBit part.front⟩ part.chain paths
  let u := z.put 0 (t.reg 0)
  have cmd : restore.exec z=some u := by
    have arg : z.reg 10=t.reg 0 := fixed _ (by decide)
    simp [restore,Script.exec,Atom.exec,Assignment.eval,u,arg]
  have scan : Scanned t.heap u.heap X := frame
  have save : Saved t u := ⟨fixed 12 (by decide),fixed 13 (by decide),
    fixed 14 (by decide),fixed 15 (by decide)⟩
  have len : X.length=(report_).length := by
    simpa using congrArg List.length part.order
  refine ⟨u,(Routine.seq_runs 0 go (Routine.seq_runs 0 act (restore.sound 0 cmd).1)).mono ?_
    (max_le le_rfl (max_le go.output_size (act.output_size.trans go.output_size))),
    changed low part scan save rfl,
    ⟨part.front,scan.path part.chain,part.order,part.base,
      fun x hx => (scan.2.2 _ _ (by decide) (by decide)).trans (part.ref x hx)⟩,below,scan⟩
  rw [len]
  change 9+1+(21*(report_).length+1+1+1)≤_
  omega

open RecordFields

theorem growing : Growing traverse :=
  (script_effect true _ _).seq (((script_effect true _ _).loop _ _).seq
    (script_effect true _ _) _) _

end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
