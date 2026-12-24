module

public import DCH.Hull.ChartSlotGroveOperandCarry
public import DCH.Hull.ChartSlotWireJoin
import Mathlib.Tactic

/-! Open both post-deletion child threads, read the first lower report row and enter the existing monotone wire pass. -/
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

def init : Script 16 9 := .seq
  (ops [.assignment (.copy 0 10),.read 15 3 1,.read 1 1 1,.read 15 4 8,.read 8 1 8,
    .assignment (.copy 15 9),.assignment (.clear 2)]) Wire.setGate

def restore : Script 16 9 := .atom (.assignment (.copy 10 0))

def traverse : Routine 16 9 :=
  .seq 0 (init.code 0) (.seq 0 Wire.walk (restore.code 0))

theorem ordering (part : Piece d t.heap report_ (t.reg 0) X loc) : Wire.Ordered X := by
  have sorted := upperChain_increasing (v.lines.erase p)
  have order : (report_).Pairwise (fun a b => a.1 < b.1) :=
    sorted.filter _
  rw [←part.order,List.pairwise_map] at order
  exact order

theorem init_runs (old : Dormant v s.heap w)
    (passed : Passed s v.y.addr v.x.addr v.child w (head v.pair.fork.lower))
    (low : Lower v s t skipped loc) (current : Access v t A B)
    (part : Piece d t.heap report_ (t.reg 0) X loc) :
    ∃a,(init.code 0).Runs t a 17 t.size ∧ Saved t a ∧ a.heap=t.heap ∧
      a.reg 9=.ptr v.child ∧ a.reg 10=t.reg 0 ∧ Wire.Ready a (pair A B) X := by
  obtain ⟨z,_,out⟩ := low.outcome
  obtain ⟨_,_,stored,_⟩ := out.resident
  rw [v.lower.2.1] at stored
  have align_ := positions stored current part
  have arg := low.saved.2.2.2.trans passed.level
  have level := lower_copy old low (v.pair.header (i:=v.child) (by simp))
    (fun hi => header_private v (by simp) (List.mem_append_left _ hi))
  have child := level.trans old.lowerLevel.data
  obtain ⟨l,ll,first⟩ := Option.map_eq_some_iff.mp (Wire.thread_head current.lhs)
  obtain ⟨r,rr,last⟩ := Option.map_eq_some_iff.mp (Wire.thread_head current.rhs)
  let a := (((((t.put 10 (t.reg 0)).put 1 (head A)).put 8 (head B)).put 9
    (.ptr v.child)).put 2 .nil)
  let b := a.put 3 (Wire.gateBit (t.reg 0))
  have ev : (ops [.assignment (.copy 0 10),.read 15 3 1,.read 1 1 1,.read 15 4 8,.read 8 1 8,
      .assignment (.copy 15 9),.assignment (.clear 2)]).exec t=some a := by
    have left : JoinLevel.header v.pair.fork.childDir v.leftNode v.rightNode v.pair.fork.lower 3=.ptr v.leftNode := rfl
    have right : JoinLevel.header v.pair.fork.childDir v.leftNode v.rightNode v.pair.fork.lower 4=.ptr v.rightNode := rfl
    simp [ops,Script.exec,Atom.exec,Assignment.eval,arg,child,left,right,ll,rr,
      a,Store.put,first,last,Wire.cursor]
  have run : init.exec t=some b := by
    rw [init,Script.exec,ev];exact Wire.gate_exec a rfl
  refine ⟨b,(init.sound 0 run).1,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,⟨part.front,rfl,
    congrArg Wire.gateBit part.front⟩,?_,?_,Wire.sorted_pair current.left current.right,
    part.chain,ordering part,align_⟩
  · intro d;cases d <;> rfl
  intro d;cases d
  · exact current.lhs.cells
  · exact current.rhs.cells

theorem growing : RecordFields.Growing traverse :=
  (RecordFields.script_effect true _ _).seq (Wire.growing_walk.seq (RecordFields.script_effect true _ _) _) _

end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
