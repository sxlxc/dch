module

public import DCH.Hull.ChartSlotWireMountedTables
public import DCH.Hull.ChartSlotWireJoin
public import DCH.Merger.Machine.RetainedHistory
import Mathlib.Tactic

/-! Set one private shell's anchor by advancing two parallel cursors. -/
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

/-- Every private source occurrence carries one pointer into its public operand.
    Source field seven is separate from thread fields one and eight. -/
def Anchors (H : Rows 9) (P Q A B : List Vertex) :=
  ∀e,∀x∈pair P Q e,∃y∈pair A B e,y.point=x.point ∧ Wire.word H x.addr 7=some (.ptr y.addr)

namespace Write
abbrev ids (X : List Vertex) := X.map Merger.Physical.Cell.addr
open Merger.Physical.BridgeCode (assign)
abbrev LocalStore := Store 10 9
variable {a b c₀ : LocalStore}
structure Changes (H K : Rows 9) (X : List Vertex) : Prop where
  keys : K.keys=H.keys
  other : ∀i,i∉ids X → K.lookup i=H.lookup i
  field : ∀i f,f≠7 → Wire.word K i f=Wire.word H i f

theorem Changes.cons (one : Changes H J [x]) (tail : Changes J K X) :
    Changes H K (x::X) := by
  refine ⟨tail.keys.trans one.keys,?_,fun i f ne => (tail.field i f ne).trans (one.field i f ne)⟩
  intro i off
  simp only [ids,List.map_cons,List.mem_cons,not_or] at off
  exact (tail.other i off.2).trans (one.other i (by simp [ids,off.1]))

theorem Changes.put (live : x.addr∈H.keys) (w : Word) : Changes H (setField H x.addr 7 w) [x] := by
  refine ⟨set_keys _ _ _ _,?_,?_⟩
  · intro i off
    obtain ⟨row,lk⟩ := Finmap.mem_iff.mp live
    simp only [setField,lk]
    exact Finmap.lookup_insert_of_ne _ (by simpa [ids] using off)
  intro i f ne
  unfold Wire.word
  rw [set_read live]
  simp [ne]

def Aligned (H : Rows 9) (X Y : List Vertex) :=
  ∀x∈X,∃y∈Y,y.point=x.point ∧ Wire.word H x.addr 7=some (.ptr y.addr)

def Hold (a b : LocalStore) :=
  b.reg 0=a.reg 0 ∧ b.reg 1=a.reg 1 ∧ b.reg 9=a.reg 9

def flag : Script 10 9 := .branch (.equal 2 3) (assign (.constant 1 4)) (assign (.clear 4))
def loopGuard : Comparison 10 := .equal 3 4
def markOne : Script 10 9 := .seq (ops [.write 2 7 8,.read 2 1 2,.read 8 1 8]) flag
def markAll : Routine 10 9 := .repeatWhile loopGuard 0 (markOne.code 0)
def init : Script 10 9 := .seq (ops [.assignment (.copy 1 2),.assignment (.clear 3)]) flag
def bind : Routine 10 9 := .seq 0 (init.code 0) markAll

def At (a : LocalStore) (lo hi : Word) :=
  a.reg 2=lo ∧ a.reg 8=hi ∧ a.reg 3=.nil ∧ a.reg 4=Wire.gateBit lo

theorem flag_exec (zero : a.reg 3=.nil) :
    flag.exec a=some (a.put 4 (Wire.gateBit (a.reg 2))) := by
  by_cases test : a.reg 2=.nil <;>
    simp [flag,Script.exec,assign,Atom.exec,Comparison.target,Assignment.eval,zero,test,Wire.gateBit]

theorem markOne_runs (arg : At a (.ptr x.addr) (.ptr y.addr))
    (left : Wire.word a.heap x.addr 1=some lo) (right : Wire.word a.heap y.addr 1=some hi) :
    ∃b,(markOne.code 0).Runs a b 9 a.size ∧ Hold a b ∧ At b lo hi ∧ Changes a.heap b.heap [x] ∧
      Wire.word b.heap x.addr 7=some (.ptr y.addr) := by
  have live := read_live left
  have edit := Changes.put (x:=x) live (.ptr y.addr)
  let m : LocalStore := ⟨a.reg,setField a.heap x.addr 7 (.ptr y.addr)⟩
  let n := m.put 2 lo
  let z := n.put 8 hi
  obtain ⟨row,lookup⟩ := Finmap.mem_iff.mp live
  obtain ⟨p,lp,rp⟩ := Option.map_eq_some_iff.mp ((edit.field _ _ (by decide)).trans left)
  obtain ⟨q,lq,rq⟩ := Option.map_eq_some_iff.mp ((edit.field _ _ (by decide)).trans right)
  have one : (Atom.write 2 7 8).exec a=some m := by
    simp [Atom.exec,arg.1,lookup,arg.2.1,m,setField]
  have two : (Atom.read 2 1 2).exec m=some n := by
    simp [Atom.exec,show m.reg 2=.ptr x.addr from arg.1,show m.heap.lookup x.addr=some p from lp,rp,n]
  have three : (Atom.read 8 1 8).exec n=some z := by
    simp [Atom.exec,show n.reg 8=.ptr y.addr from arg.2.1,show n.heap.lookup y.addr=some q from lq,rq,z]
  have ev : markOne.exec a=some (z.put 4 (Wire.gateBit lo)) := by
    simp only [markOne,ops,Script.exec,one,two,three,Option.bind_some]
    exact flag_exec (a:=z) arg.2.2.1
  refine ⟨_,(markOne.sound 0 ev).1,⟨rfl,rfl,rfl⟩,⟨rfl,rfl,arg.2.2.1,rfl⟩,edit,?_⟩
  change FingerTree.Code.read (setField a.heap x.addr 7 (.ptr y.addr)) _ _=_
  rw [set_read live];simp

end Write

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
