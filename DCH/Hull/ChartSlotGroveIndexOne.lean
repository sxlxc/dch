module

public import DCH.Hull.ChartSlotGroveIndexHop
import Mathlib.Tactic

/-! Read the nonempty side of the merger handle and follow one input anchor. -/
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

def handles : Script 16 9 := ops [.read 0 3 1,.read 1 3 4]
def select : Script 16 9 :=
  .branch (.equal 4 2) (.atom (.read 1 4 4)) (assign (.copy 4 4))
def install : Script 16 9 :=
  ops [.read 4 7 1,.write 0 2 9,.write 0 5 1,.read 0 1 0]
def step : Script 16 9 := .seq handles (.seq select (.seq install Wire.setGate))
def walk : Routine 16 9 := .repeatWhile Wire.gate 0 (step.code 0)

theorem select_exec (handle : s.reg 1=.ptr i) (zero : s.reg 2=.nil)
    (which : if s.reg 4=.nil then Wire.word s.heap i 4=some (.ptr j) else s.reg 4=.ptr j) :
    select.exec s=some (s.put 4 (.ptr j)) := by
  by_cases test : s.reg 4=.nil
  · rw [ite_eq_left test] at which
    obtain ⟨row,lk,eq⟩ := Option.map_eq_some_iff.mp which
    simp [select,Script.exec,Comparison.target,Atom.exec,handle,zero,test,lk,eq]
  rw [ite_eq_right test] at which
  simp [select,Script.exec,Comparison.target,Atom.exec,assign,Assignment.eval,zero,which]

theorem step_runs (on_ : Begun s (x::X))
    (chain : Merger.Physical.Chain s.heap 1 (x::X)) (way : Hop s.heap A B x) :
    ∃t,(step.code 0).Runs s t 19 s.size ∧ Wire.Fixed s t ∧ Begun t X ∧
      Scanned s.heap t.heap [x] ∧ Below t.heap A B [x] := by
  obtain ⟨i,j,tag,handle,link,which,e,y,hy,pt,slot⟩ := way
  obtain ⟨a,ra,first⟩ := Option.map_eq_some_iff.mp handle
  obtain ⟨b,rb,second⟩ := Option.map_eq_some_iff.mp link
  obtain ⟨c,rc,third⟩ := Option.map_eq_some_iff.mp slot
  have arg : s.reg 0=.ptr x.addr := on_.1
  have live : x.addr∈s.heap.keys := read_live handle
  have next : Wire.word s.heap x.addr 1=some (head X) := by
    obtain ⟨row,lk,_,tail,_⟩ := chain
    exact Option.map_eq_some_iff.mpr ⟨row,lk,tail⟩
  let a₁ := (s.put 1 (.ptr i)).put 4 tag
  let b₁ := a₁.put 4 (.ptr j)
  let c₁ := b₁.put 1 (.ptr y.addr)
  let d₁ : Store 16 9 := ⟨c₁.reg,setField s.heap x.addr 2 (s.reg 9)⟩
  let e₁ : Store 16 9 := ⟨c₁.reg,marked s.heap x.addr (s.reg 9) (.ptr y.addr)⟩
  let f₁ := e₁.put 0 (head X)
  have fetch : handles.exec s=some a₁ := by
    simp [handles,ops,Script.exec,Atom.exec,arg,ra,first,rb,second,Store.put,a₁]
  have choose : select.exec a₁=some b₁ := select_exec rfl on_.2.1 which
  have one : (Atom.read 4 7 1).exec b₁=some c₁ := by
    simp [Atom.exec,show b₁.reg 4=.ptr j from rfl,
      show b₁.heap.lookup j=some c from rc,third,c₁]
  have two : (Atom.write 0 2 9).exec c₁=some d₁ := by
    simp [Atom.exec,show c₁.reg 0=.ptr x.addr from arg,show c₁.heap.lookup x.addr=some a from ra,
      show c₁.reg 9=s.reg 9 from rfl,d₁,setField,ra]
    rfl
  have three : (Atom.write 0 5 1).exec d₁=some e₁ := by
    simp [Atom.exec,show c₁.reg 0=.ptr x.addr from arg,
      show c₁.reg 1=.ptr y.addr from rfl,d₁,e₁,setField,Wire.marked,ra]
  have scan : Scanned s.heap e₁.heap [x] := Scanned.put live y (s.reg 9)
  obtain ⟨row,lk,tail⟩ := Option.map_eq_some_iff.mp
    ((scan.2.2 _ _ (by decide) (by decide)).trans next)
  have four : (Atom.read 0 1 0).exec e₁=some f₁ := by
    simp [Atom.exec,show e₁.reg 0=.ptr x.addr from arg,lk,tail,f₁]
  have set : install.exec b₁=some f₁ := by
    simp only [install,ops,Script.exec,one,two,three,four,Option.bind_some]
  have call : step.exec s=some (f₁.put 3 (Wire.gateBit (head X))) := by
    rw [step,Script.exec,fetch,Option.bind_some,Script.exec,choose,Option.bind_some,
      Script.exec,set,Option.bind_some]
    exact Wire.gate_exec f₁ on_.2.1
  refine ⟨_,(step.sound 0 call).1.mono (by decide) le_rfl,?_,⟨rfl,on_.2.1,rfl⟩,scan,?_⟩
  · intro i hi
    simp [f₁,e₁,c₁,b₁,a₁,Store.put,
      Function.update_of_ne (show i≠0 by omega),Function.update_of_ne (show i≠1 by omega),
      Function.update_of_ne (show i≠3 by omega),Function.update_of_ne (show i≠4 by omega)]
  intro z hz
  rw [List.mem_singleton] at hz
  subst z
  refine ⟨e,y,hy,pt,?_⟩
  change Wire.word (marked s.heap x.addr _ _) x.addr 5=_
  rw [marked_read live]
  simp

end Index
end Operand
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
