module

public import DCH.Hull.ChartSlotGroveLinkPass
import Mathlib.Tactic

/-! Both owner words and the downward link are installed on the original returned occurrence rows. -/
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


namespace ReturnLinks
open Merger.Physical.SourceSplice (setField set_keys set_read Links nextAt nextAt_head links_append lastWord_head)
open Wire (marked Scanned marked_read)
open Merger.Physical.SharedHandle.Retained (read_live)

variable {c : Store 16 9} {lo hi : Word}




abbrev ids (X : List Merger.Physical.Cell) := X.map Merger.Physical.Cell.addr

structure Cursor (s : Store 16 9) (child root : ℕ) (lo hi end_ : Word) : Prop where
  low : s.reg 3=lo
  high : s.reg 2=hi
  stop : s.reg 1=end_
  child_ : s.reg 5=.ptr child
  root_ : s.reg 4=.ptr root
  one : s.reg 6=.scalar 1
  on_ : s.reg 7=flagWord hi end_

def Fixed (s t : Store 16 9) := ∀i : Fin 16,i∈[0,1,4,8,11,15] → t.reg i=s.reg i

theorem Fixed.trans (a : Fixed s t) (b : Fixed t u) : Fixed s u :=
  fun _ h => (b _ h).trans (a _ h)

theorem next_runs {end_ : Word}
    (arg : Cursor s child root (.ptr x.addr) (.ptr y.addr) end_)
    (left : Wire.word s.heap x.addr 1=some lo)
    (right : Wire.word s.heap y.addr 1=some hi) (ne : x.addr≠y.addr) :
    ∃t,(next.code 0).Runs s t 13 s.size ∧ Fixed s t ∧ Scanned s.heap t.heap [x,y] ∧
      aligned t.heap x y child root ∧ t.heap=mark s.heap x y child root ∧ Cursor t child root lo hi end_ := by
  have lx := read_live left
  have ly := read_live right
  obtain ⟨scan,at_⟩ := placed (child:=child) (root:=root) lx ly ne
  let k := marked s.heap y.addr (.ptr root) (.ptr x.addr)
  let m : Store 16 9 := ⟨s.reg,setField s.heap y.addr 2 (.ptr root)⟩
  let n : Store 16 9 := ⟨s.reg,k⟩
  let a : Store 16 9 := ⟨s.reg,mark s.heap x y child root⟩
  let b := a.put 2 hi
  let c := b.put 3 lo
  obtain ⟨row,lk⟩ := Finmap.mem_iff.mp ly
  have live : x.addr∈k.keys := by simp [k,Wire.marked,set_keys,lx]
  obtain ⟨z,rz⟩ := Finmap.mem_iff.mp live
  obtain ⟨h,rh,jump⟩ := Option.map_eq_some_iff.mp
    ((scan.2.2 _ 1 (by decide) (by decide)).trans right)
  obtain ⟨l,rl,fall⟩ := Option.map_eq_some_iff.mp
    ((scan.2.2 _ 1 (by decide) (by decide)).trans left)
  have one : (Atom.write 2 2 4).exec s=some m := by simp [Atom.exec,arg.high,lk,arg.root_,m,setField]
  have two : (Atom.write 2 5 3).exec m=some n := by
    simp [Atom.exec,arg.high,lk,arg.low,m,n,k,Wire.marked,setField]
  have three : (Atom.write 3 2 5).exec n=some a := by
    change (Atom.write 3 2 5).exec n=some ⟨s.reg,setField k x.addr 2 (.ptr child)⟩
    simp [Atom.exec,n,arg.low,rz,arg.child_,setField]
  have four : (Atom.read 2 1 2).exec a=some b := by
    simp [Atom.exec,show a.reg 2=.ptr y.addr from arg.high,
      show a.heap.lookup y.addr=some h from rh,jump,b]
  have five : (Atom.read 3 1 3).exec b=some c := by
    simp [Atom.exec,show b.reg 3=.ptr x.addr from arg.low,
      show b.heap.lookup x.addr=some l from rl,fall,c]
  have ev : next.exec s=some (c.put 7 (flagWord hi end_)) := by
    simp only [next,ops,Script.exec,one,two,three,four,five,Option.bind_some]
    have same : c.reg 1=end_ := arg.stop
    rw [←same];exact flag_exec c
  refine ⟨_,(next.sound 0 ev).1,?_,scan,at_,rfl,rfl,rfl,arg.stop,arg.child_,arg.root_,arg.one,rfl⟩
  intro i mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

end ReturnLinks
end Prepare

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
