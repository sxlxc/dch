module

public import DCH.Hull.ChartSlotSoloGuards
import Mathlib.Tactic

/-! Seven fixed registers suffice for both neighbor reads. The edge branches follow the real incoming directory and child pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
open PointerMachine HeapFrame JoinDelete
open Merger.Physical (Cell)
open Merger.Physical.SharedHandle.Alignment (Item locate locate_mem addresses)
open Merger.Physical.SharedHandle.Creation (headers cells)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read)
open scoped Classical

variable {H K J : Rows 9} {i j n : ℕ} {x y : Cell} {e : Item} {p : Point}
variable {q : Model}

open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
variable {slot : ℕ}

def previous (right : Bool) : Script16 := .seq (ops [.read 2 8 7]) (.branch (.equal 7 4)
  (assign (.clear 7)) (ops [.read 7 3 7,.read 7 (otherField right) 7]))

def guards (right : Bool) : Script16 := .seq (ops [.read 2 1 5]) (.branch (.equal 5 4)
  (ops [.read 9 (otherField right) 6,.read 3 (otherField right) 5])
  (ops [.read 5 3 6,.read 6 (otherField right) 6,.read 5 5 5]))

def seek (right : Bool) : Script16 := .seq (ops [.assignment (.clear 0),.assignment (.clear 4)])
  (.seq (previous right) (.seq (.seq (guards right)
    (ops [.read 6 8 6,.read 5 8 5])) test_))

theorem previous_exec (ok : Neighbors q s.heap node slot stop w v)
    (arg : s.reg 2=.ptr slot) (zero : s.reg 4=.nil) :
    (previous q.right).exec s=some (s.put 7 stop) := by
  rcases ok.previous with ⟨nil_,rfl⟩|⟨a,handle,first,second,last⟩
  · obtain ⟨row,hit,val⟩ := Option.map_eq_some_iff.mp nil_
    simp [previous,ops,assign,Script.exec,Atom.exec,Comparison.target,Assignment.eval,
      arg,zero,Store.put,hit,val]
  · obtain ⟨r,rx,rv⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨u,ux,uv⟩ := Option.map_eq_some_iff.mp second
    obtain ⟨z,zx,zv⟩ := Option.map_eq_some_iff.mp last
    simp [previous,ops,assign,Script.exec,Atom.exec,Comparison.target,
      arg,zero,Store.put,rx,rv,ux,uv,zx,zv]

theorem guards_exec (ok : Neighbors q s.heap node slot stop w v)
    (arg : s.reg 2=.ptr slot) (zero : s.reg 4=.nil)
    (parent : s.reg 3=.ptr node) (dir : s.reg 9=.ptr q.dir) :
    (.seq (guards q.right) (ops [.read 6 8 6,.read 5 8 5]) : Script16).exec s=
      some ((s.put 6 w).put 5 v) := by
  obtain ⟨i,j,path,first,last⟩ := ok.next
  obtain ⟨r,rx,rv⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨z,zx,zv⟩ := Option.map_eq_some_iff.mp last
  rcases path with ⟨nil_,left,right⟩|⟨a,handle,head,mid_,link,below⟩
  · obtain ⟨g,gx,gv⟩ := Option.map_eq_some_iff.mp nil_
    obtain ⟨x,xx,xv⟩ := Option.map_eq_some_iff.mp left
    obtain ⟨y,yx,yv⟩ := Option.map_eq_some_iff.mp right
    simp [guards,ops,Script.exec,Atom.exec,Comparison.target,arg,zero,parent,dir,Store.put,
      rx,rv,zx,zv,gx,gv,xx,xv,yx,yv,Function.update_comm (show (5 : Fin 16)≠6 by decide)]
  · obtain ⟨g,gx,gv⟩ := Option.map_eq_some_iff.mp head
    obtain ⟨x,xx,xv⟩ := Option.map_eq_some_iff.mp mid_
    obtain ⟨y,yx,yv⟩ := Option.map_eq_some_iff.mp link
    have low : x 5=.ptr j := by simpa [FingerTree.Code.read,xx] using below
    simp [guards,ops,Script.exec,Atom.exec,Comparison.target,arg,zero,Store.put,
      rx,rv,zx,zv,gx,gv,xx,xv,yx,yv,low,Function.update_comm (show (5 : Fin 16)≠6 by decide)]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
