module

public import DCH.Hull.ChartSlotSoloTopWalk
import Mathlib.Tactic

/-! Read both interval guards from the detached lower occurrence and the successor, with the counted header as the rightmost guard. -/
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

namespace Upper
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (Links nextAt)
variable {s t u : Machine} {node : ℕ} {d : JoinDelete.Physical.Directory} {v w stop tail : Word}
  {X Y Z : List Cell} {ps : List Point}
open Merger.Physical (head)
open Merger.Physical.SourceSplice (HasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
variable {dir l r : ℕ} {pre post xs : List Cell}

open Merger.Physical.SourceSplice (ptr headAddr lastAddr)
variable {old : ℕ}

structure Site (H : Rows 9) (old node slot dir l shell : ℕ) : Prop where
  route : FingerTree.Code.read H old 4=some (.ptr slot)
  level : FingerTree.Code.read H slot 2=some (.ptr node)
  directory : FingerTree.Code.read H node 0=some (.ptr dir)
  entry : FingerTree.Code.read H dir 3=some (.ptr l)
  handle : ∃a,FingerTree.Code.read H slot 3=some (.ptr a) ∧
    FingerTree.Code.read H a 3=some (.ptr shell)

structure Interval (H : Rows 9) (old child : ℕ) (pre post xs : List Cell) : Prop where
  before : FingerTree.Code.read H old 8=some (ptr (lastAddr pre))
  after_ : FingerTree.Code.read H (guard child post) 8=some (start xs.reverse (ptr (lastAddr pre)))
  valid : Span H xs.reverse (ptr (lastAddr pre))

theorem interval (upd : Patch.Installed H K node pre post xs y) :
    Interval K y.addr node pre post xs := by
  let a : Segment (pre++xs++post) pre post (xs.map Cell.point) :=
    ⟨pre,xs,post,rfl,rfl,rfl,rfl⟩
  refine ⟨upd.saved,?_,?_⟩
  · rw [←start_reverse];exact a.tail_ upd.thread
  rw [←start_reverse]
  exact ⟨a.window upd.thread,
    fun _ h => Merger.Physical.SourceSplice.Chain.hasPayload upd.thread.cells (a.middle _ h),
    a.outside upd.thread⟩

def findLast : Script16 := .branch (.equal 1 0) (ops [.read 4 8 6]) (ops [.read 1 8 6])
def load : Script16 := ops [.read 2 8 7,.read 2 4 2,.read 2 2 3,.read 3 0 9,
  .read 9 3 10,.read 2 3 5,.read 5 3 5,.assignment (.clear 1),.assignment (.clear 4)]
def seek : Script16 := .seq (assign (.clear 0)) (.seq findLast (.seq load test_))
def issue : Code := .seq 0 (seek.code 0) walk
variable {child slot shell : ℕ}

theorem last_exec (src : Interval s.heap old child pre post xs)
    (right : s.reg 1=ptr (headAddr post)) (zero : s.reg 0=.nil) (head_ : s.reg 4=.ptr child) :
    findLast.exec s=some (s.put 6 (start xs.reverse (ptr (lastAddr pre)))) := by
  obtain ⟨v,lk,prev⟩ := FingerTree.Code.fetch src.after_
  cases post with
  | nil =>
    change s.heap.lookup child=some v at lk
    simp [findLast,Script.exec,ops,Comparison.target,right,zero,ptr,headAddr,Atom.exec,head_,lk,prev,Store.put]
  | cons x X =>
    change s.heap.lookup x.addr=some v at lk
    simp [findLast,Script.exec,ops,Comparison.target,right,zero,ptr,headAddr,Atom.exec,lk,prev,Store.put]

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
