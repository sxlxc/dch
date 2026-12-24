module

public import DCH.Hull.ChartSlotGroveClimb
import Mathlib.Tactic

/-! Save the controller registers once before walking the ancestors in a sixteen-register window. -/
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
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

open Merger.Physical.SharedHandle.Retained (read_live)
open SingletonEdit (small)

def loadCaller : Descent.Fragment := ops [
  .assignment (.copy 5 19),.assignment (.copy 10 21),.assignment (.copy 12 23),
  .assignment (.copy 13 24),.assignment (.copy 14 26),.assignment (.copy 25 17),
  .assignment (.clear 2),.assignment (.clear 3),.assignment (.clear 5),.assignment (.clear 6),
  .assignment (.clear 7),.assignment (.clear 9),.assignment (.clear 10),.assignment (.clear 11),
  .assignment (.clear 12),.assignment (.clear 13),.assignment (.clear 14),.assignment (.clear 15)]

def loadedCaller (s : Machine) :=
  let b := ((s.put 19 (s.reg 5)).put 21 (s.reg 10)).put 23 (s.reg 12)
  let c := ((b.put 24 (s.reg 13)).put 26 (s.reg 14)).put 17 (s.reg 25)
  let f := (((c.put 2 .nil).put 3 .nil).put 5 .nil).put 6 .nil
  let g := (((f.put 7 .nil).put 9 .nil).put 10 .nil).put 11 .nil
  (((g.put 12 .nil).put 13 .nil).put 14 .nil).put 15 .nil

def caller (s : Machine) (L : Rows 9) := Lift.window (small (loadedCaller s)) L

theorem Window.live (win : Window d p T node src) :
    Lift.Live src.heap (src.reg 0) ∧ Lift.Live src.heap (src.reg 1) ∧ Lift.Live src.heap (src.reg 4) := by
  obtain ⟨pre,xs,post,th,_,_,first,stop⟩ := win.rows
  have key (c : Merger.Physical.Cell) (hc : c∈pre++xs++post) : c.addr∈src.heap.keys :=
    read_live (Merger.Physical.SourceSplice.Chain.hasPayload th.cells hc).1
  have right : Lift.Live src.heap (ptr (headAddr post)) := by
    intro i eq
    cases post with
    | nil => cases eq
    | cons y ys =>
      change Word.ptr y.addr=Word.ptr i at eq
      cases Word.ptr.inj eq
      exact key y (List.mem_append_right _ List.mem_cons_self)
  rw [win.header,first,stop]
  refine ⟨?_,right,?_⟩
  · cases xs with
    | nil => exact right
    | cons y ys =>
      intro i eq
      change Word.ptr y.addr=Word.ptr i at eq
      cases Word.ptr.inj eq
      exact key y (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
  · intro i eq
    cases Word.ptr.inj eq
    exact read_live th.forward.1

theorem Returning.live (cur : Returning hs ranks d p H node x S n T src) :
    Lift.Live src.heap (src.reg 8) := by
  cases n with
  | zero => rw [cur.atRoot.1];intro _ eq;cases eq
  | succ n =>
    obtain ⟨_,_,_,path,_⟩ := cur.up
    obtain ⟨J,v,w,_,pending,back,_⟩ := path.pop
    rw [back];intro _ eq
    cases Word.ptr.inj eq
    exact read_live pending.next_

set_option maxRecDepth 4096 in
theorem Replaced.load (res : Replaced hs ranks d p H node x n s t L e S)
    (ok : Descent.Ready t L mate m frame) (closed : Lift.Closed L) :
    (loadCaller.code 0).Runs t (loadedCaller t) 36 t.size ∧
      Lift.Start (small (loadedCaller t)) m frame L mate ∧
      Returning hs ranks d p H node x S n e.scene.lines (caller t L) := by
  have cur : Returning hs ranks d p H node x S n e.scene.lines (caller t L) :=
    res.returning rfl rfl rfl rfl rfl
  have ev : loadCaller.exec t=some (loadedCaller t) := rfl
  refine ⟨(loadCaller.sound 0 ev).1,⟨⟨closed,?_⟩,ok.heap,ok.dis,ok.release,ok.packed_,fun _ => rfl⟩,cur⟩
  obtain ⟨_,_,_,_,win⟩ := cur.up
  obtain ⟨lo,hi,root⟩ := win.live
  have before := cur.live
  have no : Lift.Live L .nil := by intro _ eq;cases eq
  intro i
  fin_cases i <;> first | exact no | exact lo | exact hi | exact root | exact before

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
