module

public import DCH.Hull.ChartSlotSoloPatchFinish
import Mathlib.Tactic

/-! For a merger with an empty extractor the lower report is already in final order. The upper call issues one private source cell and one locator per newly visible vertex. -/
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

open JoinDelete.Physical.JoinLevel (alloc allocated alloc_runs)
open FingerTree.Code (insertKeys)
variable {base shell handle child : ℕ}

def shellRow (b h : ℕ) (z : Word) :=
  Function.update (Function.update (Function.update (Function.update JoinDelete.Physical.JoinLevel.blank 0 (.ptr b)) 1 z)
    2 (.ptr h)) 3 (.ptr h)

def locRow (b h a dir : ℕ) := Function.update (Function.update (Function.update
  (Function.update JoinDelete.Physical.JoinLevel.blank 0 (.ptr b)) 2 (.ptr h)) 3 (.ptr a)) 8 (.ptr dir)

def stage : Script16 := assign (.copy 13 15)
def save : Script16 := ops [.write 13 0 12,.write 13 2 13,.write 13 3 15,.write 13 8 9,
  .write 15 0 12,.write 15 1 1,.write 15 2 13,.write 15 3 13,
  .assignment (.copy 13 11),.assignment (.copy 15 1)]

def header : Code := .seq 0 alloc (.seq 0 (stage.code 0) (.seq 0 alloc (save.code 0)))

def address (H : Rows 9) := newest (H.insert (newest H) JoinDelete.Physical.JoinLevel.blank)
def insertPair (H : Rows 9) (base dir : ℕ) (z : Word) :=
  ((H.insert (newest H) JoinDelete.Physical.JoinLevel.blank).insert (address H)
    (locRow base (address H) (newest H) dir)).insert (newest H)
      (shellRow base (address H) z)

theorem distinct (H : Rows 9) : address H≠newest H := by
  intro eq
  have no : address H∉(H.insert (newest H) JoinDelete.Physical.JoinLevel.blank).keys := fresh _
  rw [insertKeys,eq] at no
  exact no (Finset.mem_insert_self ..)

theorem header_runs (payload : s.reg 12=.ptr base) (root : s.reg 9=.ptr dir) :
    ∃t,header.Runs s t 26 (s.size+2) ∧
      t.heap=insertPair s.heap base dir (s.reg 1) ∧ t.reg 1=.ptr (newest s.heap) ∧
      t.reg 11=.ptr (address s.heap) ∧
      ∀i : Fin 16,i∉[1,11,13,15] → t.reg i=s.reg i := by
  let a := (allocated s).put 15 (.ptr (newest s.heap))
  let b := allocated a
  let t : Machine := ⟨((b.put 11 (.ptr (address s.heap))).put 1 (.ptr (newest s.heap))).reg,
    insertPair s.heap base dir (s.reg 1)⟩
  have first : stage.exec (allocated s)=some a := rfl
  have h : newest s.heap≠address s.heap := (distinct _).symm
  unfold address newest at h
  have ev : save.exec b=some t := by
    simp [save,ops,Script.exec,Atom.exec,Assignment.eval,t,b,a,allocated,address,newest,
      insertPair,shellRow,locRow,payload,root,Finmap.insert_insert,
      Finmap.lookup_insert_of_ne _ h,Store.put,Function.update]
  have full := Routine.seq_runs 0 (alloc_runs s) (Routine.seq_runs 0 (stage.sound 0 first).1
    (Routine.seq_runs 0 (alloc_runs a) (save.sound 0 ev).1))
  have sz : a.size≤s.size+1 := (alloc_runs s).output_size
  have end_ : b.size≤a.size+1 := (alloc_runs a).output_size
  refine ⟨t,full.mono (by decide) ?_,rfl,rfl,rfl,?_⟩
  · change max (s.size+1) (max a.size (max (a.size+1) b.size))≤_
    omega
  intro i hi
  fin_cases i <;> first | rfl | exact (hi (by decide)).elim

end Upper

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.SingletonEdit
