module

public import DCH.Hull.ChartBucketRiseEvacuate
import Mathlib.Tactic

/-! Return both allocations made by capture to the free heap, preserving
the two public root words. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open BucketMemory.Native.Historical (Preserves SideAt)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open PairPage (Seat Named Child)
open scoped Classical

variable {c post : Config} {epoch : Epoch} {fb : Row} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u v : Split.Log.Mem} {l : Side}
    {h k q source : Rows 6} {m b : Fleet}

variable {slot : ResidentFleet.Slot} {j side left_ right_ root : ℕ} {ord nav : List ℕ} {db : DB}
open BucketMemory.Native (Joint)
open NavigationSpliceRepack (localKept)
open PairPage (Bare plain mask mask_project kept_page mask_keep mask_keys hidden opaque_)
open QueryPageMachine (selected directory)
open HierarchySeekMachine (Held Handles)
variable {f : Named→ℕ} {cs : List Cell} {es : List Entry} {keys : ℕ→ℕ}
open NavigationChildren (cells)
variable {s t : PairPage.Mem} {i next d n : ℕ} {y : Child} {q' : Rows 6} {e : Entry}
variable {w : Word}

open Batch (atExtra Extras)
open PairPage (mask_lookup)
variable {e' : Extras} {out : Epoch}


variable {A : Finset ℕ} {frame own after : Rows 6}

namespace Rise
open NavigationPublishSplit (footprint)
open Shield (More marker)
open NavigationCommit (higher)
open Merger.Physical.BridgeCode (Script Atom ops)
variable {k' : Side} {ord' nav' : List ℕ} {p hd hd' : ℕ}

open Enrol (Book Added Vacant expand)
variable {P : Config} {w' : Fin 6→Word} {book : Book} {s' t' : PairPage.Mem}

variable {P' : Config} {m' b' : Fleet} {src dst after_ : Split.Log.Mem}
    {id_ : Branch→ℕ} {node other : Branch} {pick : Branch→ℕ}

open Split.Log (high)
variable {ev : Sentinels.Symbolic.Event} {N M : ℕ}

open Arena (clearedRows)
open Split.Log (estimate Raw)
variable {view : Rows 6}

abbrev width_ := Split.Log.width
abbrev Device := PointerMachine.Store (63+width_) 6
abbrev DeviceCode := Routine (63+width_) 6
def slot_ (r : Fin 63) := Fin.castAdd width_ r
def window : Fin (14+width_) ↪ Fin (63+width_) where
  toFun r := ⟨49+r.val,by omega⟩
  inj' := by intro i j eq;ext;exact Nat.add_left_cancel (congrArg Fin.val eq)
variable {u' v' : Device} {e₀ : Fin width_→Word}


def cleanArgs : Split.Log.Code := ops [.assignment (.copy 46 (Arena.head 59)),.assignment (.clear (Arena.null 59))]
def cleanInput (s : Split.Log.Mem) := (s.put (Arena.head 59) (s.reg 46)).put (Arena.null 59) .nil
def clean : Local := .seq 62 (cleanArgs.code 62) (Arena.sweepFrom 59 4 5)

theorem clean_runs (s : Split.Log.Mem) (spine : Arena.SpineAt (F:=4) 5 s.heap [i,j])
    (nd : [i,j].Nodup) (head : s.reg 46=.ptr i) :
    ∃v,clean.Runs s v 14 s.size ∧ v.heap=clearedRows s.heap [i,j] ∧
      v.reg 0=s.reg 0 ∧ v.reg 1=s.reg 1 := by
  have init : cleanArgs.exec s=some (cleanInput s) := rfl
  have front : (cleanInput s).reg (Arena.head 59)=.ptr i := by
    simp [cleanInput,Store.put,Arena.head,Arena.null,head]
  obtain ⟨v,last,heap,_,_,saved⟩ := Arena.sweepFrom_runs 5 (cleanInput s) [i,j] nd spine front rfl
  have all_ := Routine.seq_runs 62 (cleanArgs.sound 62 init).1 last
  refine ⟨v,all_.mono (by change 14≤14;exact le_rfl) (max_le le_rfl le_rfl),heap,?_,?_⟩
  · exact (saved 0).trans rfl
  · exact (saved 1).trans rfl

theorem initial (s : Split.Log.Mem) (e : Fin width_→Word) (j : Fin 14) :
    (RegisterMap.gather window (s.extend e)).reg (Split.Log.low j)=s.reg (high j) := by
  have eq : window (Split.Log.low j)=slot_ (high j) := rfl
  change (s.extend e).reg (window (Split.Log.low j))=_
  rw [eq]
  simp only [Store.extend,slot_,Fin.addCases_left]

theorem unchanged (z : Split.Log.Wide) (s : Split.Log.Mem) (e : Fin width_→Word) (j : Fin 49) :
    (RegisterMap.store window (s.extend e).reg z).reg (slot_ (Split.Log.pin j))=s.reg (Split.Log.pin j) := by
  have ne (i) : window i≠slot_ (Split.Log.pin j) := by
    intro eq
    have val := congrArg Fin.val eq
    change 49+i.val=j.val at val
    omega
  have eq := RegisterMap.outside window (s.extend e).reg z.reg ne
  exact eq.trans (by simp only [Store.extend,slot_,Fin.addCases_left])

end Rise

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Flat
