module

public import DCH.Merger.Machine.ScanPivotNativeMarchSweep
import Mathlib.Tactic

/-! Recycle the unused incoming-bridge field of the first inserted handle. The spill and restore scripts cost constant time, preserve source links and require no additional record. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
local notation "pivot" => locate es old.point


namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace March
variable {x y z q : Point} {edge prior : Option Point} {P mid seen : List Point} {t : Local}

structure Scratch (h : Storage) (i dir : ℕ) : Prop where
  zero : FingerTree.Code.read h i 5=some .nil
  root : FingerTree.Code.read h i 8=some (.ptr dir)

variable {value : Word}

theorem Scratch.live (a : Scratch h i dir) : i∈h.keys := by
  obtain ⟨_,lk,_⟩ := fetch a.zero
  exact Finmap.mem_of_lookup_eq_some lk

theorem Scratch.undo (a : Scratch h i dir) :
    setField (setField h i 5 value) i 5 .nil=h := by
  obtain ⟨row,lk,z⟩ := fetch a.zero
  apply Finmap.ext_lookup
  intro j
  by_cases eq : j=i
  · subst j
    simp [setField,lk,Function.update_idem,←z]
  · simp [setField,lk,Finmap.lookup_insert_of_ne,eq]

theorem Scratch.retarget (a : Scratch w.heap i dir) (st : Staged w J dir l r A B loc seen) :
    Staged {w with heap:=setField w.heap i 5 value} J dir l r A B loc seen := by
  refine Crossing.retarget (m:={w with heap:=setField w.heap i 5 value}) st rfl ?_
  intro j f safe
  simp [set_read a.live,safe]

def save (j : Fin 10) : Small := .atom (.write 1 5 j)
def pop (base dst : Fin 10) : Small := .seq (load base 5 dst) (.atom (.write base 5 0))

theorem save_exec (a : Scratch h i dir) (heap : s.heap=h)
    (first : s.reg 1=.ptr i) (j : Fin 10) :
    (save j).exec s=some {s with heap:=setField h i 5 (s.reg j)} := by
  obtain ⟨_,lk,_⟩ := fetch a.zero
  simp [save,Script.exec,Atom.exec,first,heap,setField,lk]

theorem pop_exec {b j : Fin 10} (a : Scratch h i dir)
    (heap : s.heap=setField h i 5 value) (first : s.reg b=.ptr i)
    (nil_ : s.reg 0=.nil) (ne : b≠j) (ne' : j≠0) :
    (pop b j).exec s=some {s.put j value with heap:=h} := by
  have rd : FingerTree.Code.read s.heap i 5=some value := by simp [heap,set_read a.live]
  have load_ := load_exec (j:=j) first rd
  have revert_ : ((.atom (.write b 5 0) : Small)).exec (s.put j value)=
      some {s.put j value with heap:=h} := by
    obtain ⟨row,lk,_⟩ := fetch rd
    have restore : setField s.heap i 5 .nil=h := heap ▸ a.undo
    have row_ : s.heap.insert i (Function.update row 5 .nil)=h := by simpa [setField,lk] using restore
    simp [Script.exec,Atom.exec,Store.put,ne,Ne.symm ne',first,nil_,lk,row_]
  simp only [pop,Script.exec,load_,Option.bind_some]
  exact revert_

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
