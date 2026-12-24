module

public import DCH.Hull.ChartGroupRelease
import Mathlib.Tactic

/-! The two enqueue instructions use the same allocation path. Leaves
copy the three payload roots and forks store their two child pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical

open Arena (front)
open Kinetic.Tournament
variable {j h : ℕ} {m k z frame : Rows 6} {a b c : ℕ} {ids js : List ℕ}

variable {xs ys zs : List Cell} {x y : Cell} {s t : Mem} {u : Item}

def reserve : Code := Arena.blankPtr (R:=8) (F:=4) 3

def nextId (s : Mem) := s.heap.keys.sup Nat.succ

def minted (s : Mem) : Mem :=
  ⟨(s.put 3 (.ptr (nextId s))).reg,s.heap.insert (nextId s) blank⟩

theorem reserve_runs (s : Mem) :
    reserve.Runs s (minted s) 1 (s.size+1) ∧ nextId s∉s.heap :=
  ⟨Arena.blankPtr_runs s 3,fun h => Nat.not_succ_le_self _
    (Finset.le_sup (f:=Nat.succ) h)⟩

def fill (pair : Bool) : Text := if pair then
  ops [.write 2 0 3,.write 2 1 0,.write 2 2 1,.assignment (.copy 3 2)]
  else ops [.write 2 0 3,.write 2 3 4,.write 2 4 5,.write 2 5 6,.assignment (.copy 3 2)]

def enqueue (pair : Bool) : Code := .seq 11 reserve ((fill pair).code 11)

def added (s : Mem) (a : ℕ) (u : Item) : Mem :=
  ⟨((minted s).put 2 (.ptr (nextId s))).reg,extend s.heap a (nextId s) u⟩

theorem minted.hole (s : Mem) (buf : Buffer frame s.heap xs a) :
    (minted s).heap.lookup a=some blank :=
  (Finmap.lookup_insert_of_ne _ (fun eq : a=nextId s =>
    (reserve_runs s).2 (eq ▸ Finmap.mem_of_lookup_eq_some buf.hole))).trans buf.hole

theorem enqueue_leaf (s : Mem) (buf : Buffer frame s.heap xs a)
    (end_ : s.reg 2=.ptr a) (p : Slot.Payload)
    (blk : s.reg 4=p.block) (chunk : s.reg 5=p.chunks) (own : s.reg 6=p.owners) :
    let t := added s a (.leaf p)
    (enqueue false).Runs s t 12 (s.size+1) ∧
      Buffer frame t.heap (xs++[⟨a,.leaf p⟩]) (nextId s) := by
  have rd := minted.hole s buf
  have data : Function.update (Function.update (Function.update
      (Function.update blank 0 (.ptr (nextId s))) 3 p.block) 4 p.chunks) 5 p.owners=
      (Item.leaf p).write (nextId s) := by funext i;fin_cases i <;> rfl
  have ev : (fill false).exec (minted s)=some (added s a (.leaf p)) := by
    simp only [minted] at rd
    simp [fill,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,minted,added,extend,
      end_,rd,blk,chunk,own,data]
  obtain ⟨run,free⟩ := reserve_runs s
  exact ⟨(Routine.seq_runs 11 run ((fill false).sound 11 ev).1).mono le_rfl
    (max_le le_rfl run.output_size),buf.push free _⟩

theorem enqueue_pair (s : Mem) (buf : Buffer frame s.heap xs a)
    (end_ : s.reg 2=.ptr a) (l r : ℕ) (left : s.reg 0=.ptr l) (right : s.reg 1=.ptr r) :
    let t := added s a (.pair l r)
    (enqueue true).Runs s t 10 (s.size+1) ∧
      Buffer frame t.heap (xs++[⟨a,.pair l r⟩]) (nextId s) := by
  have rd := minted.hole s buf
  have data : Function.update (Function.update
      (Function.update blank 0 (.ptr (nextId s))) 1 (.ptr l)) 2 (.ptr r)=
      (Item.pair l r).write (nextId s) := by funext i;fin_cases i <;> rfl
  have ev : (fill true).exec (minted s)=some (added s a (.pair l r)) := by
    simp only [minted] at rd
    simp [fill,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,minted,added,extend,
      end_,rd,left,right,data]
  obtain ⟨run,free⟩ := reserve_runs s
  exact ⟨(Routine.seq_runs 11 run ((fill true).sound 11 ev).1).mono le_rfl
    (max_le le_rfl run.output_size),buf.push free _⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
