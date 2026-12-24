module

public import DCH.Hull.ChartGroupCursor
import Mathlib.Tactic

/-! The machine takes the first two queue entries, records their
addresses as the children of a new fork and advances by two links.
In the two-element case the new fork becomes the front itself. -/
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

def fork (a : ℕ) (x y : Cell) : Cell := ⟨a,.pair x.addr y.addr⟩

theorem combine_runs (s : Mem) (buf : Buffer frame s.heap (ys++x::y::xs) a)
    (cur : Cursor s a (x::y::xs)) :
    ∃t,combine.Runs s t 17 (s.size+1) ∧ Held s t ∧
      Buffer frame t.heap ((ys++x::y::xs)++[fork a x y]) (nextId s) ∧
      Cursor t (nextId s) (xs++[fork a x y]) := by
  let v := added s a (.pair x.addr y.addr)
  obtain ⟨put_,ok⟩ := enqueue_pair s buf cur.end_ x.addr y.addr cur.current cur.second
  have after_ : Line v.heap (nextId s) (y::(xs++[fork a x y])) := by
    have all_ := ok.line
    rw [List.append_assoc,List.cons_append,List.cons_append] at all_
    exact (Line.suffix_ (ys:=ys) all_).2
  obtain ⟨t,run,same,held,next⟩ := move_runs v after_ cur.second (by simp) rfl cur.zero
  refine ⟨t,(Routine.seq_runs 11 put_ run).mono le_rfl
    (max_le le_rfl put_.output_size),held,?_,next⟩
  rw [same];exact ok

/-- The last live pointer is the root. The middle list is the actual
sequence of forks, in execution order, with both arguments explicit. -/
inductive Order : List Cell → List Cell → Cell → Prop
  | done (x : Cell) : Order [x] [] x
  | step {x y xs more root} (a : ℕ)
      (rest : Order (xs++[fork a x y]) more root) :
      Order (x::y::xs) (fork a x y::more) root

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group
