module

public import DCH.Hull.ChartSlotVerticalStack
public import DCH.Hull.ChartSlotKept
import Mathlib.Tactic

/-! The packed register program enters with the base, current root and actual occurrence. All later levels consume only their stored pointers. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical.SourceSplice (setField set_keys set_read)
open scoped Classical
variable {H K J : Rows 9} {base node i j n : ℕ}

namespace Descent
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Lift (Kept)
abbrev Machine := Store 37 6
abbrev Program := Routine 37 6
abbrev Fragment := Script 37 6

variable {s t u : Machine} {m k z frame : Rows 6} {mate : ℕ → ℕ}
  {b parent child leaf last : ℕ}

def marker (w : Word) : Word := if w=.nil then .scalar 1 else .nil
def flag : Fragment := .branch (.equal 3 6) (assign (.constant 1 7)) (assign (.clear 7))
def gate : Comparison 37 := .equal 6 7
def start : Fragment := .seq (ops [.assignment (.clear 6),.read 2 4 3,.read 3 1 3]) flag
def step : Fragment := .seq (ops [.read 3 4 4,.write 4 0 2,.assignment (.copy 3 2),
  .read 2 2 1,.read 4 1 3]) flag
def walk : Program := .repeatWhile gate 0 (step.code 0)
def program : Program := .seq 0 (start.code 0) walk

def Untouched (s t : Machine) :=
  ∀i : Fin 37, (i = 0 ∨ i = 5 ∨ 8 ≤ i.val) → t.reg i = s.reg i

theorem Untouched.trans (st : Untouched s t) (tu : Untouched t u) :
    Untouched s u := fun i h => (tu i h).trans (st i h)

structure Ready (s : Machine) (H : Rows 9) (mate : ℕ → ℕ) (m frame : Rows 6) : Prop where
  heap : s.heap=m ∪ frame
  dis : m.Disjoint frame
  packed_ : Packed H m mate
  release : Release m (s.reg 25)

structure Search (s : Machine) (H : Rows 9) (base node i : ℕ) : Prop where
  base_ : s.reg 0=.ptr base
  at_ : s.reg 1=.ptr node
  cell : s.reg 2=.ptr i
  next : FingerTree.Code.read H i 5=some (s.reg 3)
  empty : s.reg 6=.nil
  going : s.reg 7=marker (s.reg 3)

theorem Ready.lookup (ok : Ready s H mate m frame) {row : Slot.Row}
    (rd : m.lookup i=some row) : s.heap.lookup i=some row := by
  rw [ok.heap,Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd),rd]

theorem Ready.access (ok : Ready s H mate m frame) {v}
    (hit : H.lookup i=some v) :
    (∃r,s.heap.lookup i=some r ∧ r 2=v 2 ∧ r 4=.ptr (mate i)) ∧
    (∃r,s.heap.lookup (mate i)=some r ∧ r 1=v 5) := by
  obtain ⟨a,ha,low⟩ := (ok.packed_.at_ _ _ hit).low
  obtain ⟨u,hu,high⟩ := (ok.packed_.at_ _ _ hit).high
  exact ⟨⟨a,ok.lookup ha,low 2,low 4⟩,u,ok.lookup hu,high 1⟩

theorem flag_exec (s : Machine) (zero : s.reg 6=.nil) :
    flag.exec s=some (s.put 7 (marker (s.reg 3))) := by
  by_cases eq : s.reg 3=.nil <;>
    simp [flag,assign,Script.exec,Atom.exec,Comparison.target,Assignment.eval,marker,zero,eq]

theorem start_runs (ok : Ready s H mate m frame)
    (path : Vertical H base node i n)
    (p : s.reg 0=.ptr base) (q : s.reg 1=.ptr node) (x : s.reg 2=.ptr i) :
    ∃t,(start.code 0).Runs s t 9 s.size ∧ t.heap=s.heap ∧ Untouched s t ∧
      Ready t H mate m frame ∧ Search t H base node i := by
  obtain ⟨v,hit,_⟩ := Option.map_eq_some_iff.mp path.origin.1.payload
  obtain ⟨⟨a,ha,_,low⟩,b,hb,high⟩ := ok.access hit
  let u := (s.put 6 .nil).put 3 (v 5)
  have ev : (ops [.assignment (.clear 6),.read 2 4 3,.read 3 1 3]).exec s=some u := by
    simp [ops,Script.exec,Atom.exec,Assignment.eval,u,Store.put,x,ha,low,hb,high]
  let t := u.put 7 (marker (u.reg 3))
  have run : start.exec s=some t := by rw [start,Script.exec,ev];exact flag_exec u rfl
  refine ⟨t,(start.sound 0 run).1,rfl,?_,⟨ok.heap,ok.dis,ok.packed_,ok.release⟩,
    p,q,x,Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩,rfl,rfl⟩
  intro j hj
  rcases hj with rfl|rfl|large
  · rfl
  · rfl
  · have ne (i : Fin 37) (lt : i.val<8) : j≠i := fun eq => Nat.not_lt_of_ge large (eq.symm ▸ lt)
    simp [t,u,Store.put,Function.update_of_ne (ne 6 (by decide)),
      Function.update_of_ne (ne 7 (by decide)),Function.update_of_ne (ne 3 (by decide))]

end Descent

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary
