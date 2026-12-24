module

public import DCH.Hull.ChartGroupNativeWiden
import Mathlib.Tactic

/-! The fixed caller reads both loop bounds from the prepared queue.
On return register thirteen is a counted, threaded primary root. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open JoinDelete.Physical.JoinFork (twoLevels)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

def loadPorts : Text := .seq (ops [.assignment (.copy 10 16),.read 0 0 17,
    .assignment (.copy 0 18),.assignment (.copy 8 19)]) check_
def output : Text := .atom (.read 18 3 13)
def perform : Code := .seq 11 (loadPorts.code 11) (.seq 11 run (output.code 11))

theorem loadPorts_runs (s : Work) (root_ : s.reg 0=.ptr root.addr)
    (next : s.reg 10=atHead zs b)
    (last : ∃v,s.heap.lookup root.addr=some v ∧ v 0=.ptr b) :
    ∃t : Work,(loadPorts.code 11).Runs s t 13 s.size ∧ t.heap=s.heap ∧
      Ports t zs b ∧ t.reg 18=.ptr root.addr ∧ t.reg 19=s.reg 8 := by
  obtain ⟨row,hit,link⟩ := last
  let first_ := atHead zs b
  let t := (((((s.put 16 first_).put 17 (.ptr b)).put 18 (.ptr root.addr)).put 19 (s.reg 8)).put
    11 .nil).put 9 (Slot.Batch.bit first_ (.ptr b))
  have ev : loadPorts.exec s=some t := by
    by_cases eq : atHead zs b=.ptr b <;>
      simp [loadPorts,check_,flag,ops,assign,Script.exec,Atom.exec,Assignment.eval,
        Comparison.target,Store.put,t,first_,root_,next,hit,link,Slot.Batch.bit,eq]
  exact ⟨t,(loadPorts.sound 11 ev).1,rfl,⟨rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

theorem perform_runs (hs : Merger.Spec op rep φ C) (s : Work) {n : ℕ}
    (order : Evaluate (BlockState.primary hs) xs bs zs root out n)
    (ready : Ready d s.heap xs bs zs b)
    (root_ : s.reg 0=.ptr root.addr) (next : s.reg 10=atHead zs b)
    (last : ∃v,s.heap.lookup root.addr=some v ∧ v 0=.ptr b) :
    ∃t,perform.Runs s t (134*n+16) (s.size+3*n) ∧ t.reg 19=s.reg 8 ∧
      Changes s.heap t.heap zs ∧ Present out ∧ Nonempty (Root d t.heap out.lines (t.reg 13)) := by
  obtain ⟨u,start,eq,ports,ptr,head⟩ := loadPorts_runs s root_ next last
  have ok : Ready d u.heap xs bs zs b := by rw [eq];exact ready
  obtain ⟨v,loop,saved,changes,live,row,hit,result⟩ := loop_runs hs u order ok ports
  have ev : output.exec v=some (v.put 13 (row 3)) := by
    simp [output,Script.exec,Atom.exec,saved.1,ptr,hit]
  have ret := Routine.seq_runs 11 start (Routine.seq_runs 11 loop (output.sound 11 ev).1)
  rw [eq] at changes
  refine ⟨v.put 13 (row 3),ret.mono ?_ ?_,saved.2.trans head,changes,live,result⟩
  · change 13+1+(134*n+1+1)≤_;omega
  · have := start.output_size;have := loop.output_size;omega

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
