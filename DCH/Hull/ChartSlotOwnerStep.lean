module

public import DCH.Hull.ChartSlotOwnerPatch
import Mathlib.Tactic

/-! The inner owner loop follows a current occurrence to its point, metadata, line descriptor and origin cell, then writes the selected slot and advances. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Outer (Block)
open Kinetic.Tournament
open Arena (front)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {d : JoinDelete.Physical.Directory}
  {m w frame : Rows 6} {h j a : ℕ} {tab : Slot.Table h} {ids : List ℕ} {rs : List (Route h)}
  {cache : Cache (Block rep) h} {seed : Block rep} {event : Outer.Birth rep}
  {H : Rows 9} {mate : ℕ → ℕ} {events : List (Outer.Birth rep)} {js : List ℕ}
  {out : Block rep}


open Outer Catalog
variable {V : Type} {D : ℕ → ℕ} {hp : VerticalHeap V D} {db : Slot.Table (epochHeight j)}

namespace Owner
open IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
variable {c : Config} {p : Point} {v : Tagged hs hp j} {s : Desk}
  {g : Point → ℕ} {book next after : Rows 6} {slot : Word} {ps : List Point}

def flag : Note := .branch (.equal 0 3) (assign (.constant 1 2)) (assign (.clear 2))
def test : Comparison 37 := .equal 2 3
def paint : Note := .seq (ops [.read 0 0 1,.read 1 5 1,.read 1 3 1,.read 1 3 1,
  .write 1 0 8,.read 0 1 0]) flag
def setup : Note := .seq (ops [.read 8 2 0,.read 0 1 0,.assignment (.clear 3)]) flag
def paintAll : Code37 := .repeatWhile test 0 (paint.code 0)
def redirect : Code37 := .seq 0 (setup.code 0) paintAll

def marked (s : Desk) := s.put 2 (Slot.Batch.bit (s.reg 0) .nil)
def Guard (s : Desk) :=
  s.reg 3=.nil ∧ test.target s=some (decide (s.reg 0≠.nil))
def Held (s t : Desk) : Prop := ∀i : Fin 37, 4 ≤ i.val → t.reg i=s.reg i

theorem marked_exec (s : Desk) (zero : s.reg 3=.nil) :
    flag.exec s=some (marked s) ∧ Guard (marked s) := by
  by_cases eq : s.reg 0=.nil <;>
    simp [flag,assign,Script.exec,Atom.exec,Assignment.eval,Comparison.target,Store.put,
      Slot.Batch.bit,marked,eq,zero,Guard,test]

theorem Held.trans {s t u : Desk} (a : Held s t) (b : Held t u) : Held s u :=
  fun i h => (b i h).trans (a i h)

theorem paint_runs (s : Desk) (ok : Layout book w frame s) (on_ : Guard s)
    (src : Writer.Points c w (s.reg 0) (p::ps))
    (addr : Origin c g frame p) (here : g p∈book) :
    ∃t v,(paint.code 0).Runs s t 15 s.size ∧
      Layout (book.insert (g p) (Function.update v 0 (s.reg 8))) w frame t ∧
      book.lookup (g p)=some v ∧ Held s t ∧ Guard t ∧ Writer.Points c w (t.reg 0) ps := by
  obtain ⟨i,v,b,u,a,ptr,hit,base,rd,link,card,rest⟩ := src
  obtain ⟨x,read_,_,_,_,line⟩ := card.data
  rw [Writer.mask_nil] at read_
  obtain ⟨r,cell,ref⟩ := addr
  obtain ⟨z,found⟩ := Finmap.mem_iff.mp here
  let k := book.insert (g p) (Function.update z 0 (s.reg 8))
  let t : Desk := ⟨((s.put 1 (.ptr (g p))).put 0 (v 1)).reg,k ∪ (w ∪ frame)⟩
  have edit : Blocks.Rewrite book k [g p] := Blocks.Rewrite.patch found rfl
  have lay : Layout k w frame t := ⟨rfl,edit.away ok.apart,ok.dis⟩
  have hh : (s.heap.insert (g p) (Function.update z 0 (s.reg 8))).lookup i=some v := by
    rw [ok.heap,Finmap.insert_union];exact lay.saved hit
  have ev : (ops [.read 0 0 1,.read 1 5 1,.read 1 3 1,.read 1 3 1,
      .write 1 0 8,.read 0 1 0]).exec s=some t := by
    simp [ops,Script.exec,Atom.exec,Store.put,ptr,ok.saved hit,base,ok.saved rd,link,
      ok.saved read_,line,ok.resident cell,ref,ok.lookup found,hh,t,k,←Finmap.insert_union,←ok.heap]
  have test_ := marked_exec t on_.1
  have run : paint.exec s=some (marked t) := by rw [paint,Script.exec,ev];exact test_.1
  refine ⟨_,_,(paint.sound 0 run).1,⟨lay.heap,lay.apart,lay.dis⟩,found,?_,test_.2,rest⟩
  intro j hj
  have ne (i : Fin 37) (lt : i.val<4) : j≠i := fun eq => (Nat.not_lt_of_ge hj) (eq.symm ▸ lt)
  simp [t,marked,Store.put,Function.update_of_ne (ne 0 (by decide)),
    Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 2 (by decide))]

end Owner
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift
