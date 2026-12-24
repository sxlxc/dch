module

public import DCH.Hull.ChartSlotWireSeek
import Mathlib.Tactic

/-! Advance just the selected child to its match, then write the parent’s down-link. Matching and linking use the original child and output cells. No new auxiliary storage is allocated. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
open PointerMachine HeapFrame JoinDelete.Physical
open Merger.Physical (Extends)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SourceSplice (setField set_keys set_read Thread)
open scoped Classical


variable {H K J : Rows 9} {s t u : Machine} {L R A B X Y Z : List Vertex}
  {x y : Vertex} {d : JoinDelete.Physical.Directory} {i j k n : ℕ} {side : Bool}

def ready (side : Bool) : Fragment := .seq
  (ops [.read 0 0 4,.read (cursorReg side) 0 6]) seekFlag
def setGate : Fragment := .branch (.equal 0 2) (assign (.constant 1 3)) (assign (.clear 3))
def gate : Comparison 16 := .equal 3 2
def step (side : Bool) : Fragment := .seq (ops [.write 0 2 9,.write 0 5 (cursorReg side),
  .read (cursorReg side) 1 (cursorReg side),.read 0 1 0]) setGate
def bind (side : Bool) : Program :=
  .seq 0 ((ready side).code 0) (.seq 0 (spin side) ((step side).code 0))

def gateBit (start : Word) : Word := if start=.nil then .scalar 1 else .nil
def Begun (s : Machine) (X : List Vertex) :=
  s.reg 0=cursor X ∧ s.reg 2=.nil ∧ s.reg 3=gateBit (cursor X)
def Fixed (s t : Machine) := ∀i : Fin 16,9 ≤ i.val → t.reg i=s.reg i

theorem Fixed.trans (a : Fixed s t) (b : Fixed t u) : Fixed s u := fun i h => (b i h).trans (a i h)

theorem ready_runs (s : Machine) (side : Bool) (y x : Vertex)
    (arg : s.reg 0=.ptr y.addr) (hit : s.reg (cursorReg side)=.ptr x.addr)
    (src : Path s.heap (x::X)) (dest : Path s.heap (y::Y)) (zero : s.reg 2=.nil) :
    ∃t,((ready side).code 0).Runs s t 7 s.size ∧ t.heap=s.heap ∧
      (∀i : Fin 16, i≠4 → i≠6 → i≠7 → t.reg i=s.reg i) ∧ Headed t side x y := by
  obtain ⟨a,hr,left,_⟩ := src
  obtain ⟨b,hb,right,_⟩ := dest
  let u := (s.put 4 (.ptr y.base)).put 6 (.ptr x.base)
  let t := u.put 7 (marker x.base y.base)
  have ev : (ops [.read 0 0 4,.read (cursorReg side) 0 6]).exec s=some u := by
    cases side <;>
      simp [ops,Script.exec,Atom.exec,arg,hb,right,u,Store.put,cursorReg] at hit ⊢
      <;> simp [hit,hr,left]
  have run : (ready side).exec s=some t := by
    rw [ready,Script.exec,ev];exact seekFlag_exec u x.base y.base rfl rfl
  refine ⟨t,((ready side).sound 0 run).1,rfl,?_,?_⟩
  · intro i a b c;simp [t,u,Store.put,Function.update_of_ne a,Function.update_of_ne b,Function.update_of_ne c]
  · cases side <;> exact ⟨hit,rfl,rfl,zero,rfl⟩

theorem gate_exec (s : Machine) (zero : s.reg 2=.nil) :
    setGate.exec s=some (s.put 3 (gateBit (s.reg 0))) := by
  by_cases eq : s.reg 0=.nil <;>
    simp [setGate,assign,Script.exec,Atom.exec,Comparison.target,Assignment.eval,gateBit,zero,eq]

def marked (h : Rows 9) (slot : ℕ) (parent below : Word) :=
  setField (setField h slot 2 parent) slot 5 below

theorem marked_read {v w : Word} (live : i∈H.keys) (b : ℕ) (f : Fin 9) :
    word (marked H i v w) b f=if b=i ∧ f=5 then some w else
      if b=i ∧ f=2 then some v else word H b f := by
  have m : i∈(setField H i 2 v).keys := by rw [set_keys];exact live
  unfold word marked
  rw [set_read m,set_read live]

theorem step_runs (s : Machine) (side : Bool)
    (arg : s.reg 0=.ptr y.addr) (on_ : Headed s side x y)
    (src : Path s.heap (x::X)) (dest : Path s.heap (y::Y)) :
    ∃t,((step side).code 0).Runs s t 11 s.size ∧
      t.heap=marked s.heap y.addr (s.reg 9) (.ptr x.addr) ∧ Fixed s t ∧ Begun t Y ∧
      t.reg (cursorReg side)=cursor X ∧ t.reg (cursorReg (!side))=s.reg (cursorReg (!side)) := by
  obtain ⟨a,hr,_,left,_⟩ := src
  obtain ⟨b,hb,_,right,_⟩ := dest
  let k := marked s.heap y.addr (s.reg 9) (.ptr x.addr)
  have live : y.addr∈s.heap.keys := Finmap.mem_of_lookup_eq_some hb
  have first : word k x.addr 1=some (cursor X) := by
    unfold k;rw [marked_read live];simp [FingerTree.Code.read,hr,left]
  have last : word k y.addr 1=some (cursor Y) := by
    unfold k;rw [marked_read live];simp [FingerTree.Code.read,hb,right]
  obtain ⟨u,hu,ls⟩ := Option.map_eq_some_iff.mp first
  obtain ⟨v,hv,rs⟩ := Option.map_eq_some_iff.mp last
  let a : Machine := ⟨s.reg,k⟩
  let b := a.put (cursorReg side) (cursor X)
  let t := b.put 0 (cursor Y)
  let m : Machine := ⟨s.reg,setField s.heap y.addr 2 (s.reg 9)⟩
  have own : (Atom.write 0 2 9).exec s=some m := by simp [Atom.exec,arg,hb,m,setField]
  have write : (Atom.write 0 5 (cursorReg side)).exec m=some a := by
    simp [Atom.exec,arg,on_.1,hb,a,k,m,marked,setField]
  have read1 : (Atom.read (cursorReg side) 1 (cursorReg side)).exec a=some b := by
    simp [Atom.exec,show a.reg (cursorReg side)=.ptr x.addr from on_.1,
      show a.heap.lookup x.addr=some u from hu,ls,b]
  have read2 : (Atom.read 0 1 0).exec b=some t := by
    have top : b.reg 0=.ptr y.addr := by cases side <;> exact arg
    simp [Atom.exec,top,show b.heap.lookup y.addr=some v from hv,rs,t]
  have run : (step side).exec s=some (t.put 3 (gateBit (cursor Y))) := by
    simp only [step,ops,Script.exec,own,write,read1,read2,Option.bind_some]
    exact gate_exec t (by cases side <;> exact on_.2.2.2.1)
  refine ⟨_,((step side).sound 0 run).1,rfl,?_,?_,?_,?_⟩
  · intro i hi
    have ne (j : Fin 16) (lt : j.val<9) : i≠j := fun eq => Nat.not_lt_of_ge hi (eq.symm ▸ lt)
    simp [t,b,a,Store.put,Function.update_of_ne (ne 3 (by decide)),
      Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne (cursorReg side) (by cases side <;> decide))]
  · cases side <;> exact ⟨rfl,on_.2.2.2.1,rfl⟩
  · cases side <;> rfl
  · cases side <;> rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire
