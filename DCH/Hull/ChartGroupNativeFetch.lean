module

public import DCH.Hull.ChartGroupNativeTape
public import DCH.Hull.ChartSlotWirePrivate
import Mathlib.Tactic

/-! Dereference the two earlier queue cells. Ports twelve and fifteen
are exactly the left and right argument registers of the indexed two-level join. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
open PointerMachine HeapFrame Parametric Kinetic
open Merger.Physical.BridgeCode (Script Atom ops assign load)
open scoped Classical


open Slot.Primary (Root Present)
open Merger.Physical (Extends)
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J L : Rows 9} {a b i : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {x y root : Cell} {xs ys zs : List Cell} {l r out : Block rep} {bs : List (Block rep)}

abbrev Work := PointerMachine.Store (16+4) 9
abbrev Text := Script (16+4) 9
abbrev Code := Routine (16+4) 9

def fetch : Text := ops [.read 16 1 12,.read 16 2 15,.read 12 3 12,.read 15 3 15]
def flag : Text := .branch (.equal 16 17) (assign (.constant 1 9)) (assign (.clear 9))
def check_ : Text := .seq (assign (.clear 11)) flag
def commit : Text := .seq (ops [.write 16 3 13,.read 16 0 16]) check_
def invoke : Code := .seq 11 (fetch.code 11) (.seq 11 (Slot.Primary.Grove.Prepare.Operand.Index.join.bank 4) (commit.code 11))
def test : Comparison (16+4) := .equal 9 11
def run : Code := .repeatWhile test 11 invoke

structure Ports (s : Work) (zs : List Cell) (b : ℕ) : Prop where
  next : s.reg 16=atHead zs b
  stop : s.reg 17=.ptr b
  mask : s.reg 9=Slot.Batch.bit (atHead zs b) (.ptr b)
  nil_ : s.reg 11=.nil

def Saved (s t : Work) := t.reg 18=s.reg 18 ∧ t.reg 19=s.reg 19

variable {s t : Work}

theorem Ports.done (ok : Ports s [] b) : test.target s=some false := by
  simp [test,Comparison.target,ok.mask,ok.nil_,Slot.Batch.bit,atHead]

theorem Ports.active (ok : Ports s (x::zs) b) (ne : x.addr≠b) :
    test.target s=some true := by
  simp [test,Comparison.target,ok.mask,ok.nil_,Slot.Batch.bit,atHead,ne]

def pulled (s : Work) (i j : ℕ) (u v : Word) :=
  (((s.put 12 (.ptr i)).put 15 (.ptr j)).put 12 u).put 15 v

theorem fetch_runs (s : Work)
    (q : Ready d s.heap (x::y::xs) (l::r::bs) (fork a x y::zs) b)
    (ptr : s.reg 16=.ptr a) :
    ∃t : Work,(fetch.code 11).Runs s t 8 s.size ∧ t.heap=s.heap ∧ t.extra=s.extra ∧
      Present l ∧ Present r ∧ Nonempty (Root d t.heap l.lines (t.reg 12)) ∧
      Nonempty (Root d t.heap r.lines (t.reg 15)) := by
  obtain ⟨⟨row,rd,_,left,right⟩,_⟩ := q.pending
  change s.heap.lookup a=some row at rd
  change row 1=.ptr x.addr at left
  change row 2=.ptr y.addr at right
  have stock := q.stock
  cases stock with
  | cons lhs tail =>
    cases tail with
    | cons rhs _ =>
      obtain ⟨p,h,lh,handle⟩ := lhs
      obtain ⟨u,k,rh,value⟩ := rhs
      let v := pulled s x.addr y.addr (h 3) (k 3)
      have ev : fetch.exec s=some v := by
        simp [fetch,ops,Script.exec,Atom.exec,Store.put,v,pulled,ptr,rd,left,right,lh,rh]
      refine ⟨v,(fetch.sound 11 ev).1,rfl,?_,p,u,handle,value⟩
      funext i;fin_cases i <;> rfl

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Group.Native
