module

public import DCH.Hull.ChartBucketRisePatchCascadeWindowPublish
import Mathlib.Tactic

/-! Recover a chunk marker and take one backward step using the packed predecessor field. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
open PointerMachine HeapFrame Parametric Outer Catalog Kinetic Epoch.Group Group.Native IntervalTree
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Buckets (Config)
open IntervalTree.BucketMemory.Native.Historical (Preserves)
open scoped Classical
namespace Marker
variable {g : Point → ℕ} {ps xs ys : List Point} {p q : Point} {c : Config}
  {w frame book next after : Rows 6} {s t : Desk} {piece : Piece} {pieces_ : List Piece}
  {head_ tag : Word} {fb : Fallback} {x : Fin 6 → Word}

open Merger.Physical.SourceSplice (nextAt)
variable {m : Rows 6} {current wanted front stop outside : Word} {amount : ℕ}
  {is : List ℕ} {i : ℕ} {u : Desk}


/-- Field 3 of each owner cell stores the rightmost owner in its current chunk. -/
def Tag (m : Rows 6) (i : ℕ) (w : Word) :=
  ∃a b d j lo base card line owner,
    m.lookup i=some lo ∧ lo 0=.ptr a ∧ m.lookup a=some base ∧ base 5=.ptr b ∧
    m.lookup b=some card ∧ card 3=.ptr d ∧ m.lookup d=some line ∧ line 3=.ptr j ∧
    m.lookup j=some owner ∧ owner 3=w

def Peek (m : Rows 6) (current tag : Word) :=
  (current=.nil ∧ tag=.nil) ∨ ∃i,current=.ptr i ∧ Tag m i tag

def Back (m : Rows 6) (i : ℕ) (w : Word) :=
  ∃a lo hi,m.lookup i=some lo ∧ lo 4=.ptr a ∧ m.lookup a=some hi ∧ hi 4=w

def Trail (m : Rows 6) (wanted : Word) : List ℕ → Word → Prop
  | [],_ => True
  | i::is,stop => Tag m i wanted ∧ Back m i (nextAt is stop) ∧ Trail m wanted is stop

def tailWord (is : List ℕ) (front : Word) := (is.getLast?.map Word.ptr).getD front
def State (s : Desk) (current wanted front : Word) (amount : ℕ) :=
  s.reg 0=current ∧ s.reg 2=wanted ∧ s.reg 3=.nil ∧ s.reg 4=front ∧
    s.reg 5=.scalar amount ∧ s.reg 6=.scalar 1

def fixed (s t : Desk) := t.heap=s.heap ∧ ∀i : Fin 37,7 ≤ i.val → t.reg i=s.reg i

theorem fixed.trans (a : fixed s t) (b : fixed t u) : fixed s u :=
  ⟨b.1.trans a.1,fun i hi => (b.2 i hi).trans (a.2 i hi)⟩

def fetch : Note := ops [.read 0 0 1,.read 1 5 1,.read 1 3 1,.read 1 3 1,.read 1 3 1]
def peek : Note := .branch (.equal 0 3) (assign (.clear 1)) fetch

theorem peek_exec (src : Peek s.heap (s.reg 0) tag) (zero : s.reg 3=.nil) :
    peek.exec s=some (s.put 1 tag) := by
  rcases src with ⟨nil,rfl⟩|⟨i,ptr,a,b,d,j,lo,base,card,line,owner,rd,f,g',h,k,l,n,o,r,eq⟩
  · simp [peek,Script.exec,Comparison.target,nil,zero,assign,Atom.exec,Assignment.eval]
  simp [peek,Script.exec,Comparison.target,ptr,zero,fetch,ops,Atom.exec,Store.put,
    rd,f,g',h,k,l,n,o,r,eq]

def retreat : Note := ops [.assignment (.copy 0 4),.read 0 4 0,.read 0 4 0,
  .assignment (.arithmetic .add 5 6 5)]
def one : Note := .seq retreat peek
def same : Comparison 37 := .equal 1 2
def scan : Code37 := .repeatWhile same 0 (one.code 0)

theorem one_runs (state : State s (.ptr i) wanted front amount)
    (back : Back s.heap i current) (src : Peek s.heap current tag) :
    ∃t,(one.code 0).Runs s t 20 s.size ∧ fixed s t ∧
      State t current wanted (.ptr i) (amount+1) ∧ t.reg 1=tag := by
  obtain ⟨a,lo,hi,rd,ptr,read,eq⟩ := back
  let u := ((s.put 4 (.ptr i)).put 0 current).put 5 (.scalar (amount+1 : ℕ))
  obtain ⟨at_,goal,zero,last,num,unit⟩ := state
  have ev : retreat.exec s=some u := by
    simp [retreat,ops,Script.exec,Atom.exec,Assignment.eval,Arithmetic.eval,Store.put,
      at_,rd,ptr,read,eq,num,unit,u]
  have run : one.exec s=some (u.put 1 tag) := by
    rw [one,Script.exec,ev];exact peek_exec (s:=u) src zero
  refine ⟨_,(one.sound 0 run).1,⟨rfl,?_⟩,⟨rfl,goal,zero,rfl,rfl,unit⟩,rfl⟩
  intro j hj
  have ne (k : Fin 37) (lo : k.val<7) : j≠k := fun e => Nat.not_lt_of_ge hj (e.symm ▸ lo)
  simp [u,Store.put,Function.update_of_ne (ne 1 (by decide)),Function.update_of_ne (ne 4 (by decide)),
    Function.update_of_ne (ne 0 (by decide)),Function.update_of_ne (ne 5 (by decide))]

end Marker
end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Lift.Owner
