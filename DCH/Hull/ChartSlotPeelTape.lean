module

public import DCH.Hull.ChartSlotPeelSweep
import Mathlib.Tactic

/-! Build an ordered extraction tape from the current root's backward thread. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
open PointerMachine HeapFrame Parametric Kinetic
open Outer (Block)
open JoinDelete.Physical
open Merger.Physical (Cell head Extends Base)
open Merger.Physical.SourceSplice (Thread Extends.read Chain.hasPayload)
open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Fragment Program)
open Lift (Kept)
open Upward (roundPacket Shipment prepaid)
open Cleanup (Bill Issued History)
open scoped Classical

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K : Rows 9} {i j node n : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {ranks : Finset ℕ}
  {A B X Y P Q R : List Cell} {S T L : Finset Point} {p : Point} {x y z : Cell}
  {s t u : Machine} {m k frame : Rows 6} {mate next : ℕ → ℕ}

variable {xs : List (Finset Point)} {work : ℕ}

open JoinLevel (allocated alloc alloc_runs blank rootOf)
open Merger.Physical.SourceSplice (nextAt Links)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem}
namespace Tape

def guard_ : Script 16 9 := .seq (assign (.clear 6))
  (.branch (.equal 0 3) (assign (.constant 1 7)) (assign (.clear 7)))

def guarded (a : ExtractorMove.Mem) := (a.put 6 .nil).put 7
  (if a.reg 0=a.reg 3 then .scalar 1 else .nil)

def test : Comparison 16 := .equal 6 7
def Check (a : ExtractorMove.Mem) := test.target a=some (decide (a.reg 0≠a.reg 3))

theorem guard_exec (a : ExtractorMove.Mem) : guard_.exec a=some (guarded a) ∧ Check (guarded a) := by
  by_cases eq : a.reg 0=a.reg 3 <;>
    simp [guard_,guarded,Script.exec,Atom.exec,assign,Assignment.eval,Store.put,
      Check,test,Comparison.target,eq]

def init : Script 16 9 := ops [.read 4 8 0,.assignment (.clear 1),
  .assignment (.constant 0 2),.assignment (.clear 3)]

def push : Script 16 9 := ops [.read 0 0 5,.write 13 0 5,.write 13 1 1,.write 13 2 2,
  .write 13 3 0,.assignment (.copy 13 1),.read 0 8 0]

def begin_ : Script 16 9 := .seq init guard_
def body : Routine 16 9 := .seq 0 alloc ((Script.seq push guard_).code 0)

def loop : Routine 16 9 := .repeatWhile test 0 body
def program : Routine 16 9 := .seq 0 (begin_.code 0) loop

theorem growing : Growing program :=
  (script_effect true _ _).seq ((Lift.checked_alloc.seq (script_effect true _ _) _).loop _ _) _

def row (x : Cell) (Y : List Cell) :=
  Function.update (Function.update (Function.update (Function.update JoinLevel.blank 0 (.ptr x.base))
    1 (head Y)) 2 (.scalar 0)) 3 (.ptr x.addr)

def cell (a : ExtractorMove.Mem) (x : Cell) : Cell := ⟨JoinLevel.rootOf a.heap,x.base,x.point⟩

def pushed (a : ExtractorMove.Mem) (x : Cell) (Y : List Cell) (w : Word) : ExtractorMove.Mem :=
  ⟨Function.update (Function.update (Function.update (allocated a).reg 5 (.ptr x.base)) 1
    (.ptr (JoinLevel.rootOf a.heap))) 0 w,
    a.heap.insert (JoinLevel.rootOf a.heap) (row x Y)⟩

theorem free (H : Rows 9) : JoinLevel.rootOf H∉H.keys :=
  fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f:=Nat.succ) hi)

theorem push_exec (arg : a.reg 0=.ptr x.addr) (back : a.reg 1=head Y)
    (zero : a.reg 2=.scalar 0)
    (payload : FingerTree.Code.read a.heap x.addr 0=some (.ptr x.base))
    (next_ : FingerTree.Code.read a.heap x.addr 8=some w) :
    push.exec (allocated a)=some (pushed a x Y w) := by
  obtain ⟨r,rd,eq⟩ := Option.map_eq_some_iff.mp payload
  have same : r 8=w := by simpa [FingerTree.Code.read,rd] using next_

  have diff : JoinLevel.rootOf a.heap≠x.addr := by
    intro h;exact free _ (h.symm ▸ Finmap.mem_of_lookup_eq_some rd)
  have old (v : Fin 9 → Word) : (a.heap.insert (JoinLevel.rootOf a.heap) v).lookup x.addr=some r :=
    (Finmap.lookup_insert_of_ne _ diff.symm).trans rd
  simp [push,ops,Script.exec,Atom.exec,Assignment.eval,pushed,JoinLevel.allocated,
    Store.put,arg,back,zero,old,same,eq,row,Finmap.insert_insert]

theorem larger (a : ExtractorMove.Mem) : Extends a.heap (pushed a x Y w).heap := by
  intro i r rd
  have ne : i≠JoinLevel.rootOf a.heap := by
    intro h;exact free _ (h ▸ Finmap.mem_of_lookup_eq_some rd)
  exact (Finmap.lookup_insert_of_ne _ ne).trans rd

theorem size (a : ExtractorMove.Mem) : (pushed a x Y w).size=a.size+1 := by
  simp [pushed,Store.size,FingerTree.Code.insertKeys,Finset.card_insert_of_notMem (free a.heap)]

end Tape

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
