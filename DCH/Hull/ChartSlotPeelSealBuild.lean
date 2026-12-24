module

public import DCH.Hull.ChartSlotPeelSeal
import Mathlib.Tactic

/-! Assemble the doubly-linked book and protect its header before the first deletion. -/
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
namespace Seal

open Lift (moved renamed_read)
variable {g : Names} {h h' : Lift.Host 16}

variable {leaf : ℕ}

def setup : Script 16 9 := ops [.assignment (.copy 1 0),.assignment (.copy 4 9),
  .assignment (.copy 4 12),.assignment (.copy 4 15)]

def lockHeader : Script 16 9 := ops [.read 13 2 5,.write 13 5 5,
  .assignment (.constant 0 2),.write 13 2 2,.assignment (.clear 3),
  .write 13 0 3,.write 13 3 3,.write 13 4 3,.assignment (.copy 12 4),.assignment (.copy 0 1)]

def program : Routine 16 9 := .seq 0 Tape.program (.seq 0 (setup.code 0)
  (.seq 0 JoinLevel.program (lockHeader.code 0)))

theorem growing : Growing program :=
  Tape.growing.seq ((script_effect true _ _).seq
    (Lift.checked_level.seq (script_effect true _ _) _) _) _

def data (r : Fin 9 → Word) :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update r 5 (r 2)) 2 (.scalar 0)) 0 .nil) 3 .nil) 4 .nil

def locked (a : ExtractorMove.Mem) (leaf : ℕ) (v : Fin 9 → Word) : ExtractorMove.Mem :=
  ⟨Function.update (Function.update (Function.update (Function.update (Function.update
    a.reg 5 (v 2)) 2 (.scalar 0)) 3 .nil) 4 (a.reg 12)) 1 (a.reg 0),
    a.heap.insert leaf (data v)⟩

theorem lockHeader_exec (arg : a.reg 13=.ptr leaf) (rd : a.heap.lookup leaf=some v) :
    lockHeader.exec a=some (locked a leaf v) := by
  simp [lockHeader,ops,Script.exec,Atom.exec,Assignment.eval,locked,
    Store.put,arg,rd,data,Finmap.insert_insert]

theorem hold (level : JoinLevel.Root H leaf node node node Y)
    (after : Copy J X Y) (fresh : leaf∉J.keys)
    (old : ∀i f,i≠leaf → f≠8 → FingerTree.Code.read H i f=FingerTree.Code.read J i f) :
    let R := H.insert leaf (data (JoinLevel.header node node node Y))
    Copy R X Y ∧ Book R leaf Y := by
  let R := H.insert leaf (data (JoinLevel.header node node node Y))
  have outside (i) (off : i≠leaf) (f : Fin 9) :
      FingerTree.Code.read R i f=FingerTree.Code.read H i f := by
    rw [FingerTree.Code.read,FingerTree.Code.read]
    exact congrArg _ (Finmap.lookup_insert_of_ne _ off)
  have tape : Copy R X Y := copy_read after (by
    intro i hi f ne
    have diff : i≠leaf := fun e => fresh (e ▸ hi)
    exact (outside i diff f).trans (old _ _ diff ne))
  have eq (i) (f : Fin 9) (ok : f=1 ∨ f=8) :
      FingerTree.Code.read R i f=FingerTree.Code.read H i f := by
    by_cases off : i=leaf
    · subst i
      rcases ok with rfl|rfl <;> simp [R,FingerTree.Code.read,level.data,data]
    exact outside _ off _

  refine ⟨tape,⟨level.level.forward.copy (fun i _ => eq _ 1 (.inl rfl)),
    level.level.backward.copy (fun i _ => eq _ 8 (.inr rfl)),level.level.unique,
    tape.chain⟩,?_,?_,?_⟩
  all_goals simp [Dormant,FingerTree.Code.read,data,JoinLevel.header]

set_option maxHeartbeats 600000 in
theorem runs (th : Thread a.heap node X) (root : a.reg 4=.ptr node) :
    ∃c Y leaf,program.Runs a c (37*X.length+90) c.size ∧ Extends a.heap c.heap ∧
      c.size=a.size+X.length+1 ∧ Copy c.heap X Y ∧ Book c.heap leaf Y ∧
      c.reg 1=head Y ∧ c.reg 4=.ptr node ∧ c.reg 13=.ptr leaf ∧
      (∀i∈Y.map Cell.addr,i∉a.heap.keys) := by
  obtain ⟨b,Y,run,ext,size,fresh,tape,pos,top⟩ := Tape.runs th root
  let z := (((b.put 0 (head Y)).put 9 (.ptr node)).put 12 (.ptr node)).put 15 (.ptr node)
  have ev : setup.exec b=some z := by simp [setup,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,top,pos,z]
  obtain ⟨u,i,act,level,free,keys,stay,old,arg,hd,_,saved,_⟩ :=
    JoinLevel.program_runs z Y node node node tape.chain rfl rfl rfl rfl
  have lock := lockHeader_exec arg level.data
  obtain ⟨copy,book⟩ := hold level tape free old
  have go := Routine.seq_runs 0 run (Routine.seq_runs 0 (setup.sound 0 ev).1
    (Routine.seq_runs 0 act (lockHeader.sound 0 lock).1))
  have count : Y.length=X.length := by simpa using congrArg List.length tape.points
  have steps : setup.cost+lockHeader.cost≤30 := by decide
  have same : z.size=b.size := rfl
  have delta : u.size=z.size+1 := by
    rw [Store.size,keys,Finset.card_insert_of_notMem free];rfl

  have final : (locked u i (JoinLevel.header node node node Y)).size=u.size := by
    rw [Store.size,locked,Store.size]
    simp [FingerTree.Code.insertKeys,keys]
  refine ⟨_,Y,i,go.mono (by omega) (by omega),?_,by omega,copy,book,hd,saved,arg,fresh⟩
  intro j v rd
  have live := Finmap.mem_of_lookup_eq_some rd
  have diff : j≠i := fun eq => free (eq ▸ Finmap.mem_of_lookup_eq_some (ext _ _ rd))
  have off : j∉Y.map Cell.addr := fun hit => fresh j hit live
  exact (Finmap.lookup_insert_of_ne _ diff).trans ((stay _ diff off).trans (ext _ _ rd))

end Seal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
