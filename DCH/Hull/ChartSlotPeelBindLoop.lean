module

public import DCH.Hull.ChartSlotPeelBind
import Mathlib.Tactic

/-! A constant-work ownership assignment per exposed point. -/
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

open Prepare Prepare.Operand.Index
open JoinDelete.Physical.JoinFork (extends_mem)
open Merger.Physical.SharedHandle.Creation (lookup_of_fields)
variable {G : Rows 9} {pool : Finset ℕ} {child leaf root : ℕ}
  {q : Wire.Mounted H J d S T A B i j child leaf root}

open JoinDelete.Physical.ExtractorGate.Paper.Refresh
open Merger.Physical.SourceSplice (Links nextAt build_chain chain_fields)
open PointerMachine.RecordFields
variable {a b c : ExtractorMove.Mem} {owner : ℕ}
namespace Bind

def bind : Script 16 9 := ops [.read 0 0 5,.read 0 1 1,
  .write 5 2 12,.write 5 6 0,.assignment (.copy 1 0)]

def action : Script 16 9 := .seq bind Tape.guard_
def loop : Routine 16 9 := .repeatWhile Tape.test 0 (action.code 0)
theorem growing : Growing loop := (script_effect true _ _).loop _ _

def row (v : Fin 9 → Word) (owner slot : ℕ) :=
  Function.update (Function.update v 2 (.ptr owner)) 6 (.ptr slot)

def bound (a : ExtractorMove.Mem) (x : Cell) (X : List Cell) (v : Fin 9 → Word) (owner : ℕ) :
    ExtractorMove.Mem :=
  ⟨Function.update (Function.update (Function.update a.reg 5 (.ptr x.base)) 1 (head X))
    0 (head X),a.heap.insert x.base (row v owner x.addr)⟩

theorem one (ch : Merger.Physical.Chain a.heap 1 (x::X))
    (pos : a.reg 0=.ptr x.addr) (addr : a.reg 12=.ptr owner) :
    ∃b,bind.exec a=some b ∧ b.size=a.size ∧ Change [x] owner a.heap b.heap ∧
      b.reg 0=head X ∧ b.reg 3=a.reg 3 ∧ b.reg 12=a.reg 12 ∧ b.reg 15=a.reg 15 := by
  obtain ⟨r,rd,edge,link,⟨v,lk,_,_⟩,_⟩ := ch
  have key : x.base∈a.heap.keys := Finmap.mem_of_lookup_eq_some lk
  refine ⟨bound a x X v owner,?_,?_,⟨?_,?_,?_⟩,rfl,rfl,rfl,rfl⟩

  · simp [bind,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,bound,row,
      pos,rd,edge,link,lk,addr,Finmap.insert_insert]
  · simp [bound,Store.size,FingerTree.Code.insertKeys,key]
  · simp [bound,FingerTree.Code.insertKeys,key]
  · intro i f h
    by_cases diff : i=x.base
    · subst i
      obtain ⟨ne,ne'⟩ := h.resolve_left (by simp)
      simp [bound,FingerTree.Code.read,lk,row,ne,ne']
    simp [bound,FingerTree.Code.read,Finmap.lookup_insert_of_ne _ diff]
  intro y hy
  cases List.mem_singleton.mp hy
  simp [Pin,bound,FingerTree.Code.read,row]

theorem loop_runs (ch : Merger.Physical.Chain a.heap 1 X) (uniq : (X.map Cell.point).Nodup)
    (pos : a.reg 0=head X) (nil : a.reg 3=.nil) (addr : a.reg 12=.ptr owner)
    (check : Tape.Check a) :
    ∃b,loop.Runs a b (22*X.length+1) a.size ∧ b.size=a.size ∧
      Change X owner a.heap b.heap ∧ b.reg 12=.ptr owner ∧ b.reg 15=a.reg 15 := by
  induction X generalizing a with
  | nil =>
    have stop : Tape.test.target a=some false := by rw [check,pos,nil];rfl
    exact ⟨a,Routine.while_done (reg:=0) (body:=action.code 0) stop,rfl,
      ⟨rfl,fun _ _ _ => rfl,by simp⟩,addr,rfl⟩
  | cons x X ih =>
    have go : Tape.test.target a=some true := by rw [check,pos,nil];rfl
    obtain ⟨b,ev,size,change,hd,zero,keep,top⟩ := one ch pos addr

    obtain ⟨eg,next⟩ := Tape.guard_exec b
    have ready : action.exec a=some (Tape.guarded b) := by
      rw [action,Script.exec,ev];exact eg
    obtain ⟨fresh,distinct⟩ := List.nodup_cons.mp uniq
    obtain ⟨c,rest,amount,post,here,back⟩ := ih (a:=Tape.guarded b) (change.chain ch.tail)
      distinct hd (zero.trans nil) (keep.trans addr) next
    have seq_ := Routine.while_step (reg:=0) go (action.sound 0 ready).1 rest
    have cost_ : action.cost≤20 := by decide
    have sz : (Tape.guarded b).size=a.size := size
    exact ⟨c,seq_.mono (by rw [List.length_cons];omega) (by omega),amount.trans sz,
      change.trans post ch fresh,here,back.trans top⟩

end Bind

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
