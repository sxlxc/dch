module

public import DCH.Hull.ChartSlotPeelTape
import Mathlib.Tactic

/-! The tape loop reads and duplicates exactly the old backward thread. -/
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

theorem more (old : Copy a.heap A Y) (base : Base a.heap x) :
    Copy (pushed a x Y w).heap (x::A) (cell a x::Y) := by
  obtain ⟨v,rd,h,k⟩ := base
  have sub := larger (x:=x) (Y:=Y) (w:=w) a
  refine .cons ⟨rfl,rfl,?_,?_⟩ ?_ ?_ ⟨_,sub _ _ rd,h,k⟩ (old.more sub)
  all_goals simp [cell,pushed,FingerTree.Code.read,row]

structure State (a : ExtractorMove.Mem) (A X Y : List Cell) (node : ℕ) : Prop where
  check : Check a
  root : a.reg 4=.ptr node
  pos : a.reg 0=head X
  copy : a.reg 1=head Y
  num : a.reg 2=.scalar 0
  nil : a.reg 3=.nil
  tape : Copy a.heap A Y

theorem turns (X : List Cell) : nextAt (X.map Cell.addr) .nil=head X := by cases X <;> rfl

theorem State.one (st : State a A (x::X) Y node)
    (rec_ : FingerTree.Code.read a.heap x.addr 0=some (.ptr x.base) ∧ Base a.heap x)
    (next_ : FingerTree.Code.read a.heap x.addr 8=some (head X)) :
    ∃b,body.Runs a b 28 (a.size+1) ∧ Extends a.heap b.heap ∧ b.size=a.size+1 ∧
      State b (x::A) X (cell a x::Y) node := by
  have ev := push_exec st.pos st.copy st.num rec_.1 next_

  let z := pushed a x Y (head X)
  obtain ⟨go,check⟩ := guard_exec z
  have step : (Script.seq push guard_).exec (allocated a)=some (guarded z) := by
    rw [Script.exec,ev];exact go
  have seq_ := Routine.seq_runs 0 (alloc_runs a) ((Script.seq push guard_).sound 0 step).1
  have alloc_size : (allocated a).size=a.size+1 := by
    simp [allocated,Store.size,FingerTree.Code.insertKeys,Finset.card_insert_of_notMem (free a.heap)]
  exact ⟨_,seq_.mono (by decide) (by rw [alloc_size];simp),
    larger (w:=head X) a,size (w:=head X) a,check,st.root,rfl,rfl,st.num,st.nil,more (w:=head X) st.tape rec_.2⟩

set_option maxHeartbeats 500000 in
theorem loop_runs (st : State a A X Y node)
    (sub : Extends H a.heap) (away : ∀i∈Y.map Cell.addr,i∉H.keys)
    (old : ∀x∈X,FingerTree.Code.read H x.addr 0=some (.ptr x.base) ∧ Base H x)
    (chain : Links H 8 (X.map Cell.addr) .nil) :
    ∃b B,loop.Runs a b (30*X.length+1) b.size ∧ Extends H b.heap ∧
      b.size=a.size+X.length ∧ (∀i∈B.map Cell.addr,i∉H.keys) ∧ State b (X.reverse++A) [] B node := by
  induction X generalizing a A Y with
  | nil =>
    have stop : test.target a=some false := by rw [st.check,st.pos,st.nil];rfl
    exact ⟨a,Y,Routine.while_done (reg:=0) (body:=body) stop,sub,rfl,away,st⟩
  | cons x X ih =>
    have go : test.target a=some true := by rw [st.check,st.pos,st.nil];rfl
    obtain ⟨edge,⟨v,rd,eq,point⟩⟩ := old x List.mem_cons_self

    have back := Extends.read sub chain.1
    rw [turns] at back
    obtain ⟨b,run,ext,amount,new_⟩ := st.one ⟨Extends.read sub edge,_,sub _ _ rd,eq,point⟩ back
    obtain ⟨c,B,rest,final_,size,fresh,post⟩ :=
      ih new_ (fun i v h => ext i v (sub i v h)) (by
        intro i hi old_
        rcases List.mem_cons.mp hi with rfl|h
        · exact free _ (JoinFork.extends_mem sub old_)
        exact away _ h old_) (fun z h => old z (.tail _ h)) chain.2
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact ⟨_,_,(Routine.while_step go run rest).mono (by omega) (by omega),final_,by omega,fresh,post⟩

theorem runs (th : Thread a.heap node X) (root : a.reg 4=.ptr node) :
    ∃b Y,program.Runs a b (30*X.length+24) b.size ∧ Extends a.heap b.heap ∧
      b.size=a.size+X.length ∧ (∀i∈Y.map Cell.addr,i∉a.heap.keys) ∧ Copy b.heap X Y ∧ b.reg 1=head Y ∧ b.reg 4=.ptr node := by
  let h := (((a.put 0 (head X.reverse)).put 1 .nil).put 2 (.scalar 0)).put 3 .nil
  have back := th.backward
  rw [←List.map_reverse] at back
  obtain ⟨r,rd,eq⟩ := Option.map_eq_some_iff.mp back.1
  rw [turns] at eq
  have ev : init.exec a=some h := by
    simp [init,ops,Script.exec,Atom.exec,Assignment.eval,Store.put,root,rd,eq,h]
  obtain ⟨go,check⟩ := guard_exec h
  have first_ : begin_.exec a=some (guarded h) := by rw [begin_,Script.exec,ev];exact go
  have state : State (guarded h) [] X.reverse [] node :=
    ⟨check,root,rfl,rfl,rfl,rfl,.nil⟩
  obtain ⟨b,Y,rest,ext,size,fresh,post⟩ := loop_runs state (Extends.refl a.heap) (by simp)
    (fun x hx => Chain.hasPayload th.cells (List.mem_reverse.mp hx)) back.2
  rw [List.reverse_reverse,List.append_nil] at post
  rw [List.length_reverse] at rest size
  have same : (guarded h).size=a.size := rfl
  have cost_ : begin_.cost≤20 := by decide
  exact ⟨b,Y,(Routine.seq_runs 0 (begin_.sound 0 first_).1 rest).mono (by omega) (by omega),
    ext,size,fresh,post.tape,post.copy,post.root⟩

end Tape

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
