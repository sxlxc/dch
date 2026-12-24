module

public import DCH.Hull.ChartSlotPeelBindHeader
import Mathlib.Tactic

/-! A real ownership pass links the extracted leaf and preserves every prior stack. -/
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

open JoinLevel (allocated alloc alloc_runs)

open LocatorStack (Stack)

theorem Change.stacks (out : Change X owner H K) {slots : List ℕ} (prior : LocatorStack.Stack H i slots) :
    LocatorStack.Stack K i slots :=
  ⟨prior.down.copy (fun j _ => out.same j _ (.inr (by decide))),
    prior.up.copy (fun j _ => out.same j _ (.inr (by decide))),
    fun j hj => (out.same j _ (.inr (by decide))).trans (prior.bases j hj),prior.unique⟩

structure Result (d : JoinDelete.Physical.Directory) (a b : ExtractorMove.Mem) (Y : List Cell)
    (owner node : ℕ) : Prop where
  placed : Promote.Leaf d b.heap owner Y
  owns : ∀x∈Y,FingerTree.Code.read b.heap x.base 2=some (.ptr owner)
  blank : FingerTree.Code.read b.heap owner 0=some .nil
  leftReg : b.reg 12=.ptr owner
  rightReg : b.reg 15=.ptr node
  fresh : owner∉a.heap.keys
  changed : Meta a.heap b.heap
  history : ∀i slots,LocatorStack.Stack a.heap i slots → LocatorStack.Stack b.heap i slots
  dark : ∀i,∀f : Fin 9,f=3 ∨ f=4 → FingerTree.Code.read a.heap i f=some .nil →
    FingerTree.Code.read b.heap i f=some .nil
  size : b.size=a.size+1

theorem runs (book : Seal.Book a.heap leaf Y)
    (hull : JoinVisibility.HullList d a.heap (vertexFinset S) Y)
    (arg : a.reg 12=.ptr leaf) (root : a.reg 15=.ptr node) :
    ∃b owner,program.Runs a b (22*Y.length+31) (a.size+1) ∧ Result d a b Y owner node := by
  have tip : (Y.map Cell.point).toFinset=vertexFinset S := by
    rw [hull.points,JoinDelete.upperChain_vertices];ext;simp
  obtain ⟨ext,size,th,count,empty⟩ := stage book

  obtain ⟨ready,check⟩ := Tape.guard_exec (started a Y)
  have ev : start.exec (allocated a)=some (Tape.guarded (started a Y)) := by
    rw [start,Script.exec,init_exec book arg];exact ready
  obtain ⟨b,go,amount,change,l_,r_⟩ := loop_runs (a:=Tape.guarded (started a Y))
    th.cells (JoinFork.points_nodup hull) rfl rfl (owner:=JoinLevel.rootOf a.heap) rfl check
  have ran := Routine.seq_runs 0 (alloc_runs a)
    (Routine.seq_runs 0 (start.sound 0 ev).1 go)
  have limit : start.cost≤26 := by decide
  have allocated_size : (allocated a).size=a.size+1 := by
    simp [allocated,Store.size,FingerTree.Code.insertKeys,Finset.card_insert_of_notMem (Tape.free a.heap)]
  have high : (Tape.guarded (started a Y)).size=a.size+1 := size
  have changed := change.meta th.cells
  have keep (i) (hi : i∈a.heap.keys) (off : ∀x : Cell,x.base=i → ¬Base a.heap x) :
      b.heap.lookup i=a.heap.lookup i := by
    obtain ⟨r,rd⟩ := Finmap.mem_iff.mp hi
    have live := extends_mem ext hi
    rw [changed.same _ live ?_,rd]
    · exact ext _ _ rd
    rintro x rfl ⟨v,lk,h,k⟩
    cases Option.some.inj ((ext _ _ rd).symm.trans lk)
    exact off _ rfl ⟨_,rd,h,k⟩

  refine ⟨b,JoinLevel.rootOf a.heap,ran.mono (by omega) (by omega),
    ⟨change.thread th,?_,tip.symm ▸ hull.points,hull.handles,fun x h => (change.links _ h).2⟩,
    fun x h => (change.links _ h).1,(change.same _ _ (.inr (by decide))).trans empty,
    l_,r_.trans root,Tape.free _,⟨fun _ h => changed.keys (extends_mem ext h),?_,keep⟩,
    fun _ _ stack => change.stacks (JoinFork.stack_extend stack ext),?_,amount.trans high⟩
  · have off : JoinLevel.rootOf a.heap∉Y.map Cell.base := by
      intro bad
      obtain ⟨x,hx,eq⟩ := List.mem_map.mp bad
      exact Tape.free _ (eq ▸ Finmap.mem_of_lookup_eq_some (Chain.hasPayload hull.chain hx).2.choose_spec.1)
    exact (change.same _ 2 (.inl off)).trans count
  · rintro x ⟨v,rd,h,k⟩
    exact changed.point _ ⟨_,ext _ _ rd,h,k⟩
  intro i f hf nil_
  exact (change.same _ _ (.inr (by rcases hf with rfl|rfl <;> decide))).trans
    (Extends.read ext nil_)

end Bind

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Peeling
