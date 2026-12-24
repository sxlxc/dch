module

public import DCH.Hull.ChartSlotGroveLiftSend
public import DCH.Hull.ChartSlotGroveIndexJoin
import Mathlib.Tactic

/-! Return the edited root and the external report in one execution. All original point locators remain valid, including those of previously hidden vertices. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
open PointerMachine HeapFrame Parametric Kinetic Epoch.Group Group.Native
open Merger.Physical (Extends)
open Merger.Physical.SourceSplice (Thread)
open Outer (Block)
open scoped Classical
variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {H J K L D : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {v : Fin 9 → Word} {w : Word}
  {l r out : Block rep} {bs : List (Block rep)} {ranks pool : Finset ℕ}
  {A B X : List Merger.Physical.Cell} {S T : Finset Point}
  {q : Wire.Mounted H J d S T A B i j child leaf root}


open Wire (pair Mounted)
open Merger.Physical.SharedHandle.Alignment (locate)
open Merger.Physical (Cell)
variable {p : Point} {x y z : Merger.Physical.Cell} {n a : ℕ} {side : Bool}


open Merger.Physical.SourceSplice (setField set_keys set_read)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Descent (Machine Untouched marker Search)
open Lift (Kept)
variable {s t u : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {base : ℕ}

open JoinDelete (inputsAt)
variable {e : Destination hs ranks d p K} {next : ℕ → ℕ}

open SingletonEdit.Join (potential)


open Merger.Physical.SourceSplice (firstWord headAddr ptr)
open JoinDelete.Physical
variable {v : Layer hs ranks d p H} {src dst : ExtractorMove.Mem} {back : Word}

namespace Upward
open PointerMachine.RecordFields
open JoinDelete.ReplyPath (Pending volume remaining balance credit reply)
variable {bad : List Point} {work : ℕ} {mid : ExtractorMove.Mem} {xs : List (Finset Point)}

def roundPacket : Descent.Program := .seq 0 Prepare.Operand.Index.roundTrip send

structure Shipment (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Merger.Physical.Cell) (S : Finset Point) (n : ℕ)
    (s u : Machine) (J : Rows 9) (xs : List (Finset Point)) (time : ℕ) : Prop where
  stage : ∃t L cost,Prepare.Operand.Index.Journey hs ranks d p H node x S n s t L xs cost ∧
    Extends L J ∧ External d L J (packet S p) (u.reg 2) ∧
    time=cost+56*(packet S p).length+296
  output : Window d p S node (Upward.output u J)
  clear : u.reg 8=.nil
  saved : Hands s u
  peak : u.size≤s.size+14*reports p xs+2*(packet S p).length

variable {delivery : Shipment hs ranks d p H node x S n s u J xs work}

theorem Shipment.bound (out : Shipment hs ranks d p H node x S n s u J xs work) :
    xs.length=n+1 ∧ (∀U∈xs,p∈UpperChain U ∧ U⊆S) ∧
    work+7000*remaining p xs+13944*(packet S p).length ≤ prepaid S xs+296 := by
  obtain ⟨_,_,_,journey,_,_,rfl⟩ := out.stage
  obtain ⟨len,sub,cost⟩ := journey.bound
  exact ⟨len,sub,by omega⟩

theorem Shipment.report (out : Shipment hs ranks d p H node x S n s u J xs work) :
    ∃L,Extends L J ∧ External d L J (packet S p) (u.reg 2) := by
  obtain ⟨_,_,_,_,ext,packet_,_⟩ := out.stage
  exact ⟨_,ext,packet_⟩

theorem Shipment.stable (out : Shipment hs ranks d p H node x S n s u J xs work)
    {q : Point} (kept : readable d H q) : readable d J q := by
  obtain ⟨_,_,_,journey,ext,_⟩ := out.stage
  obtain ⟨a,b⟩ := journey.stable kept
  exact ⟨Merger.Physical.SourceSplice.Extends.read ext a,
    Merger.Physical.SourceSplice.Extends.read ext b⟩

theorem locators (trail : Trail hs ranks d p H node x (n+1) S)
    {q : Point} (mem : q∈S) : readable d H q := by
  cases trail with
  | more v _ =>
    obtain ⟨z,⟨r,rd,hx,hy⟩,id,eq⟩ := (Finset.mem_union.mp mem).elim (leafBase v.lhs) (leafBase v.rhs)
    rw [eq] at hx hy
    unfold readable
    rw [←id]
    have live := v.pair.extends_ _ _ rd
    exact ⟨Option.map_eq_some_iff.mpr ⟨_,live,hx⟩,Option.map_eq_some_iff.mpr ⟨_,live,hy⟩⟩

theorem Shipment.locators (out : Shipment hs ranks d p H node x S n s u J xs work)
    (trail : Trail hs ranks d p H node x (n+1) S) {q : Point} (mem : q∈S) :
    readable d H q ∧ readable d J q :=
  ⟨Upward.locators trail mem,out.stable (Upward.locators trail mem)⟩

theorem roundPacket_runs (trail : Trail hs ranks d p H node x (n+1) S)
    (layout : Prepare.Operand.Index.Layout H node)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (arg : s.reg 0=.ptr (d.base p)) (slot : s.reg 2=.ptr x.addr) :
    ∃u k J next xs time,roundPacket.Runs s u time (s.size+14*reports p xs+2*(packet S p).length) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Shipment hs ranks d p H node x S n s u J xs time := by
  obtain ⟨t,a,L,b,xs,time,call,ok_,held,alive,res⟩ :=
    Prepare.Operand.Index.roundTrip_runs trail layout ok closed arg slot
  obtain ⟨u,k,J,next,send_,after_,kept,closed_,win,nil_,same,ext,actual,size⟩ :=
    send_runs ok_ alive res.output res.clear
  have peak : u.size≤s.size+14*reports p xs+2*(packet S p).length := by
    rw [size]
    exact Nat.add_le_add_right res.peak _
  refine ⟨u,k,J,next,xs,time+56*(packet S p).length+296,
    (Routine.seq_runs 0 call send_).mono (by omega) (by omega),after_,held.trans kept,closed_,
    ⟨t,L,time,res,ext,actual,rfl⟩,win,nil_,?_,peak⟩
  exact fun i hi => (same i hi).trans (res.saved i hi)

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
