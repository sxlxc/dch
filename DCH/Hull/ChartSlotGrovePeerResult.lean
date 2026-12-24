module

public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexRecovered
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Keep the repaired family through the packet copy. The report and the tree come from the same physical ascent. -/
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
theorem packet_tree (tree : Family hs ranks ∅ d H out node X) (hx : x∈X) (pt : x.point=p)
    (trail : Trail hs ranks d p H node x (n+1) out.lines)
    (ok : Descent.Ready s H mate m frame) (closed : Lift.Closed H)
    (arg : s.reg 0=.ptr (d.base p)) (slot : s.reg 2=.ptr x.addr) :
    ∃u k J next xs time,roundPacket.Runs s u time (s.size+14*reports p xs+2*(packet out.lines p).length) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      Shipment hs ranks d p H node x out.lines n s u J xs time ∧
      (Prepare.Operand.Index.TerminalClosure hs ranks d p →
        ∃Y,Family hs ranks ∅ d J ((BlockState.primary hs).erase out p).ret node Y) := by
  obtain ⟨t,a,L,b,xs,time,call,ok_,held,alive,res,recover⟩ :=
    Prepare.Operand.Index.recovery (Prepare.protection hs ranks d p) tree hx pt trail ok closed arg slot
  obtain ⟨u,k,J,next,send_,after_,kept,closed_,win,nil_,same,ext,actual,size⟩ :=
    send_runs ok_ alive res.output res.clear
  have peak : u.size≤s.size+14*reports p xs+2*(packet out.lines p).length := by
    rw [size]
    exact Nat.add_le_add_right res.peak _
  refine ⟨u,k,J,next,xs,time+56*(packet out.lines p).length+296,
    (Routine.seq_runs 0 call send_).mono (by omega) (by omega),after_,held.trans kept,closed_,
    ⟨⟨t,L,time,res,ext,actual,rfl⟩,win,nil_,?_,peak⟩,?_⟩
  · exact fun i hi => (same i hi).trans (res.saved i hi)
  intro complete
  obtain ⟨Y,held⟩ := recover complete
  exact ⟨Y,held.extend ext⟩

end Upward

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove
