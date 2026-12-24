module

public import DCH.Hull.ChartSlotCompanionFlatJoin
import Mathlib.Tactic

/-! The stack pass on the lower hull follows successive pointers exactly once, allocating no records. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
open PointerMachine HeapFrame JoinDelete JoinDelete.Physical ExtractorGate
open Merger.Physical (Cell Extends)
open Merger.Physical.SourceSplice (setField set_read set_keys Thread)
open Merger.Physical.SharedHandle (Creation.Ready)
open Merger.Physical.SharedHandle.Alignment (Item locate addresses)
open scoped Classical

variable {H K J L : Rows 9} {A B : List Cell} {d : JoinDelete.Physical.Directory}
  {S T : Finset Point} {l r child leaf root : ℕ} {m : ExtractorMove.Mem}
variable (q : Mounted H K d S T A B l r child leaf root)

open Merger.Physical (head Chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
variable {X : List Cell} {s : ExtractorMove.Mem} {pivot : Cell}

open Grove.Prepare (PublicHeader)
variable {i : ℕ} {c : Cell}

open Grove.Prepare (PayloadAt TaggedRow)
open Grove.Prepare.Operand.Index (Indexed cache_address)
open JoinDelete.Physical.ForkPath (Detached Packet)
variable {p : Point} {w : Word} {ps : List Point}

open Paper
variable {a b : Tree} {send : Bool} {rep : Rows 9 → Tree → Prop}
  {budget : ℕ} {Q : Routine 16 9} {step : PhysicalStep Paper.Cache} {live : Point → Bool}

open Paper.Refresh (Placed Origin operation run_origin)
variable {cache : Paper.Cache} {table : Merger.LocatorTable} {f : Form}

open Lift (Start Kept reg directory)
open Lift.Companion (Packed native pin packed packed_runs withMarker)
variable {s_ : Lift.Companion.Packed 16} {arena frame : Rows 6} {heap : Rows 9}
  {mate : ℕ → ℕ} {g : Names}


open Lift.Companion (allocate allocated growing_allocate)
open Grove.Upward (readable External)
open PointerMachine.RecordFields
open FingerTree.Code.Link
variable {u v : Lift.Raw 26} {base : ℕ}

variable {t : Lift.Companion.Packed 16} {back : Rows 6} {next : ℕ → ℕ}

open Grove (Family)

variable {src : Driver}

open Grove Grove.Prepare Grove.Prepare.Operand.Index
open Parametric Kinetic
open Outer (Block)
variable {σ : Type} {op : Merger.Operations σ}
  {rel : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rel φ C} {ranks : Finset ℕ}
  {x y : Cell} {node n : ℕ} {xs : List (Finset Point)} {work : ℕ}
  {before after_ : Descent.Machine} {last_ : Destination hs ranks d p K}
  {mid dst : ExtractorMove.Mem} {out : Block rel}

open Merger.Physical.SharedHandle.Retained (read_live)
open Merger.Physical.SourceSplice (Extends.read)

variable {left right : Block rel} {Y : List Cell}

open Grove.Upward (Shipment roundPacket reports prepaid)
open JoinDelete.ReplyPath (remaining)


variable {dst_ : Driver}

variable {obj : Bearing hs ranks d K out root}
  {deck : Bearing hs ranks d K ((BlockState.primary hs).erase out p).ret root}

open Paper.Refresh (LowerTree)
open Lift.Companion (launch)
variable {target : Driver} {used : ℕ} {end_ : ExtractorMove.Mem}
local notation "halo" => native (fetch dst_) heap
local notation "delta" => Grove.packet out.lines p


namespace Flat

open Paper.Refresh (Promote.Leaf Promote.Stacks)
open Merger.Physical.SourceSplice (Chain.hasPayload build_chain chain_fields)
open Merger.Physical (Base)
variable {z : Cell} {f₀ : Fin 9}

def pass : Routine 16 9 :=
  .repeatWhile (.equal 13 14) 0 (.branch (.equal 10 13) (stop.code 0) (join.code 0))

theorem pass_runs (ch : Merger.Physical.Chain m.heap 1 X)
    (cur : m.reg 10=head X) (zero : m.reg 13=.nil) (flag_ : m.reg 14=.nil)
    (uniq : (X.map Cell.addr).Nodup) (distinct : (X.map Cell.point).Nodup) :
    ∃s,pass.Runs m s (17*X.length+5) m.size ∧ Update X m.heap s.heap ∧
      ∀i : Fin 16,i≠9 → i≠10 → i≠14 → s.reg i=m.reg i := by
  induction X generalizing m with
  | nil =>
    let t := m.put 14 (.scalar 1)
    have done_ : stop.exec m=some t := by simp [stop,assign,Script.exec,Atom.exec,Assignment.eval,t]
    have yes : (Comparison.equal 13 14).target m=some true := by
      simp [Comparison.target,zero,flag_]
    have hit : (Comparison.equal 10 13).target m=some true := by
      simp [Comparison.target,zero,cur,head]
    have no : (Comparison.equal 13 14).target t=some false := by
      simp [Comparison.target,t,Store.put,Function.update,zero]
    have test := Routine.branch_runs (Q:=join.code 0) hit (stop.sound 0 done_).1
    have last : pass.Runs t t 1 t.size := Routine.while_done no

    exact ⟨t,(Routine.while_step yes test last).mono le_rfl (by simp [t,Store.put,Store.size]),
      ⟨rfl,fun _ _ _ => rfl,by simp⟩,fun i _ _ ne => Function.update_of_ne ne ..⟩
  | cons x X ih =>
    have yes : (Comparison.equal 13 14).target m=some true := by
      simp [Comparison.target,zero,flag_]
    have hit : (Comparison.equal 10 13).target m=some false := by
      simp [Comparison.target,zero,cur,head]
    let t := joined m x X
    have go : join.exec m=some t := join_exec ch cur zero
    have test := Routine.branch_runs (P:=stop.code 0) hit (join.sound 0 go).1
    have patch_ : Update [x] m.heap t.heap := change ch
    obtain ⟨absent,ud⟩ := List.nodup_cons.mp uniq
    obtain ⟨apart,dd⟩ := List.nodup_cons.mp distinct
    have rest : Merger.Physical.Chain m.heap 1 X := ch.choose_spec.2.2.2.2
    obtain ⟨s,run,more,stable⟩ := ih (m:=t) (patch_.chain rest)
      (by simp [t,joined,Store.put]) zero flag_ ud dd
    have sz : t.size=m.size := congrArg Finset.card patch_.keys
    refine ⟨s,(Routine.while_step yes test run).mono ?_ ?_,
      patch_.merge more ch absent apart,?_⟩
    · simp only [List.length_cons,show join.cost=14 by rfl]
      omega
    · simp [sz]
    intro i n g l
    rw [stable i n g l]
    simp [t,joined,Store.put,n,g]

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
