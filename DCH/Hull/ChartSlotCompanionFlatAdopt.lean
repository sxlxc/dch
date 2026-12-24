module

public import DCH.Hull.ChartSlotCompanionFlatLoop
import Mathlib.Tactic

/-! Start the lower stack walk from the displayed root after detaching the old extractor. -/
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

def seed : ExtractorMove.Code := ops [.read 12 3 9,.read 9 1 10,
  .assignment (.clear 13),.assignment (.clear 14)]
def build : Routine 16 9 := .seq 0 (seed.code 0) pass
def adopt : Routine 16 9 := .seq 0 stage build

theorem build_runs (pointer : m.reg 12=.ptr root)
    (left_ : FingerTree.Code.read m.heap root 3=some (.ptr child))
    (first : FingerTree.Code.read m.heap child 1=some (head X))
    (ch : Merger.Physical.Chain m.heap 1 X)
    (uniq : (X.map Cell.addr).Nodup) (distinct : (X.map Cell.point).Nodup) :
    ∃s,build.Runs m s (17*X.length+14) m.size ∧ Update X m.heap s.heap ∧
      s.reg 0=m.reg 0 ∧ s.reg 2=m.reg 2 ∧ s.reg 12=m.reg 12 := by
  obtain ⟨r,rd,lt⟩ := Option.map_eq_some_iff.mp left_
  obtain ⟨v,lk,start⟩ := Option.map_eq_some_iff.mp first
  let u := (((m.put 9 (.ptr child)).put 10 (head X)).put 13 .nil).put 14 .nil
  have ev : seed.exec m=some u := by
    simp [seed,ops,Script.exec,Atom.exec,Assignment.eval,u,Store.put,pointer,rd,lk,lt,start]
  obtain ⟨s,run,upd,ports⟩ := pass_runs (m:=u) ch rfl rfl rfl uniq distinct

  exact ⟨s,(Routine.seq_runs 0 (seed.sound 0 ev).1 run).mono
    (by simp only [show seed.cost=8 by rfl];omega) (max_le le_rfl le_rfl),upd,
    ports 0 (by decide) (by decide) (by decide),ports 2 (by decide) (by decide) (by decide),
    ports 12 (by decide) (by decide) (by decide)⟩

structure Setup (q : Mounted H K d S T A B l r child leaf root) (m s : ExtractorMove.Mem) : Prop where
  updated : Update q.fork.lower (q.staged m).heap s.heap
  news : s.reg 0=m.reg 0
  pivot : s.reg 2=m.reg 2
  parent : s.reg 12=m.reg 12

theorem adopt_runs (ex : Extends K m.heap) (root_ : m.reg 12=.ptr root) :
    ∃s,adopt.Runs m s (24*(UpperChain (S∪T)).length+29) m.size ∧ Setup q m s := by
  have cur := q.staged_counts ex
  have start : FingerTree.Code.read (q.staged m).heap child 1=some (head q.fork.lower) := by
    rw [q.staged_read ex]
    simpa using Extends.read ex (thread_head q.lowerLevel.level)
  have same (i) (f : Fin 9) (small : f=0 ∨ f=1) :
      FingerTree.Code.read (q.staged m).heap i f=FingerTree.Code.read m.heap i f := by
    rw [q.staged_read ex]
    simp [show f≠5 by omega,show f≠7 by omega]

  have old := ex.chain q.lowerLevel.level.cells
  have ch : Merger.Physical.Chain (q.staged m).heap 1 q.fork.lower := by
    apply build_chain _ ((chain_fields old).copy (fun i _ => same i 1 (by decide)))
    intro x hx
    obtain ⟨edge,base⟩ := Chain.hasPayload old hx
    exact ⟨(same _ 0 (by decide)).trans edge,Merger.Physical.SharedHandle.base_copy base (same _)⟩
  have distinct : (q.fork.lower.map Cell.point).Nodup := by
    rw [q.fork.lowerHull.points]
    exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  obtain ⟨s,go,upd,h0,h2,h12⟩ := build_runs ((q.stage_arg _).trans root_) cur.left start ch
    (List.nodup_cons.mp q.lowerLevel.level.unique).2 distinct
  have len := congrArg List.length q.fork.lowerHull.points
  rw [List.length_map] at len
  refine ⟨s,(Routine.seq_runs 0 (q.stage_runs ex root_) go).mono ?_ ?_,upd,h0,h2,h12⟩
  · omega
  rw [q.stage_size,max_self]

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
