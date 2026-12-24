module

public import DCH.Hull.ChartSlotCompanionPayloads
import Mathlib.Tactic

/-! The first request returns its ordered packet on the original chart ports, including the parent handle and removed locator. -/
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

structure Replied (d : JoinDelete.Physical.Directory) (src target : Driver)
    (J : Rows 9) (root i : ℕ) (p : Point) (ps : List Point) : Prop where
  held : Grove.Hands (local37 src) (local37 target)
  packet : Packet d J ps (target.reg 2)
  returned : target.reg 37=.ptr i
  parent : target.reg 4=.ptr root
  detached : Detached d J p i

theorem Arrived.replied (ready : Arrived hs ranks d p H out root x src dst_ K heap xs work i)
    (called : deck.pair.Reopened rep (dead i d p) true delta step a cache table f end_ b
      t back frame J next used (fetch dst_) heap) :
    Replied d src (sendBack dst_ t) J root i p delta := by
  obtain ⟨st⟩ := called.packed
  have atBase : d.base p∈heap.keys :=
    Finmap.mem_of_lookup_eq_some ready.detached.payload.2.choose_spec.1
  have atSlot := read_live ready.detached.payload.1
  have atRoot := Finmap.mem_of_lookup_eq_some (ready.extends_ _ _ deck.pair.parent.data)
  have ports (j : Fin 16) :
      (sendBack dst_ t).reg (layout (reg (pin j)))=HeapFrame.word st.route (end_.reg j) :=
    (RegisterMap.inside _ _ _ _).trans (st.arg j)

  refine ⟨fun j hj => (backed dst_ t j hj).trans (ready.saved j hj),?_,?_,?_,
    st.detached called.native.returned atBase atSlot⟩
  · change Packet d J delta ((sendBack dst_ t).reg (layout (reg (pin (0 : Fin 16)))))
    rw [ports]
    have active : Separate d K (withMarker heap) delta ((fetch dst_).reg 0) :=
      Separate.grow ready.packet (marker_ext _)
    exact same_packet active (fun _ h => st.held h) (st.packet (called.native.packet rfl))
  · change (sendBack dst_ t).reg (layout (reg (pin (2 : Fin 16))))=_
    rw [ports,called.native.slot,HeapFrame.word]
    exact congrArg Word.ptr (st.held atSlot)
  change (sendBack dst_ t).reg (layout (reg (pin (12 : Fin 16))))=_
  rw [ports,called.native.parent,HeapFrame.word,st.held atRoot]

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
