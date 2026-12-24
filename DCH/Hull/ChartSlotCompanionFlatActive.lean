module

public import DCH.Hull.ChartSlotCompanionFlatRun
import Mathlib.Tactic

/-! Keep the issued primary request, new root and pending packet in a common physical chart. -/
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

variable {q}

variable (setup : Setup q m s) (ext : Extends K m.heap) (own : Owners H d leaf (S∪T))

open Paper.Refresh

variable (count : Counted H l)

open Merger.Physical.SourceSplice (shell_same base_not_shell ptr)
variable (index : Grove.Prepare.Operand.Index.Indexed q)

open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "credit₀" => (Merger.Physical.Handle.potential (Uniform.potential meter))
local notation "rate₀" => (Uniform.rate meter+412+437)
local notation "leafStep" => (CheckedRun.atForm publicOps (fun _ => true) Form.leaf)
variable {sib : Node Paper.Cache} {ys : List Point} {cm : Paper.Cache} {tab : Merger.LocatorTable}

variable {n_ : ExtractorMove.Mem}

open Lift.Companion (Open launch_runs finish finish_runs)

def primary : Stage := .seq 0 arrive (RegisterMap.program (launch execute) layout)
def later (take : Bool) : Stage := RegisterMap.program (finish (Promote.delete take)) layout

structure ActiveCall (q : Mounted H K d S T A B l r child leaf root)
    (pivot : Cell) (ps : List Point) (cache : Paper.Cache) (table : Merger.LocatorTable)
    (n_ : ExtractorMove.Mem) (b : Tree) (t : Lift.Companion.Packed 16) (heap J : Rows 9)
    (back frame : Rows 6) (next : ℕ → ℕ) (used : ℕ) where
  sub : Extends K heap
  native : First q pivot ps cache table n_ b
  packed : Open heap n_ (effort (S∪T).card b) used t back frame J next
  paid : used≤44*effort (S∪T).card b+9

theorem replied (ready : Arrived hs ranks d p H out root x src dst_ K heap xs work i)
    (called : ActiveCall deck.pair (dead i d p) delta cache table end_ b
      t heap J back frame next used) :
    Replied d src (sendBack dst_ t) J root i p delta := by
  let st := called.packed
  have atBase : d.base p∈heap.keys :=
    Finmap.mem_of_lookup_eq_some ready.detached.payload.2.choose_spec.1
  have atSlot := read_live ready.detached.payload.1
  have atRoot := Finmap.mem_of_lookup_eq_some (ready.extends_ _ _ deck.pair.parent.data)
  have ports (j : Fin 16) :
      (sendBack dst_ t).reg (layout (reg (pin j)))=HeapFrame.word st.route (end_.reg j) :=
    (RegisterMap.inside _ _ _ _).trans (st.arg j)

  refine ⟨fun j hj => (backed dst_ t j hj).trans (ready.saved j hj),?_,?_,?_,
    st.detached called.native.ret atBase atSlot⟩
  · change Packet d J delta ((sendBack dst_ t).reg (layout (reg (pin (0 : Fin 16)))))
    rw [ports]
    have active : Separate d K (withMarker heap) delta ((fetch dst_).reg 0) :=
      Separate.grow ready.packet (marker_ext _)
    exact same_packet active (fun _ h => st.held h) (st.packet called.native.packet)
  · change (sendBack dst_ t).reg (layout (reg (pin (2 : Fin 16))))=_
    rw [ports,called.native.slot,HeapFrame.word]
    exact congrArg Word.ptr (st.held atSlot)
  change (sendBack dst_ t).reg (layout (reg (pin (12 : Fin 16))))=_
  rw [ports,called.native.parent,HeapFrame.word,st.held atRoot]
theorem ActiveCall.handle
    (call : ActiveCall q pivot ps cache table n_ b t heap J back frame next used)
    (hit : p∈UpperChain b.store) :
    d.base p∈heap.keys := by
  rw [call.native.points,←q.fork.upperHull.points] at hit
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hit
  have payload := (Merger.Physical.SourceSplice.Chain.hasPayload
    (call.sub.chain q.parent.level.cells) hc).2
  rw [←q.fork.upperHull.handles _ hc]
  exact Finmap.mem_of_lookup_eq_some payload.choose_spec.1

def budget₁ (m : ℕ) := 24*m+30+tariff m

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
