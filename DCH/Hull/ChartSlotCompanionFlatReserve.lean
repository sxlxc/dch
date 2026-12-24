module

public import DCH.Hull.ChartSlotCompanionFlatSentinel
import Mathlib.Tactic

/-! The continuation setup uses exactly two new rows and thirty-two instructions. -/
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

variable {area : Rows 6} {final : ℕ → ℕ}

open ForkPath
open Merger (LocatorTable CallResult)
variable {take : Bool}

variable {first : First q pivot ps cache table n_ b} {M : Rows 9}

variable {call : ActiveCall q pivot ps cache table n_ b (fetch target) heap J back frame next used}

open Lift (translated window renamed_read)
open Grove.Prepare.Operand.Index (create_runs join_growing)
local notation "indexJoin" => Grove.Prepare.Operand.Index.join

open JoinDelete.Physical.JoinLevel (rootOf blank)

def guest (d : JoinDelete.Physical.Directory) (p : Point) (i : ℕ) : JoinDelete.Physical.Directory :=
  {d with base := Function.update d.base p i}

structure Reserved (m s : ExtractorMove.Mem) (d : JoinDelete.Physical.Directory)
    (root : ℕ) (p : Point) (i j : ℕ) : Prop where
  more : Extends m.heap s.heap
  detached : Detached (guest d p i) s.heap p j
  blank_ : s.reg 0=.nil
  slot : s.reg 2=.ptr j
  root_ : s.reg 12=.ptr root

theorem extended_more (m : ExtractorMove.Mem) (p : Point) : Extends m.heap (extended m p).heap := by
  intro i v rd
  have ne : i≠JoinLevel.rootOf m.heap := (Reserve.lt (h:=m.heap) (Finmap.mem_of_lookup_eq_some rd)).ne
  rw [extended,Finmap.lookup_insert_of_ne _ ne,rd]

theorem linked_more (m : ExtractorMove.Mem) (i : ℕ) : Extends m.heap (linked m i).heap := by
  intro j v rd
  have ne : j≠JoinLevel.rootOf m.heap := (Reserve.lt (h:=m.heap) (Finmap.mem_of_lookup_eq_some rd)).ne
  rw [linked,Finmap.lookup_insert_of_ne _ ne,rd]

theorem sentinel_runs (top : m.reg 13=.ptr root)
    (hd : FingerTree.Code.read m.heap root 1=some (.ptr x.addr))
    (src : FingerTree.Code.read m.heap x.addr 0=some (.ptr x.base))
    (payload : Merger.Physical.Base m.heap x) (d : JoinDelete.Physical.Directory) :
    ∃s i j,sentinel.Runs m s 32 (m.size+2) ∧ Reserved m s d root (lifted x.point) i j := by

  let u := scanned m root x
  let b := extended u (lifted x.point)
  let i := JoinLevel.rootOf u.heap
  let j := JoinLevel.rootOf b.heap
  have go := (inspectHead.sound 0 (inspectHead_exec top hd src payload)).1
  have hold := JoinLevel.alloc_runs u
  have fill := (prepareBase.sound 0
    (prepareBase_exec (m:=u) (p:=lifted x.point) rfl rfl)).1
  have next := JoinLevel.alloc_runs b
  have done_ := (prepareCell.sound 0 (prepareCell_exec (m:=b) (i:=i) rfl)).1
  have old : b.heap.lookup i=some (sentinelRow (lifted x.point)) := Finmap.lookup_insert _
  have here : (linked b i).heap.lookup j=some (Function.update JoinLevel.blank 0 (.ptr i)) :=
    Finmap.lookup_insert _
  have eq : (guest d (lifted x.point) i).base (lifted x.point)=i := Function.update_self ..
  refine ⟨linked b i,i,j,?_,(extended_more u _).trans (linked_more b i),
    ⟨⟨?_,_,by rw [eq];exact linked_more b i _ _ old,rfl,rfl⟩,?_⟩,rfl,rfl,rfl⟩
  · refine (Routine.seq_runs 0 go (Routine.seq_runs 0 hold
      (Routine.seq_runs 0 fill (Routine.seq_runs 0 next done_)))).mono (by decide) ?_
    have lt := hold.output_size
    have le : b.size≤(JoinLevel.allocated u).size := fill.output_size
    have bound := next.output_size
    have sz : u.size=m.size := rfl
    omega
  · rw [eq]
    exact Option.map_eq_some_iff.mpr ⟨_,here,rfl⟩
  exact Option.map_eq_some_iff.mpr ⟨_,here,rfl⟩

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
