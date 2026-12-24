module

public import DCH.Hull.ChartSlotCompanionDispatch
import Mathlib.Tactic

/-! A measured path from the primary deletion entry to the next density check, including the allocation of the return locator. -/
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

structure Arrived (hs : Merger.Spec op rel φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (out : Block rel) (root : ℕ) (x : Cell) (src dst_ : Driver)
    (K heap : Rows 9) (xs : List (Finset Point)) (work i : ℕ) : Prop where
  receipt : ∃u J, ReturnedPacket hs ranks d p H out root x (local37 src) (local37 u) K J xs work ∧
    Extends J heap ∧ (fetch dst_).reg 0=u.reg 2
  pointer : (fetch dst_).reg 2=.ptr i
  header : (fetch dst_).reg 12=.ptr root
  detached : Detached d heap p i
  packet : Separate d K heap (Grove.packet out.lines p) ((fetch dst_).reg 0)
  saved : Grove.Hands (local37 src) (local37 dst_)

theorem arrive_runs (tree : Family hs ranks ∅ d H out root X)
    (joined : 1<out.weight) (hx : x∈X) (pt : x.point=p) (old : Vacant d H root out.lines)
    (ok : Descent.Ready (local37 src) H mate arena frame) (closed : Lift.Closed H)
    (arg : src.reg 0=.ptr (d.base p)) (slot : src.reg 2=.ptr x.addr) :
    ∃u k K heap next xs work i,
      arrive.Runs src u (work+92) (src.size+space p out.lines xs+2) ∧
      Start (fetch u) k frame heap next ∧ Lift.Kept H arena mate heap k next ∧
      Arrived hs ranks d p H out root x src u K heap xs work i := by

  obtain ⟨a,k,K,J,next,xs,work,go,ready,kept,alive,path,base⟩ :=
    dispatchPacket_runs tree joined hx pt old ok closed arg slot
  obtain ⟨b,z,heap,last_,i,run,after,sub,keep,hd,ptr,addr,detached,news⟩ :=
    issueReturn_runs a ready alive path.read base path.parent (by
      obtain ⟨_,tr⟩ := path.levels
      obtain ⟨_,_,_,cnt,_⟩ := tr.output.stored
      exact read_live cnt.chain.forward.1) path.packet
  have eq : fetch (sendBack a b)=b := RegisterMap.gather_store ..
  have peak := go.output_size
  obtain ⟨_,trip⟩ := path.levels
  refine ⟨sendBack a b,z,K,heap,last_,xs,work,i,(Routine.seq_runs 0 go (through run)).mono
    (by omega) (by omega),eq.symm ▸ after,kept.trans keep,⟨a,J,path,sub,?_⟩,?_,?_,detached,?_,?_⟩
  · rw [eq,hd]
  · rw [eq,ptr]
  · rw [eq,addr]
  · rw [eq]
    exact news
  intro j h
  exact (backed a b j h).trans (trip.saved j h)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
