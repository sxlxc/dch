module

public import DCH.Hull.ChartSlotCompanionArrive
import Mathlib.Tactic

/-! The exact lower merger, its private source lists and both input trees are available for the recursive promotion. -/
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

structure Remaining (obj : Bearing hs ranks d K out root) (L : Rows 9) : Prop where
  old : Extends obj.sub L
  left : Family hs ranks ∅ d L obj.left obj.i obj.A
  right : Family hs ranks ∅ d L obj.right obj.j obj.B
  level : JoinLevel.Root L obj.child obj.pair.fork.childDir obj.i obj.j obj.pair.fork.lower
  list : JoinVisibility.HullList d L out.lines obj.pair.fork.lower
  inputs : let x := obj.pair.fork.lowerCache
    Merger.Physical.SharedHandle.Creation.Ready ⟨x.regs,L⟩
      (inputsAt false obj.left.lines obj.right.lines) obj.pair.fork.childDir x.l x.r x.a x.b x.entries

theorem Bearing.counted (obj : Bearing hs ranks d K out root) : Counted obj.sub obj.i :=
  ⟨_,obj.lhs.current.count⟩

theorem Bearing.remaining (obj : Bearing hs ranks d K out root)
    (ex : Extends K m.heap) : Remaining obj (obj.pair.kept m) := by
  have old := obj.pair.kept_old ex
  obtain ⟨level,rows⟩ := obj.pair.kept_lower ex obj.owners_ obj.counted
  refine ⟨old,obj.lhs.extend old,obj.rhs.extend old,level,?_,obj.pair.kept_directory ex ?_⟩
  · rw [obj.points]
    exact rows

  intro c hc
  have mem {X : List Cell} (ch : Merger.Physical.Chain obj.sub 1 X) (h : c∈X) :
      c.base∈obj.sub.keys :=
    Finmap.mem_of_lookup_eq_some (Merger.Physical.SourceSplice.Chain.hasPayload ch h).2.choose_spec.1
  exact (List.mem_append.mp hc).elim (mem obj.lhs.current.hull.chain) (mem obj.rhs.current.hull.chain)

theorem Arrived.extends_ (ready : Arrived hs ranks d p H out root x src dst_ K heap xs work i) :
    Extends K heap := by
  obtain ⟨_,_,path,ext,_⟩ := ready.receipt
  exact path.extends_.trans ext

theorem Arrived.active (ready : Arrived hs ranks d p H out root x src dst_ K heap xs work i) :
    Nonempty (Bearing hs ranks d K ((BlockState.primary hs).erase out p).ret root) := by
  obtain ⟨_,_,path,_⟩ := ready.receipt
  exact path.awake

def dead (i : ℕ) (d : JoinDelete.Physical.Directory) (p : Point) : Cell := ⟨i,d.base p,p⟩

theorem Arrived.enter (ready : Arrived hs ranks d p H out root x src dst_ K heap xs work i)
    (more : (out.lines.erase p).Nonempty) (store : a.store=out.lines.erase p)
    (resident : Remaining deck (deck.pair.kept (native (fetch dst_) heap)) →
      rep (deck.pair.kept (native (fetch dst_) heap)) a) :
    deck.pair.Entered rep (native (fetch dst_) heap) (dead i d p) true (Grove.packet out.lines p) a := by
  have ex := ready.extends_.trans (marker_ext heap)

  obtain ⟨_,_,path,_⟩ := ready.receipt
  have pts := deck.points.symm.trans path.points
  exact ⟨ex,deck.index,deck.owners_,deck.counted,ready.pointer,ready.header,
    pts.symm ▸ more,store.trans pts.symm,Detached.more ready.detached (marker_ext _),
    by rw [pts];exact Finset.notMem_erase _ _,fun _ => Separate.grow ready.packet (marker_ext _),
    resident (deck.remaining ex)⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
