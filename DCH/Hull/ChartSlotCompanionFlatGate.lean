module

public import DCH.Hull.ChartSlotCompanionFlatFrame
import Mathlib.Tactic

/-! The lower pass preserves the gate counts and the upper private merger. -/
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

include setup ext own in
theorem Setup.counts : Counts s.heap root child leaf (S∪T) ∅ := by
  obtain ⟨u,v,a,b,c⟩ := q.staged_counts ext
  have eq := setup.updated.off (headers q own (i:=root) (by simp))
  exact ⟨(eq 3).trans u,(eq 4).trans v,(setup.updated.horizontal _ _ (by decide)).trans a,
    (setup.updated.horizontal _ _ (by decide)).trans b,(eq 2).trans c⟩

include setup ext in
theorem Setup.header_ :
    FingerTree.Code.read s.heap root 1=some (head q.fork.upper) ∧
    FingerTree.Code.read s.heap root 0=some (.ptr q.fork.topDir) := by
  obtain ⟨u,v⟩ := q.staged_header ext
  exact ⟨(setup.updated.horizontal _ _ (by decide)).trans u,
    (setup.updated.horizontal _ _ (by decide)).trans v⟩

def armedAt (q : Mounted H K d S T A B l r child leaf root) (s : ExtractorMove.Mem) :=
  armed (loaded s child leaf (S∪T) ∅) root child leaf q.fork.topDir q.fork.upper

def baseHeap (q : Mounted H K d S T A B l r child leaf root) (s : ExtractorMove.Mem) :=
  Reclaim.erased (armedAt q s).heap q.gone

include setup ext own in
theorem Setup.armed : Update q.fork.lower (q.armed_ m).heap (armedAt q s).heap := by
  have live := read_live (q.staged_header ext).1
  change Update q.fork.lower (setField (q.staged m).heap root 6 (m.reg 0))
    (setField s.heap root 6 (s.reg 0))
  rw [setup.news]
  exact setup.updated.write (headers q own (by simp)) live _

include setup ext own in
theorem Setup.core : Update q.fork.lower (q.kept m) (baseHeap q s) :=
  (setup.armed ext own).prune (fun _ hit => privateRows q own (q.gone_subset hit))

include setup ext own in
theorem Setup.upper_ :
    let x := q.fork.upperCache
    Merger.Physical.SharedHandle.Creation.Ready
      ⟨(Store.base (K:=6) (armedAt q s)).reg,(armedAt q s).heap⟩ (inputsAt false (S∪T) ∅)
        q.fork.topDir x.l x.r x.a x.b x.entries := by
  have upd := setup.armed ext own
  have carried := ready_read (q.armed_cache ext) (K:=(armedAt q s).heap)
    (fun _ h f _ _ _ => upd.off (privateRows q own h) f)
    (fun c _ f small => upd.horizontal c.base f (by omega))
  exact ⟨carried.legal,⟨rfl,carried.roots.leftHeader,carried.roots.rightHeader,
    carried.roots.leftSource,carried.roots.rightSource⟩,carried.directory,carried.left,carried.right,
    carried.shells,carried.handles,carried.points,carried.side,carried.refs,carried.reserved,
    carried.separate,carried.privateHeaders⟩

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
