module

public import DCH.Hull.ChartSlotCompanionFlatAdopt
import Mathlib.Tactic

/-! Framing of the stack pass across the saved continuation and release of the private upper merger. -/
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

def Off (X : List Cell) (i : ℕ) := ∀x∈X,i≠x.addr ∧ i≠x.base
theorem Update.off (upd : Update X H J) (away : Off X i) (f) :
    FingerTree.Code.read J i f=FingerTree.Code.read H i f :=
  upd.same _ _ (fun x hx => ⟨fun eq => ((away x hx).1 eq).elim,fun eq => ((away x hx).2 eq).elim⟩)

theorem Update.write (upd : Update X H J) (away : Off X i) (live : i∈H.keys) (w : Word) :
    Update X (setField H i 6 w) (setField J i 6 w) := by
  have now : i∈J.keys := upd.keys.symm ▸ live
  refine ⟨by rw [set_keys,set_keys,upd.keys],?_,?_⟩
  · intro j f ok
    rw [set_read now,set_read live,upd.same _ _ ok]
  intro x hx
  have base := (away _ hx).2.symm
  simpa [Links,set_read now,base] using upd.links _ hx

theorem prune_read (H : Rows 9) (xs : List ℕ) (i) (f : Fin 9) :
    FingerTree.Code.read (Reclaim.erased H xs) i f=if i∈xs then none else FingerTree.Code.read H i f := by
  by_cases yes : i∈xs <;> simp [FingerTree.Code.read,Reclaim.erased,MergerOutput.erased_lookup,yes]

theorem Update.prune (upd : Update X H J) {ids : List ℕ} (safe : ∀i∈ids,Off X i) :
    Update X (Reclaim.erased H ids) (Reclaim.erased J ids) := by
  refine ⟨by rw [Reclaim.erase_keys,Reclaim.erase_keys,upd.keys],?_,?_⟩
  · intro j f ok
    rw [prune_read,prune_read,upd.same _ _ ok]
  intro x hx
  have addr : x.addr∉ids := fun h => (safe _ h _ hx).1 rfl
  have base : x.base∉ids := fun h => (safe _ h _ hx).2 rfl
  simpa [Links,prune_read,addr,base] using upd.links _ hx

variable (q)
theorem old_base (own : Owners H d leaf (S∪T)) (hx : x∈q.fork.lower) :
    x.base∈H.keys := by
  have hit : x.point∈S∪T := upperVertices_subset _ (mem_upperChain.mp
    (q.fork.lowerHull.points ▸ List.mem_map_of_mem hx))
  obtain ⟨v,rd,_⟩ := own _ hit
  rw [q.fork.lowerHull.handles _ hx]
  exact Finmap.mem_of_lookup_eq_some rd

theorem headers (own : Owners H d leaf (S∪T)) (h : i∈[root,child,leaf]) :
    Off q.fork.lower i := by
  intro x hx
  exact ⟨fun eq => q.fork.headerApart h (eq.symm ▸ List.mem_map_of_mem
    (f:=Cell.addr) (List.mem_append_left _ hx)),
    fun eq => q.fresh_ _ (q.header h) (eq.symm ▸ old_base q own hx)⟩

theorem privateRows (own : Owners H d leaf (S∪T)) (h : i∈q.fork.upperCache.rows) :
    Off q.fork.lower i := by
  intro x hx
  have mem := List.mem_append_right q.fork.lowerCache.rows h
  exact ⟨fun eq => q.fork.cacheApart mem (eq.symm ▸ List.mem_map_of_mem
    (f:=Cell.addr) (List.mem_append_left _ hx)),
    fun eq => q.fresh_ _ (q.private_ mem) (eq.symm ▸ old_base q own hx)⟩

theorem upperCells (own : Owners H d leaf (S∪T)) (h : i∈q.fork.upper.map Cell.addr) :
    Off q.fork.lower i := by
  intro x hx
  exact ⟨fun eq => q.fork.disjointLevels (List.mem_map_of_mem hx) (eq ▸ h),
    fun eq => q.fresh_ _ (q.upper h) (eq.symm ▸ old_base q own hx)⟩

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
