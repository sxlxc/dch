module

public import DCH.Hull.ChartSlotCompanionFlatLeaf
import Mathlib.Tactic

/-! The outer hull and all its point bases occupy records distinct from the smaller leaf being consumed. -/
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

def removed (q : Mounted H K d S T A B l r child leaf root) :=
  child::q.fork.lower.map Cell.addr

def held (q : Mounted H K d S T A B l r child leaf root) (s : ExtractorMove.Mem) :=
  Reclaim.erased (baseHeap q s) (removed q)

theorem held_ext : Extends (held q s) (baseHeap q s) := by
  intro i r rd
  by_cases inside : i∈removed q
  · simp [held,Reclaim.erased,MergerOutput.erased_lookup,inside] at rd
  simpa [held,Reclaim.erased,MergerOutput.erased_lookup,inside] using rd

theorem held_away (h : i∈(held q s).keys) : i∉removed q := by
  rw [held,Reclaim.erase_keys] at h
  exact fun hit => (Finset.mem_sdiff.mp h).2 (List.mem_toFinset.mpr hit)

theorem head_out (h : i=root ∨ i=leaf) : i∉removed q := by
  have distinct := q.fork.ownsNodes.1
  simp at distinct
  intro hit
  rcases List.mem_cons.mp hit with eq|mem
  · grind
  apply q.fork.headerApart (a:=i) (by simp;tauto)
  rw [List.map_append]
  exact List.mem_append_left _ mem

theorem outer_out (h : i∈q.fork.upper.map Cell.addr) : i∉removed q := by
  intro hit
  rcases List.mem_cons.mp hit with eq|mem
  · subst i
    apply q.fork.headerApart (a:=child) (by simp)
    rw [List.map_append]
    exact List.mem_append_right _ h
  exact q.fork.disjointLevels mem h

theorem removed_sub (mem : i∈removed q) : i∈K.keys := by
  apply q.owned_live
  rcases List.mem_cons.mp mem with eq|hit
  · exact q.header (by simp [eq])
  exact q.lower hit

include ext own count in
theorem base_out (cell : Base (q.kept m) x) : x.base∉removed q := by
  obtain ⟨low,hull⟩ := q.kept_lower ext own count
  intro hit
  rcases List.mem_cons.mp hit with eq|mem
  · obtain ⟨r,rd,scalar,_⟩ := cell
    rw [eq,low.data] at rd
    cases Option.some.inj rd
    cases scalar
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
  exact Merger.Physical.SourceSplice.base_not_shell cell (Chain.hasPayload hull.chain hy) eq.symm

include setup ext own in
theorem Setup.stable (absent : i∉removed q) (f : Fin 9)
    (ok : (∀x∈q.fork.lower,Away i f x)) :
    FingerTree.Code.read (held q s) i f=FingerTree.Code.read (q.kept m) i f := by
  rw [held,prune_read,ite_eq_right absent,(setup.core ext own).same _ _ ok]

include setup ext own count in
theorem Setup.point_ (base : Base (q.kept m) x) : Base (held q s) x := by
  refine Merger.Physical.SharedHandle.base_copy base (fun f h =>
    setup.stable ext own (base_out ext own count base) f (fun _ _ => ?_))
  unfold Away
  omega

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
