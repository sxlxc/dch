module

public import DCH.Hull.ChartSlotCompanionFlatHeld
import Mathlib.Tactic

/-! The saved return pointers and displayed interval survive on the exterior frame. -/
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

include setup ext own in
theorem Setup.exterior (hi : i=root ∨ i=leaf ∨ i∈q.fork.upper.map Cell.addr) (f : Fin 9) :
    FingerTree.Code.read (held q s) i f=FingerTree.Code.read (q.kept m) i f := by
  have free : i∉removed q ∧ Off q.fork.lower i := by
    rcases or_assoc.mpr hi with header|top
    · exact ⟨head_out header,headers q own (by simp;tauto)⟩
    exact ⟨outer_out top,upperCells q own top⟩
  rw [held,prune_read,ite_eq_right free.1,(setup.core ext own).off free.2]

include setup ext own count in
theorem Setup.thread :
    Thread (held q s) root q.fork.upper := by
  have old := q.kept_upper ext own
  have same (i) (hi : i∈root::q.fork.upper.map Cell.addr) (f) :=
    setup.exterior ext own (i:=i) ((List.mem_cons.mp hi).imp id Or.inr) f
  refine ⟨old.forward.copy (fun i hi => same i hi _),
    old.backward.copy (fun i hi => same i (by simpa using hi) _),old.unique,
    build_chain _ ((chain_fields old.cells).copy (fun i hi => same i (.tail _ hi) 1)) ?_⟩
  intro c hc
  obtain ⟨edge,base⟩ := Chain.hasPayload old.cells hc
  exact ⟨(same _ (.tail _ (List.mem_map_of_mem hc)) 0).trans edge,
    setup.point_ ext own count base⟩

include setup ext own in
theorem Setup.return_ (ptr : m.reg 2=.ptr i) :
    SavedParent (held q s) root leaf q.fork.upper.length i (s.reg 0) q.fork.upper := by
  have old := q.kept_saved ext own ptr
  have r := setup.exterior ext own (i:=root) (.inl rfl)
  have l := setup.exterior ext own (i:=leaf) (.inr (.inl rfl))
  obtain ⟨v,hv⟩ := old.ownerHead
  obtain ⟨low,good,sep⟩ := old.slots
  rw [setup.news]
  refine ⟨(r 2).trans old.count_,(r 6).trans old.held,(r 7).trans old.saved,
    ⟨v,(l 1).trans hv⟩,old.distinct,fun _ => none,?_,?_⟩
  · intro c hc
    refine ⟨(setup.exterior ext own (.inr (.inr (List.mem_map_of_mem hc))) 5).trans ?_,by simp⟩
    rw [q.kept_read ext (q.upper_off hc)]
    simp [List.mem_map_of_mem (f:=Cell.addr) hc,Merger.Physical.SourceSplice.ptr]
  intro c hc j hj
  exact sep c hc j (List.mem_append_left _ (by simpa using hj))

include setup ext own in
theorem Setup.low {low : Cell → Option ℕ}
    (links : ∀c∈q.fork.upper,ExtractorInstall.Lower (held q s) c (low c)) :
    ∀c∈q.fork.upper,ExtractorInstall.Lower (q.kept m) c (low c) := by

  intro c hc
  have eq := (setup.exterior ext own (.inr (.inr (List.mem_map_of_mem hc))) 5).symm.trans
    (links c hc).downward
  refine ⟨eq,?_⟩
  rw [q.kept_read ext (q.upper_off hc)] at eq
  cases h : low c <;> simp [List.mem_map_of_mem (f:=Cell.addr) hc,h,
    Merger.Physical.SourceSplice.ptr] at eq ⊢

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
