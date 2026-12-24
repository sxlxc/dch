module

public import DCH.Hull.ChartSlotCompanionFlatUpdate
import Mathlib.Tactic

/-! Stitch one lower occurrence to its permanent base and stop both stack directions. -/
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

def patch (H : Rows 9) (x : Cell) :=
  let a := setField H x.base 3 .nil
  let b := setField a x.base 5 (.ptr x.addr)
  let c := setField b x.base 6 (.ptr x.addr)
  let d := setField c x.addr 4 .nil
  setField d x.addr 5 .nil

def join : ExtractorMove.Code :=
  ops [.read 10 0 9,.write 9 3 13,.write 9 5 10,.write 9 6 10,
       .write 10 4 13,.write 10 5 13,.read 10 1 10]

def joined (m : ExtractorMove.Mem) (x : Cell) (X : List Cell) : ExtractorMove.Mem :=
  ⟨((m.put 9 (.ptr x.base)).put 10 (head X)).reg,patch m.heap x⟩

theorem join_exec (ch : Merger.Physical.Chain m.heap 1 (x::X))
    (arg : m.reg 10=.ptr x.addr) (nil_ : m.reg 13=.nil) :
    join.exec m=some (joined m x X) := by
  have ne : x.addr≠x.base := no_base ch List.mem_cons_self List.mem_cons_self
  obtain ⟨row,rd,pt,next_,⟨v,lk,_⟩,_⟩ := ch
  simp [join,ops,Script.exec,Atom.exec,joined,patch,setField,Store.put,arg,nil_,
    rd,pt,next_,lk,Finmap.lookup_insert_of_ne _ ne,Function.update]

theorem change (ch : Merger.Physical.Chain H 1 (x::X)) : Update [x] H (patch H x) := by
  have ne : x.addr≠x.base := no_base ch List.mem_cons_self List.mem_cons_self
  have a : x.addr∈H.keys := ch.live _ (List.mem_map_of_mem List.mem_cons_self)
  have b : x.base∈H.keys :=
    Finmap.mem_of_lookup_eq_some (Chain.hasPayload ch List.mem_cons_self).2.choose_spec.1
  let u := setField H x.base 3 .nil
  let v := setField u x.base 5 (.ptr x.addr)
  let w := setField v x.base 6 (.ptr x.addr)
  let z := setField w x.addr 4 .nil
  have p1 : x.base∈u.keys := by simp [u,set_keys,b]
  have p2 : x.base∈v.keys := by simp [v,set_keys,p1]
  have p3 : x.addr∈w.keys := by simp [w,v,u,set_keys,a]
  have p4 : x.addr∈z.keys := by simp [z,set_keys,p3]
  change Update [x] H (setField z x.addr 5 .nil)
  refine ⟨by simp [z,w,v,u,set_keys],?_,?_⟩
  · intro i f off
    simp only [set_read p4,z,set_read p3,w,set_read p2,v,set_read p1,u,set_read b]
    obtain ⟨p,q⟩ := off _ List.mem_cons_self
    split_ifs <;> grind
  intro y hy
  have eq : y=x := by simpa using hy
  subst y
  simp [Links,set_read p4,z,set_read p3,w,set_read p2,v,set_read p1,u,set_read b,ne.symm]

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
