module

public import DCH.Hull.ChartSlotCompanionFlatBirth
import Mathlib.Tactic

/-! Reserve a private continuation on Join. Its coordinate is strictly above a certified hull vertex. -/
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

def lifted (p : Point) : Point := (p.1,p.2+1)

theorem fresh_above (hit : p∈UpperChain S) : lifted p∉S := by
  intro bad
  have h := upperVertex_top (mem_upperChain.mp hit) (y:=p.2+1) (subset_upperClosure S bad)
  linarith

def inspectHead : Script 16 9 := ops [
  .read 13 1 3,.read 3 0 4,.read 4 0 5,.read 4 1 6,
  .assignment (.constant 1 7),.assignment (.arithmetic .add 6 7 6),
  .assignment (.copy 13 12),.assignment (.clear 0)]

def prepareBase : Script 16 9 := ops [.write 13 0 5,.write 13 1 6,.assignment (.copy 13 1)]
def prepareCell : Script 16 9 := ops [.write 13 0 1,.assignment (.copy 13 2)]

def sentinel : Routine 16 9 := .seq 0 (inspectHead.code 0)
  (.seq 0 JoinLevel.alloc (.seq 0 (prepareBase.code 0) (.seq 0 JoinLevel.alloc (prepareCell.code 0))))

def scanned (m : ExtractorMove.Mem) (root : ℕ) (x : Cell) :=
  (((((m.put 3 (.ptr x.addr)).put 4 (.ptr x.base)).put 5 (.scalar x.point.1)).put 6
    (.scalar x.point.2)).put 7 (.scalar 1)).put 6 (.scalar (x.point.2+1)) |>.put 12 (.ptr root) |>.put 0 .nil

theorem inspectHead_exec
    (top : m.reg 13=.ptr root) (hd : FingerTree.Code.read m.heap root 1=some (.ptr x.addr))
    (src : FingerTree.Code.read m.heap x.addr 0=some (.ptr x.base))
    (payload : Merger.Physical.Base m.heap x) :
    inspectHead.exec m=some (scanned m root x) := by
  obtain ⟨r,rd,first⟩ := Option.map_eq_some_iff.mp hd
  obtain ⟨s,lk,edge⟩ := Option.map_eq_some_iff.mp src
  obtain ⟨t,h,u,v⟩ := payload
  simp [inspectHead,Merger.Physical.BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,top,rd,first,lk,edge,h,u,v,
    Arithmetic.eval,scanned,Store.put]

def sentinelRow (p : Point) := Function.update (Function.update JoinLevel.blank 0 (.scalar p.1)) 1 (.scalar p.2)

def extended (m : ExtractorMove.Mem) (p : Point) : ExtractorMove.Mem :=
  ⟨Function.update (Function.update m.reg 13 (.ptr (JoinLevel.rootOf m.heap))) 1 (.ptr (JoinLevel.rootOf m.heap)),
    m.heap.insert (JoinLevel.rootOf m.heap) (sentinelRow p)⟩

def linked (m : ExtractorMove.Mem) (b : ℕ) : ExtractorMove.Mem :=
  ⟨Function.update (Function.update m.reg 13 (.ptr (JoinLevel.rootOf m.heap))) 2 (.ptr (JoinLevel.rootOf m.heap)),
    m.heap.insert (JoinLevel.rootOf m.heap) (Function.update JoinLevel.blank 0 (.ptr b))⟩

theorem prepareBase_exec (one : m.reg 5=.scalar p.1) (two : m.reg 6=.scalar p.2) :
    prepareBase.exec (JoinLevel.allocated m)=some (extended m p) := by
  simp [prepareBase,Merger.Physical.BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,extended,JoinLevel.allocated,
    Store.put,one,two,sentinelRow,Finmap.insert_insert]

theorem prepareCell_exec (arg : m.reg 1=.ptr i) :
    prepareCell.exec (JoinLevel.allocated m)=some (linked m i) := by
  simp [prepareCell,Merger.Physical.BridgeCode.ops,Script.exec,Atom.exec,Assignment.eval,linked,JoinLevel.allocated,
    Store.put,arg,Finmap.insert_insert]

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
