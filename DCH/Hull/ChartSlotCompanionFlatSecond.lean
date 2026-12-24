module

public import DCH.Hull.ChartSlotCompanionFlatPrimary
import Mathlib.Tactic

/-! Eliminate the logical replacement wrapper on revisiting the rebuilt extractor. -/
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

structure Second (first : First q pivot ps cache table n_ b) (p : Point) (take : Bool) where
  dest : ExtractorMove.Mem
  result : Tree
  ticks : ℕ
  dir : ℕ
  ans : CallResult Paper.Cache
  loc : LocatorTable
  v : Cell
  go : (Promote.delete take).Runs (n_.put 0 (.ptr (d.base p))) dest ticks (n_.size+4*b.store.card)
  erased : result.store=b.store.erase p
  checked : CheckedRun.atForm publicOps (fun _ => true) (.branch true .leaf .leaf) b p result (report_ b p)
  parent : dest.reg 12=.ptr root
  addr : v∈q.fork.upper
  point : v.point=p
  slot : dest.reg 2=.ptr v.addr
  output : take=true → Packet d dest.heap (report_ b p) (dest.reg 0)
  counts : Counts dest.heap root child leaf first.sib.store (first.ys.toFinset.erase p)
  resident : Paired d dir dest.heap ans.state (inputsAt true (first.ys.toFinset.erase p) first.sib.store) loc
  active : ∃k pre post, q.fork.upper=pre++v::post ∧ Extends k dest.heap ∧
    ForkPath.Active d root pre post v k result ∧
    Paired d dir k ans.state (inputsAt true (first.ys.toFinset.erase p) first.sib.store) loc ∧
    (take=true → PacketCopy.FreshPacket d k dest.heap (report_ b p) (dest.reg 0))

  edit : ∃u w : ExtractorMove.Local,
    Response Borrowed.Compact.Zig.algorithm d dir u w first.cm (inputsAt true first.ys.toFinset first.sib.store)
      first.tab true p [] ans loc
  ordered : ans.output=(report_ b p).map loc.locate
  fee : ticks+credit₀ ans.state≤credit₀ first.cm+(rate₀+2114)*(1+(report_ b p).length)

theorem First.second (first : First q pivot ps cache table n_ b)
    (hit : p∈UpperChain b.store) (take : Bool) :
    Nonempty (Second first p take) := by
  obtain ⟨dest,z,ticks,dir,ans,loc,pre,post,v,k,run,removed,done_,counts,parent,
    split,point,active,ext,addr,out,held,paired,edit,ordered,fee⟩ := first.access p hit take
  have old : v∈q.fork.upper := by rw [split];simp
  exact ⟨dest,z,ticks,dir,ans,loc,v,run,removed,done_,parent,old,point,
    addr,fun yes => (out yes).1,counts,paired,
    ⟨k,pre,post,split,ext,active,held,fun yes => (out yes).2⟩,edit,ordered,fee⟩

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
