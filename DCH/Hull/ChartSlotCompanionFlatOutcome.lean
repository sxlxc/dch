module

public import DCH.Hull.ChartSlotCompanionFlatSettle
import Mathlib.Tactic

/-! A full primary packet followed by CheckExtractor and the next deletion on the same physical heap. -/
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

structure Outcome (hs : Merger.Spec op rel φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (out : Block rel) (root : ℕ) (x : Cell) (src : Driver)
    (arena frame : Rows 6) (mate : ℕ → ℕ) (cache : Paper.Cache) (table : LocatorTable) where
  dst_ : Driver
  K : Rows 9
  heap : Rows 9
  xs : List (Finset Point)
  work : ℕ
  i : ℕ
  back : Rows 6
  next : ℕ → ℕ
  before : Prefix hs ranks d p H out root x src dst_ K heap xs work i arena back frame mate next
  deck : Bearing hs ranks d K ((BlockState.primary hs).erase out p).ret root
  target : Driver
  area : Rows 6
  J : Rows 9
  final : ℕ → ℕ
  used : ℕ
  n_ : ExtractorMove.Mem
  b : Tree
  issued : ActiveCall deck.pair (dead i d p) (Grove.packet out.lines p) cache table n_ b
    (fetch target) heap J area frame final used
  run : primary.Runs src target (fullTime work used) (src.size+fullSpace p out.lines xs used)
  ready : Descent.Ready (local37 target) J final area frame
  held : Lift.Kept H arena mate J area final
  reply : Replied d src target J root i p (Grove.packet out.lines p)
  points : b.store=out.lines.erase p

  cost : fullTime work used+8316*credit₀ issued.native.cm+7000*remaining p xs+13944*((Grove.packet out.lines p)).length≤
    allowance out.lines p xs
  peak : fullSpace p out.lines xs used≤capacity out.lines p xs
  resume : ∀z∈out.lines.erase p,∀take,Nonempty (Settlement p out.lines xs work issued z take)

theorem primary_runs (tree : Family hs ranks ∅ d H out root X)
    (joined : 1<out.weight) (hx : x∈X) (pt : x.point=p) (old : Vacant d H root out.lines)
    (ok : Descent.Ready (local37 src) H mate arena frame) (closed : Lift.Closed H)
    (arg : src.reg 0=.ptr (d.base p)) (slot : src.reg 2=.ptr x.addr)
    (more : (out.lines.erase p).Nonempty)
    (canonical : vertexFinset (out.lines.erase p)=out.lines.erase p)
    (cache : Paper.Cache) (table : LocatorTable) :
    Nonempty (Outcome hs ranks d p H out root x src arena frame mate cache table) := by
  obtain ⟨dst_,K,heap,xs,work,i,back,next,base,⟨deck⟩⟩ :=
    begin_primary tree joined hx pt old ok closed arg slot
  obtain ⟨target,area,J,final,used,n_,b,issued,run,ready,held,reply,points,cost,peak⟩ :=
    launch_primary base more canonical deck cache table

  refine ⟨dst_,K,heap,xs,work,i,back,next,base,deck,target,area,J,final,used,n_,b,issued,
    run,ready,held,reply,points,cost,peak,?_⟩
  intro z hz take
  obtain ⟨_,_,path,_⟩ := base.2.2.2.receipt
  exact issued.settle (by rw [points];exact canonical) points path.fee z
    (mem_upperChain.mpr (mem_vertexFinset.mp (by rw [points,canonical];exact hz))) take

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
