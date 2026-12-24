module

public import DCH.Hull.ChartSlotCompanionFlatCharge
import Mathlib.Tactic

/-! Run the fresh extractor and expose the exact cache needed for another deletion. -/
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

def execute : Routine 16 9 := .seq 0 adopt (operation (Promote.program.bank 6))

def effort (m : ℕ) (b : Tree) := 24*m+30+ForkPath.clock b

structure First (q : Mounted H K d S T A B l r child leaf root)
    (pivot : Cell) (ps : List Point) (cache : Paper.Cache) (table : Merger.LocatorTable)
    (n_ : ExtractorMove.Mem) (b : Tree) where
  sib : Node Paper.Cache
  ys : List Point
  cm : Paper.Cache
  tab : Merger.LocatorTable
  checked : CheckRun publicOps (.branch true .leaf .leaf) leafStep
    (before_ (lowerState q) cache table) b
  fresh : ∃rep,Rebuilt (Placed d q.fork.upper leaf) publicOps d rep
    (lowerState q) [] root leaf q.fork.upper n_.heap b ∧ Origin d root leaf q.fork.upper rep n_.heap b
  packet : Packet d n_.heap ps (n_.reg 0)
  slot : n_.reg 2=.ptr pivot.addr
  ret : Detached d n_.heap pivot.point pivot.addr
  parent : n_.reg 12=.ptr root
  shape : b.tree=.fork sib (.leaf ys) cm tab
  points : b.store=S∪T
  price : ForkPath.clock b+credit₀ cm≤tariff (S∪T).card
  access : ∀z∈UpperChain b.store,∀take,Promote.Returned d (fun _ => true)
    root child leaf q.fork.upper (n_.put 0 (.ptr (d.base z))) b sib ys cm tab z take

theorem native_run (prior : q.Entered rep m pivot true ps (lowerState q))
    (canonical : vertexFinset (S∪T)=S∪T) (cache : Paper.Cache) (table : Merger.LocatorTable) :
    ∃n_ b,execute.Runs m n_ (effort (S∪T).card b) (m.size+9*(S∪T).card+3) ∧
      Nonempty (First q pivot ps cache table n_ b) := by
  obtain ⟨s,go,setup⟩ := adopt_runs q prior.extends_ prior.arg
  let e := setup.entry_ prior.extends_ prior.owners_ prior.counted prior.index
    (pivot:=pivot) canonical prior.detached prior.absent prior.pointer (prior.report rfl)
  have pts := prior.points
  obtain ⟨n_,b,run,_,check,reb,orig,news,ptr,payload,head,sib,ys,cm,tab,eq,same,later⟩ :=
    e.empty cache table (setup.parent.trans prior.arg)
      (by simpa only [pts,List.toFinset_nil] using setup.counts prior.extends_ prior.owners_)
      (by rw [pts];exact prior.live_) (by rw [pts];exact prior.absent)
  have valid : (lowerState q).tree.Valid Paper.layout :=
    (setup.leaf_ prior.extends_ prior.owners_ prior.counted).points
  have paid := funded (a:=lowerState q) (cache:=cache) (table:=table) check rfl eq valid
    (by rw [pts,initial_need];exact prior.live_) (by rw [pts];exact canonical)

  have size : s.size=m.size := by
    rw [←q.stage_size m]
    unfold Store.size
    rw [setup.updated.keys]
  let u := before_ (lowerState q) cache table
  have zero : ForkPath.clock u=0 := rfl
  unfold u before_ at zero
  refine ⟨n_,b,?_,⟨⟨sib,ys,cm,tab,check,⟨_,reb,orig⟩,news rfl,ptr,payload,head,eq,
    by simpa only [pts,List.toFinset_nil,Finset.union_empty] using same,?_,later⟩⟩⟩
  · rw [chain_length,canonical] at go
    rw [zero,Nat.sub_zero,pts,List.toFinset_nil,
      Finset.union_empty,canonical,Finset.inter_self,size] at run
    exact (Routine.seq_runs 0 go run).mono (by unfold effort;omega) (by omega)
  · rw [zero,Nat.sub_zero,pts] at paid
    exact paid

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
