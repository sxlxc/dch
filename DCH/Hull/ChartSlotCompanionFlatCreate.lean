module

public import DCH.Hull.ChartSlotCompanionFlatFacing
import Mathlib.Tactic

/-! Build the indexed lower and upper mergers, check and refresh the extractor immediately. -/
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
variable {j : ℕ}

variable {entry : Entry obj s_ heap}

structure Created (hs : Merger.Spec op rel φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (out : Block rel) (cache : Paper.Cache) (table : LocatorTable)
    (t : Lift.Companion.Packed 16) (J : Rows 9) (back frame : Rows 6)
    (next : ℕ → ℕ) (used : ℕ) where
  K : Rows 9
  root : ℕ
  obj : Bearing hs ranks d K out root
  witness : Lift.Companion.Packed 16
  heap : Rows 9
  entry : Entry obj witness heap
  n_ : ExtractorMove.Mem
  b : Tree
  issue : ActiveCall entry.pair entry.pivot [] cache table n_ b t heap J back frame next used
  points : b.store=out.lines
  canonical : vertexFinset b.store=b.store
  key : t.reg 12=.ptr root
  public_ : Facing d J root out.lines obj.pair.fork.upper

theorem facing_public
    (issue : ActiveCall entry.pair entry.pivot [] cache table n_ b t heap J back frame next used) :
    t.reg 12=.ptr root ∧ Facing d J root out.lines obj.pair.fork.upper := by
  obtain ⟨key,hull,first,len,unique,tag⟩ := issue.visible
  rw [issue.native.points,←obj.points,entry.upper] at hull
  rw [entry.upper] at first len unique tag
  refine ⟨key,⟨hull.chain,hull.points,?_⟩,first,len,unique,tag⟩
  intro c hc
  exact (hull.handles _ hc).trans (entry.fixed _
    (upperVertices_subset _ (mem_upperChain.mp (hull.points ▸ List.mem_map_of_mem hc))))

def rawCreate : Routine 28 6 := .seq 0 birth (.seq 0 reserve (launch execute))
def create : Stage := RegisterMap.program rawCreate layout

def useTime (sz used : ℕ) := 2926*sz+226+7*(27*used+7)
def useSpace (sz used : ℕ) := 18*sz+4+2*(1+used)

theorem rawCreate_runs (start : Start s_ arena frame H mate) (dis : Disjoint left.lines right.lines)
    (lhs : Family hs ranks ∅ d H left l A) (rhs : Family hs ranks ∅ d H right r B)
    (first : s_.reg 12=.ptr l) (second : s_.reg 15=.ptr r) (balanced : left.weight=right.weight)
    (canonical : vertexFinset (left.lines∪right.lines)=left.lines∪right.lines)
    (more : (left.lines∪right.lines).Nonempty) (cache : Paper.Cache) (table : LocatorTable) :
    let sz := span left.lines right.lines
    let out := ((BlockState.primary hs).join left right).ret
    ∃t k J next used, rawCreate.Runs s_ t (useTime sz used) (s_.size+useSpace sz used) ∧
      Start t k frame J next ∧ Lift.Kept H arena mate J k next ∧
      Nonempty (Created hs ranks d out cache table t J k frame next used) := by
  obtain ⟨u,h,K,f,root,go,state,held,_,root_,⟨obj⟩⟩ :=
    birth_runs start dis lhs rhs first second balanced
  have eq : ((BlockState.primary hs).join left right).ret.lines=left.lines∪right.lines :=
    (BlockState.primary hs).join_set _ _ dis
  rw [←eq] at canonical more

  obtain ⟨w,k,heap,mid_,setup,after,more_,⟨entry⟩⟩ := attach_runs obj state root_ canonical more
  obtain ⟨n_,b,exec,⟨post⟩⟩ :=
    native_run entry.before (by rw [←obj.points];exact canonical) cache table
  obtain ⟨t,area,J,next,used,run,done_,kept,paid,⟨st⟩⟩ := launch_runs after exec
  let issue : ActiveCall entry.pair entry.pivot [] cache table n_ b t heap J area frame next used :=
    ⟨entry.sub,post,st,paid⟩
  obtain ⟨key,visible⟩ := facing_public issue
  have pts := post.points.trans obj.points.symm
  refine ⟨t,area,J,next,used,(Routine.seq_runs 0 go (Routine.seq_runs 0 setup run)).mono
    (by unfold useTime;omega) ?_,done_,held.trans (more_.trans kept),
    ⟨K,root,obj,w,heap,entry,n_,b,issue,pts,by rw [pts];exact canonical,key,visible⟩⟩
  have one := go.output_size
  have two := setup.output_size
  unfold useSpace
  omega

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
