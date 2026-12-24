module

public import DCH.Hull.ChartSlotCompanionFlatMake
import Mathlib.Tactic

/-! Physical Join and the next Delete on one chart, with a uniform linear charge and preserved locators. -/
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

variable {created : Created hs ranks d out cache table (fetch target) J back frame next used}

/-- Run Join on two represented blocks whose union is in upper convex position.
The checked representation is available before any next deletion is selected. -/
theorem create_delete (ok : Descent.Ready (local37 src) H mate arena frame)
    (closed : Lift.Closed H) (first : src.reg 4=.ptr l) (second : src.reg 22=.ptr r)
    (lhs : Family hs ranks ∅ d H left l A) (rhs : Family hs ranks ∅ d H right r B)
    (dis : Disjoint left.lines right.lines) (balanced : left.weight=right.weight)
    (canonical : vertexFinset (left.lines∪right.lines)=left.lines∪right.lines)
    (more : (left.lines∪right.lines).Nonempty) :
    let sz := span left.lines right.lines
    let out := ((BlockState.primary hs).join left right).ret
    ∃target k J next used cache table,
      ∃c : Created hs ranks d out cache table (fetch target) J k frame next used,
      make.Runs src target (49+useTime sz used) (src.size+useSpace sz used) ∧
      Descent.Ready (local37 target) J next k frame ∧ Lift.Kept H arena mate J k next ∧
      Grove.Hands (local37 src) (local37 target) ∧ target.reg 4=.ptr c.root ∧
      Facing d J c.root (left.lines∪right.lines) c.obj.pair.fork.upper ∧
      49+useTime sz used+8316*credit₀ c.issue.native.cm≤(rates.time+49)*sz ∧
      useSpace sz used≤rates.space*sz ∧

      ∀p∈left.lines∪right.lines,∀take,∃r : Removed c p take sz,
        r.V.result.store=(left.lines∪right.lines).erase p ∧
        Lift.Kept H arena mate r.M r.w r.final ∧
        49+useTime sz used+tailTime used r.spent+13244*credit₀ r.V.ans.state≤(rates.time+49)*sz ∧
        useSpace sz used+2*r.spent≤rates.space*sz := by
  -- The old cache parameters index only the initial logical CheckRun state.
  -- The extractor discards that cache, so this witness performs no physical operation.
  have legal : Merger.Inputs.Legal ⟨[],[]⟩ := by
    simp [Merger.Inputs.Legal,SingletonEdit.Upper.empty]
  obtain ⟨ghost,old⟩ := public_spec.create_total _ legal
  obtain ⟨loc,_⟩ := public_spec.create_correct _ legal ghost old
  obtain ⟨t,k,J,next,used,go,state,kept,ports,⟨c⟩⟩ :=
    make_runs ok closed first second lhs rhs dis balanced canonical more ghost.state loc
  have le := c.le_span dis
  obtain ⟨cost,size⟩ := c.bill_first le
  have eq : ((BlockState.primary hs).join left right).ret.lines=left.lines∪right.lines :=
    (BlockState.primary hs).join_set _ _ dis
  refine ⟨t,k,J,next,used,ghost.state,loc,c,go,state,kept,ports,c.key,
    by rw [←eq];exact c.public_,?_,size,?_⟩
  · rw [Nat.add_mul]
    omega

  intro p hp take
  obtain ⟨r⟩ := c.delete le p (eq.symm ▸ hp) take
  refine ⟨r,?_,kept.trans r.held,?_,r.peak⟩
  · rw [r.V.erased,c.points,eq]
  have two := r.time
  rw [Nat.add_mul]
  omega

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
