module

public import DCH.Hull.ChartSlotCompanionFlatJoined
import Mathlib.Tactic

/-! Count both mergers, input links and index initialization directly in terms of the two child hull lengths. -/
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

def span (S T : Finset Point) := 1+(UpperChain S).length+(UpperChain T).length

theorem hull_length (S T : Finset Point) :
    (UpperChain (S∪T)).length≤(UpperChain S).length+(UpperChain T).length := by
  have sub : vertexFinset (S∪T)⊆vertexFinset S∪vertexFinset T := by
    intro x hx
    have mem : x∈(inputsAt false S T).visible := (inputsAt_visible false S T).symm ▸
      (mem_upperChain.mpr (mem_vertexFinset.mp hx))
    have h := upperVertices_subset _ (mem_upperChain.mp mem)
    change x∈((UpperChain S).toFinset∪(UpperChain T).toFinset) at h
    simpa only [upperChain_toFinset] using h
  rw [chain_length,chain_length,chain_length]
  exact (Finset.card_le_card sub).trans (Finset.card_union_le ..)

set_option maxRecDepth 4096 in
theorem joined_native {v : Word} (s : ExtractorMove.Mem)
    (dis : Disjoint S T)
    (a : Root d s.heap S w) (b : Root d s.heap T v)
    (first : s.reg 12=w) (second : s.reg 15=v) :
    ∃ t child leaf root,
      (indexJoin).Runs s t (418*span S T) (s.size+9*span S T) ∧
      (∃ q : Mounted s.heap t.heap d S T a.cells b.cells a.node b.node child leaf root,
        Grove.Prepare.Operand.Index.Indexed q) ∧ Extends s.heap t.heap ∧ t.reg 13=.ptr root := by

  obtain ⟨h,child,leaf,root,birth,⟨fork⟩,_,top,mid_,_⟩ :=
    JoinFork.two_levels_runs s d S T a.cells b.cells a.node b.node a.thread b.thread
      a.hull b.hull (first.trans a.handle) (second.trans b.handle)
  obtain ⟨u,go,fixed,⟨q⟩⟩ :=
    Wire.both_runs h fork dis a.thread b.thread a.hull b.hull mid_ top
  obtain ⟨t,scan,kept,edit,anchors⟩ :=
    seed_runs u q.image ((fixed 12 (by decide)).trans mid_)
      (a.thread.extend q.extends_) (b.thread.extend q.extends_) a.hull.points b.hull.points
  let ready := Grove.Prepare.Operand.Index.staged q edit
  have height := hull_length S T
  rw [←a.length,←b.length] at height
  have run := Routine.seq_runs 0 birth go
  have header := (kept 13 (by decide)).trans ((fixed 13 (by decide)).trans top)
  unfold span
  rw [←a.length,←b.length]
  refine ⟨t,child,leaf,root,(Routine.seq_runs 0 run scan).mono (by omega) ?_,
    ⟨ready,staged_indexed q edit anchors⟩,ready.extends_,header⟩
  have := birth.output_size
  have := go.output_size
  omega

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
