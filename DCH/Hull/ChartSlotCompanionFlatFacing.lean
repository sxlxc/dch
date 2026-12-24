module

public import DCH.Hull.ChartSlotCompanionFlatEntry
import Mathlib.Tactic

/-! Expose the original root and every public occurrence in order after rebuilding. -/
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

structure Facing (d : JoinDelete.Physical.Directory) (J : Rows 9) (root : ℕ)
    (S : Finset Point) (X : List Cell) : Prop where
  hull : JoinVisibility.HullList d J S X
  head_ : FingerTree.Code.read J root 1=some (head X)
  length : FingerTree.Code.read J root 2=some (.scalar X.length)
  distinct : (root::X.map Cell.addr).Nodup
  header : ∀c∈X,FingerTree.Code.read J c.addr 2=some (.ptr root)

theorem ActiveCall.low
    (issue : ActiveCall q pivot ps cache table n_ b t heap J back frame next used)
    (known : i∈K.keys) (lt : f₀.val<7)
    (rd : FingerTree.Code.read n_.heap i f₀=some w) :
    FingerTree.Code.read J i f₀=some (HeapFrame.word issue.packed.route w) := by
  obtain ⟨r,lk,eq⟩ := Option.map_eq_some_iff.mp rd
  obtain ⟨v,seen,data⟩ := issue.packed.payloads lk
  rw [issue.packed.held (JoinFork.extends_mem issue.sub known)] at seen
  exact Option.map_eq_some_iff.mpr ⟨_,seen,(data _ lt).trans (congrArg _ eq)⟩

theorem ActiveCall.visible
    (issue : ActiveCall q pivot ps cache table n_ b t heap J back frame next used) :
    t.reg 12=.ptr root ∧ Facing d J root b.store q.fork.upper := by
  obtain ⟨_,_,origin⟩ := issue.native.fresh
  have points := origin.displayed

  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,th,_,_,_,_,_,_,refs,_,len⟩ := origin.witness
  have a : root∈K.keys := Finmap.mem_of_lookup_eq_some q.parent.data
  have fixed (i) (h : i∈K.keys) := issue.packed.held (JoinFork.extends_mem issue.sub h)
  have ch := issue.packed.chain th.cells
  rw [untouched_cells q.parent.level.cells fixed] at ch
  refine ⟨?_,⟨ch,points,fun c hc => (refs c hc).2.2.1⟩,?_,issue.low a (by decide) len,th.unique,?_⟩
  · have arg : t.reg 12=HeapFrame.word issue.packed.route (n_.reg 12) := issue.packed.arg 12
    rw [arg,issue.native.parent,HeapFrame.word,fixed _ a]
  · have edge := issue.low a (by decide) (thread_head th)
    have eq : HeapFrame.word issue.packed.route (cursor q.fork.upper)=head q.fork.upper := by
      have old := q.parent.level.cells
      generalize q.fork.upper=X at old ⊢
      cases X with
      | nil => rfl
      | cons c cs =>
        change Word.ptr (issue.packed.route c.addr)=Word.ptr c.addr
        rw [fixed _ (old.live c.addr (by simp))]
    exact edge.trans (congrArg some eq)
  intro c hc
  have link := issue.low (q.parent.level.cells.live _ (List.mem_map_of_mem hc)) (by decide)
    (refs c hc).2.2.2
  rw [HeapFrame.word,fixed _ a] at link
  exact link

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
