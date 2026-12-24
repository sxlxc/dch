module

public import DCH.Hull.ChartSlotCompanionFlatRemoved
import Mathlib.Tactic

/-! Initialize the public Join driver with the original rank registers protected. -/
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

def clearList : List (Fin 26) :=
  [0,1,2,3,4,5,6,7,8,9,10,11,13,14,16,17,18,19,20,21,22,23,24,25]

def startJoin : Routine 28 6 := (Lift.clears clearList).code 0

theorem startJoin_runs (ok : Descent.Ready (local37 src) H mate arena frame)
    (closed : Lift.Closed H) (first : src.reg 4=.ptr l) (second : src.reg 22=.ptr r)
    (left_ : l∈H.keys) (right_ : r∈H.keys) :
    ∃s_,startJoin.Runs (fetch src) s_ 48 src.size ∧ Start s_ arena frame H mate ∧
      s_.reg 12=.ptr l ∧ s_.reg 15=.ptr r := by
  obtain ⟨t,run,eq,link,ports⟩ := Lift.clear_runs clearList (fetch src) 0
  have a : t.reg 12=.ptr l := (ports 12).trans first
  have b : t.reg 15=.ptr r := (ports 15).trans second
  refine ⟨t,run,⟨⟨closed,?_⟩,eq.trans ok.heap,ok.dis,?_,ok.packed_,fun _ => rfl⟩,a,b⟩
  · intro i
    rcases (show i=12 ∨ i=15 ∨ i∈clearList by fin_cases i <;> decide) with rfl|rfl|mem

    · change Lift.Live H (t.reg 12)
      rw [a]
      intro j h
      cases Word.ptr.inj h
      exact left_
    · change Lift.Live H (t.reg 15)
      rw [b]
      intro j h
      cases Word.ptr.inj h
      exact right_
    rw [Function.comp_apply,ports,ite_eq_left mem]
    simp [Lift.Live]
  rw [link]
  exact ok.release

def make : Stage := RegisterMap.program (.seq 0 startJoin rawCreate) layout

theorem make_runs (ok : Descent.Ready (local37 src) H mate arena frame)
    (closed : Lift.Closed H) (first : src.reg 4=.ptr l) (second : src.reg 22=.ptr r)
    (lhs : Family hs ranks ∅ d H left l A) (rhs : Family hs ranks ∅ d H right r B)
    (dis : Disjoint left.lines right.lines) (balanced : left.weight=right.weight)
    (canonical : vertexFinset (left.lines∪right.lines)=left.lines∪right.lines)
    (more : (left.lines∪right.lines).Nonempty)
    (cache : Paper.Cache) (table : LocatorTable) :
    let sz := span left.lines right.lines
    let out := ((BlockState.primary hs).join left right).ret
    ∃target k J next used,
      make.Runs src target (49+useTime sz used) (src.size+useSpace sz used) ∧
      Descent.Ready (local37 target) J next k frame ∧ Lift.Kept H arena mate J k next ∧
      Grove.Hands (local37 src) (local37 target) ∧
      Nonempty (Created hs ranks d out cache table (fetch target) J k frame next used) := by

  obtain ⟨u,go,start,arg₁,arg₂⟩ := startJoin_runs ok closed first second
    (read_live lhs.current.count) (read_live rhs.current.count)
  obtain ⟨t,k,J,next,used,run,after,kept,created⟩ :=
    rawCreate_runs start dis lhs rhs arg₁ arg₂ balanced canonical more cache table
  refine ⟨sendBack src t,k,J,next,used,(through (Routine.seq_runs 0 go run)).mono le_rfl ?_,
    restored _ after,kept,backed _ _,?_⟩
  · have sz := go.output_size
    omega
  have eq : fetch (sendBack src t)=t := RegisterMap.gather_store ..
  rw [eq]
  exact created

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
