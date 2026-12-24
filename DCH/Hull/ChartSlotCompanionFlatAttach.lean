module

public import DCH.Hull.ChartSlotCompanionFlatReserve
import Mathlib.Tactic

/-! Allocate the two private continuation rows on the six-field arena before opening the extractor. -/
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

theorem sentinel_growing : Growing sentinel :=
  (script_effect true inspectHead 0).seq (Lift.checked_alloc.seq
    ((script_effect true prepareBase 0).seq (Lift.checked_alloc.seq
      (script_effect true prepareCell 0) 0) 0) 0) 0

def reserve : Routine 28 6 := Lift.program (sentinel.bank 10)

theorem guest_map (g : Names) (live : Detached (guest d p i) H p j)
    (emb : Embeds g ∅ H K) : Detached (guest d p (g i)) K p (g j) := by
  obtain ⟨⟨link,r,rd,x,y⟩,nil_⟩ := live
  have edge := Lift.renamed_read emb link
  have eq (v) : (guest d p v).base p=v := Function.update_self ..
  rw [eq] at edge rd
  refine ⟨⟨by rw [eq];exact edge,_,by rw [eq];exact emb.localRow _ _ rd,?_,?_⟩,
    Lift.renamed_read emb nil_⟩
  · rw [row_apply,x];rfl
  rw [row_apply,y];rfl

theorem reserve_runs (start : Start s_ arena frame K mate) (top : s_.reg 13=.ptr root)
    (hd : FingerTree.Code.read K root 1=some (.ptr x.addr))
    (src : FingerTree.Code.read K x.addr 0=some (.ptr x.base))
    (payload : Merger.Physical.Base K x) (d : JoinDelete.Physical.Directory) :
    ∃t k J next i j,
      reserve.Runs s_ t 224 (s_.size+4) ∧
      Start t k frame J next ∧ Lift.Kept K arena mate J k next ∧ Extends K J ∧
      t.reg 0=.nil ∧ t.reg 2=.ptr j ∧ t.reg 12=.ptr root ∧ Detached (guest d (lifted x.point) i) J (lifted x.point) j := by

  let s := inputJoin s_ K
  obtain ⟨u,i,j,run,ready⟩ := sentinel_runs (m:=s) top hd src payload d
  let old := window s_ K
  let extra := PointerMachine.Store.extra (R:=16) (K:=10) old
  have go := sentinel.bank_runs extra run
  have eq : s.extend extra=old := Store.extend_base old
  rw [eq] at go
  obtain ⟨t,k,g,J,next,sim,out⟩ := translated (sentinel_growing.bank 10) go start.ready start.data
  have live := Lift.renamed_opened (a:=u.extend extra)
    (Lift.opened_out go start.ready (sentinel_growing.bank 10)) out.image
  have ports : t.reg ∘ reg=HeapFrame.row g (u.extend extra).reg := funext out.heap.ports
  have saved (a : Fin 16) : t.reg (Fin.castAdd 12 a)=HeapFrame.word g (u.reg a) := by
    have here := out.heap.ports (Fin.castAdd 10 a)
    simp only [row_apply,Store.extend,Fin.addCases_left] at here
    exact here
  refine ⟨t,k,J,next,g i,g j,sim.mono le_rfl ?_,⟨?_,?_⟩,out.retains,
    Lift.retained out.image ready.more start.ready.1 out.held,?_,?_,?_,guest_map g ready.detached out.image⟩
  · change s_.size+2*(s.size+2-s.size)≤_
    omega
  · rw [ports];exact live
  · rw [ports];exact out.heap

  · exact (saved 0).trans (by rw [ready.blank_];rfl)
  · exact (saved 2).trans (by rw [ready.slot];rfl)
  exact (saved 12).trans (by rw [ready.root_,HeapFrame.word,out.held _ (read_live hd)])

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
