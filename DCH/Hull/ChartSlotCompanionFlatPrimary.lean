module

public import DCH.Hull.ChartSlotCompanionFlatActive
import Mathlib.Tactic

/-! Compile a primary descent, visible erase, and fresh rebuild without a child-call hypothesis. -/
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

theorem ActiveCall.funded
    (call : ActiveCall q pivot ps cache table n_ b t heap J back frame next used) :
    used+44*credit₀ call.native.cm≤44*budget₁ (S∪T).card+9 := by
  have first := call.paid
  have second := call.native.price
  unfold effort at first
  unfold budget₁
  omega

def allowance (S : Finset Point) (p : Point) (xs : List (Finset Point)) :=
  prepaid S xs+2139+8316*budget₁ (S.erase p).card

def capacity (S : Finset Point) (p : Point) (xs : List (Finset Point)) :=
  space p S xs+22+88*budget₁ (S.erase p).card

theorem launch_primary
    (prefix_ : Prefix hs ranks d p H out root x src dst_ K heap xs work i arena back frame mate next)
    (more : (out.lines.erase p).Nonempty)
    (canonical : vertexFinset (out.lines.erase p)=out.lines.erase p)
    (deck : Bearing hs ranks d K ((BlockState.primary hs).erase out p).ret root)
    (cache : Paper.Cache) (table : Merger.LocatorTable) :
    ∃target area J final used n_ b,
      ∃call : ActiveCall deck.pair (dead i d p) delta cache table n_ b
        (fetch target) heap J area frame final used,
      primary.Runs src target (fullTime work used) (src.size+fullSpace p out.lines xs used) ∧
      Descent.Ready (local37 target) J final area frame ∧
      Lift.Kept H arena mate J area final ∧ Replied d src target J root i p delta ∧

      b.store=out.lines.erase p ∧
      fullTime work used+8316*credit₀ call.native.cm+7000*remaining p xs+13944*(delta).length≤
        allowance out.lines p xs ∧ fullSpace p out.lines xs used≤capacity out.lines p xs := by
  obtain ⟨go,start,kept,ready⟩ := prefix_
  obtain ⟨_,_,path,_⟩ := ready.receipt
  have pts := deck.points.symm.trans path.points
  have convex : vertexFinset (deck.left.lines∪deck.right.lines)=deck.left.lines∪deck.right.lines := by
    rw [pts];exact canonical
  have entry := ready.enter (deck:=deck) (rep:=fun h _ => Remaining deck h)
    (a:=lowerState deck.pair) more ((lowerState_eq convex).trans pts) id
  obtain ⟨n_,b,exec,⟨done_⟩⟩ := native_run entry convex cache table
  obtain ⟨t,k,J,last_,used,run,post,hold,paid,⟨st⟩⟩ := launch_runs start exec
  let call : ActiveCall deck.pair (dead i d p) delta cache table n_ b t heap J k frame last_ used :=
    ⟨ready.extends_,done_,st,paid⟩
  have eq : fetch (sendBack dst_ t)=t := RegisterMap.gather_store ..
  let current : ActiveCall deck.pair (dead i d p) delta cache table n_ b
      (fetch (sendBack dst_ t)) heap J k frame last_ used := eq.symm ▸ call
  have fee := current.funded
  rw [pts] at fee

  refine ⟨sendBack dst_ t,k,J,last_,used,n_,b,current,
    (Routine.seq_runs 0 go (through run)).mono le_rfl ?_,restored _ post,kept.trans hold,
    replied ready call,done_.points.trans pts,?_,?_⟩
  · have le : (fetch dst_).size≤src.size+space p out.lines xs+2 := go.output_size
    unfold fullSpace
    omega
  · have fees := path.fee
    unfold fullTime allowance
    omega
  · unfold fullSpace capacity
    omega

end Flat

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
