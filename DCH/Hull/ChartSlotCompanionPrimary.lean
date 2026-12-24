module

public import DCH.Hull.ChartSlotCompanionPromotion
import Mathlib.Tactic

/-! Two consecutive requests on the primary arena. The report and the second input both use register two. -/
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

open Merger.Physical.PaperReplace.Direct.Symbolic
open Online.Search (meter)
local notation "visitCredit" => (Merger.Physical.Handle.potential (Uniform.potential meter))
local notation "visitRate" => (Uniform.rate meter+412+437+2114)

def Prefix (hs : Merger.Spec op rel φ C) (ranks : Finset ℕ) (d : JoinDelete.Physical.Directory)
    (p : Point) (H : Rows 9) (out : Block rel) (root : ℕ) (x : Cell) (src dst_ : Driver)
    (K heap : Rows 9) (xs : List (Finset Point)) (work i : ℕ)
    (arena back frame : Rows 6) (mate next : ℕ → ℕ) :=
  arrive.Runs src dst_ (work+92) (src.size+space p out.lines xs+2) ∧
    Start (fetch dst_) back frame heap next ∧ Lift.Kept H arena mate heap back next ∧
    Arrived hs ranks d p H out root x src dst_ K heap xs work i

def fullTime (work used : ℕ) := work+92+1+7*(27*used+7)
def fullSpace (p : Point) (S : Finset Point) (xs : List (Finset Point)) (used : ℕ) :=
  space p S xs+2+2*(1+used)

theorem Prefix.run
    (prefix_ : Prefix hs ranks d p H out root x src dst_ K heap xs work i arena back frame mate next)
    (more : (out.lines.erase p).Nonempty)
    (request : Promotion deck halo i p delta live Q step)
    (cache : Paper.Cache) (table : Merger.LocatorTable) (f : Form) :
    ∃target area J last_ used n b,
      (firstRequest Q).Runs src target (fullTime work used) (src.size+fullSpace p out.lines xs used) ∧
      Descent.Ready (local37 target) J last_ area frame ∧
      Lift.Kept H arena mate J area last_ ∧ Replied d src target J root i p delta ∧

      deck.pair.Reopened request.rep (dead i d p) true delta step request.a cache table f n b
        (fetch target) area frame J last_ used (fetch dst_) heap ∧
      Pending d live step root deck.owner deck.child deck.pair.fork.upper n request.a b heap
        target J area frame last_ used ∧
      fullTime work used+7000*remaining p xs+13944*(delta).length≤
        prepaid out.lines xs+2139+8316*charge request.a b := by
  obtain ⟨go,start,kept,ready⟩ := prefix_
  obtain ⟨_,_,path,_⟩ := ready.receipt
  have entry := ready.enter more (request.points.trans path.points) request.resident
  obtain ⟨n,b,t,k,J,last_,used,run,post,hold,_,called⟩ :=
    deck.pair.open_rebuild start entry request.recurse cache table f
  have current := called
  have eq : fetch (sendBack dst_ t)=t := RegisterMap.gather_store ..
  rw [←eq] at current
  refine ⟨sendBack dst_ t,k,J,last_,used,n,b,
    (Routine.seq_runs 0 go (through run)).mono le_rfl ?_,restored _ post,kept.trans hold,
    ready.replied called,current,again request ready.extends_ current,?_⟩
  · have le : (fetch dst_).size≤src.size+space p out.lines xs+2 := go.output_size
    unfold fullSpace
    omega
  · have paid := called.paid
    have fee := path.fee
    unfold fullTime
    omega

theorem begin_primary (tree : Family hs ranks ∅ d H out root X)
    (joined : 1<out.weight) (hx : x∈X) (pt : x.point=p) (old : Vacant d H root out.lines)
    (ok : Descent.Ready (local37 src) H mate arena frame) (closed : Lift.Closed H)
    (arg : src.reg 0=.ptr (d.base p)) (slot : src.reg 2=.ptr x.addr) :
    ∃dst_ K heap xs work i back next,
      Prefix hs ranks d p H out root x src dst_ K heap xs work i arena back frame mate next ∧
      Nonempty (Bearing hs ranks d K ((BlockState.primary hs).erase out p).ret root) := by
  obtain ⟨u,k,K,heap,next,xs,work,i,go,done_,kept,state⟩ :=
    arrive_runs tree joined hx pt old ok closed arg slot
  exact ⟨u,K,heap,xs,work,i,k,next,⟨go,done_,kept,state⟩,state.active⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
