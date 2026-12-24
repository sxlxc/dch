module

public import DCH.Hull.ChartSlotCompanionBearing
import Mathlib.Tactic

/-! Keep the original two-level state after the visible erase, before the copied report enters the heap. -/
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


structure ReturnedPacket (hs : Merger.Spec op rel φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (out : Block rel) (root : ℕ) (x : Cell) (s t : Descent.Machine)
    (K J : Rows 9) (xs : List (Finset Point)) (work : ℕ) : Prop where
  levels : ∃n,Shipment hs ranks d p H root x out.lines n s t J xs work
  found : p∈out.lines
  points : ((BlockState.primary hs).erase out p).ret.lines=out.lines.erase p
  awake : Nonempty (Bearing hs ranks d K ((BlockState.primary hs).erase out p).ret root)
  extends_ : Extends K J
  packet : External d K J (Grove.packet out.lines p) (t.reg 2)
  read : readable d J p
  parent : t.reg 4=.ptr root
  count : xs.length<out.weight ∧ 2^xs.length=out.weight
  fee : work+7000*remaining p xs+13944*(Grove.packet out.lines p).length≤
    prepaid out.lines xs+296

def space (p : Point) (S : Finset Point) (xs : List (Finset Point)) :=
  14*reports p xs+2*(Grove.packet S p).length

theorem initial_packet (tree : Family hs ranks ∅ d H out root X)
    (joined : 1<out.weight) (hx : x∈X) (pt : x.point=p) (old : Vacant d H root out.lines)
    (ok : Descent.Ready before H mate arena frame) (closed : Lift.Closed H)
    (arg : before.reg 0=.ptr (d.base p)) (slot : before.reg 2=.ptr x.addr) :
    ∃u k K J next xs work,roundPacket.Runs before u work (before.size+space p out.lines xs) ∧
      Descent.Ready u J next k frame ∧ Lift.Kept H arena mate J k next ∧ Lift.Closed J ∧
      ReturnedPacket hs ranks d p H out root x before u K J xs work := by
  obtain ⟨n,go,h⟩ := weighed tree hx pt
  cases n with
  | zero =>
    cases go with
    | stop _ _ weight => omega
  | succ n =>
    obtain ⟨t,a,K,b,xs,time,call,ok_,held,alive,res,Y,now⟩ :=
      recovered_runs (protection hs ranks d p) (terminalClosure hs ranks d p)
        tree hx pt go.trail ok closed arg slot
    obtain ⟨u,k,J,next,send_,after_,kept,closed_,win,nil_,same,ext,actual,size⟩ :=
      Upward.send_runs ok_ alive res.output res.clear
    have peak : u.size≤before.size+14*reports p xs+2*(Grove.packet out.lines p).length := by
      rw [size]
      exact Nat.add_le_add_right res.peak _
    let bill := time+56*(Grove.packet out.lines p).length+296
    have path : Shipment hs ranks d p H root x out.lines n before u J xs bill :=
      ⟨⟨t,K,time,res,ext,actual,rfl⟩,win,nil_,
        fun i hi => (same i hi).trans (res.saved i hi),peak⟩

    obtain ⟨count,_,fee⟩ := path.bound
    have hit : p∈out.lines := upperVertices_subset _ (mem_upperChain.mp
      (tree.current.hull.points ▸ List.mem_map.mpr ⟨_,hx,pt⟩))
    have eq : ((BlockState.primary hs).erase out p).ret.lines=out.lines.erase p := (BlockState.primary hs).erase_set _ _ hit
    have weight : ((BlockState.primary hs).erase out p).ret.weight=out.weight := (BlockState.eraseCall hs out p).property.weight
    have active : Vacant d K root ((BlockState.primary hs).erase out p).ret.lines := by
      rw [eq]
      exact fun i hi => crossed old res i (Finset.mem_of_mem_erase hi)
    refine ⟨u,k,K,J,next,xs,bill,(Routine.seq_runs 0 call send_).mono
      (by unfold bill;omega) (by unfold space;omega),after_,held.trans kept,closed_,
      ⟨n,path⟩,hit,eq,bearing now (weight.symm ▸ joined) active,ext,actual,path.stable (old _ hit).1,
      win.header,⟨count.symm ▸ h,by rw [count,go.weight]⟩,fee⟩

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
