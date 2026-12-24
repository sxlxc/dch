module

public import DCH.Hull.ChartSlotPeelShelterLocator
public import DCH.Hull.ChartSlotGroveLiftHandoff
public import DCH.Hull.ChartSlotGroveIndexSoloClosure
public import DCH.Hull.ChartSlotGrovePeerInitial
import Mathlib.Tactic

/-! Adaptive RoundPacket on the six-field representation, with a reusable installed tree. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
open PointerMachine HeapFrame Kinetic JoinDelete.Physical
open Merger.Physical (Extends head)
open Merger.Physical.SourceSplice (Thread setField set_keys set_read Links nextAt build_chain)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Merger.Physical.SharedHandle (base_copy)
open Merger.Physical.SharedHandle.Retained (read_live)
open Wire (pair Vertex)
open scoped Classical

variable {H J K : Rows 9} {i j k node child leaf root : ℕ}
  {d : JoinDelete.Physical.Directory} {A B X Y : List Vertex} {S T : Finset Point}
  {x y : Vertex} {lo hi : Word} {s t : Store 16 9} {p : Point}

open Merger.Physical (Base)
open JoinDelete.Physical.ForkPath.Borrowed
open SingletonEdit.Upper (side)
open Wire (Scanned)

variable {σ : Type} {op : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec op rep φ C} {ranks : Finset ℕ} {v : Layer hs ranks d p H}
  {I : Merger.Inputs} {loc name : Point → ℕ} {dir ll rr : ℕ}
  {P Q U V E F Z W : List Vertex} {skipped : List Point}
  {b a c u : Store 16 9} {w : Word}

local notation "report_" => (packet v.lines p)
local notation "lowerRows" => v.pair.fork.lowerCache
local notation "upperRows" => v.pair.fork.upperCache

open Parametric
open Outer (Block)


variable {L D : Rows 9} {n : ℕ} {out prior : Block rep} {z : Vertex}
  {Sound : Rows 9 → Rows 9 → Finset Point → Prop}


variable {l : Block rep}
open JoinDelete.Physical.JoinFork (extends_mem)
variable {work : ℕ} {xs : List (Finset Point)}

open Descent (Machine Untouched marker Search)
open Lift (Kept)
open SingletonEdit.Join (potential)
variable {src dst end_ : Machine} {m k frame : Rows 6} {mate : ℕ → ℕ}
  {e : Destination hs ranks d p K}

open Upward (reports)

open Upward (price prepaid activation)
open JoinDelete.ReplyPath (remaining credit balance)
variable {coins : ℕ} {a₁ a₂ : ExtractorMove.Mem}

open JoinDelete.ReplyPath (credit)
variable {funds held leftCash rightCash reserve before after : ℕ}
open Upward (External send send_runs readable)

def linkedPacket : Descent.Program := .seq 0 linkedRound send

structure LinkedShipment (hs : Merger.Spec op rep φ C) (ranks : Finset ℕ)
    (d : JoinDelete.Physical.Directory) (p : Point) (H : Rows 9)
    (node : ℕ) (x : Merger.Physical.Cell) (out : Block rep) (n : ℕ)
    (s u : Machine) (J : Rows 9) (xs : List (Finset Point)) (time coins funds : ℕ) : Prop where
  stage : ∃t L cost,LinkedJourney hs ranks d p H node x out n s t L xs cost coins funds ∧
    Extends L J ∧ External d L J (packet out.lines p) (u.reg 2) ∧
    time=cost+56*(packet out.lines p).length+296
  output : Window d p out.lines node (Upward.output u J)
  clear : u.reg 8=.nil
  saved : Hands s u
  peak : u.size≤s.size+14*reports p xs+2*(packet out.lines p).length

theorem LinkedShipment.installed
    (res : LinkedShipment hs ranks d p H node x out n src dst J xs work coins funds) :
    ∃Y fuel,InstalledTree hs ranks d J ((BlockState.primary hs).erase out p).ret node Y fuel ∧
      fuel+28000*(reports p xs+(n+1))+7*coins≤funds := by
  obtain ⟨_,_,_,journey,ext,_⟩ := res.stage
  obtain ⟨Y,fuel,tree,due⟩ := journey.installed
  exact ⟨Y,fuel,tree.extend ext,due⟩

theorem LinkedShipment.locators
    (res : LinkedShipment hs ranks d p H node x out n src dst J xs work coins funds)
    (trail : Trail hs ranks d p H node x (n+1) out.lines) {q : Point} (mem : q∈out.lines) :
    readable d H q ∧ readable d J q := by
  obtain ⟨_,_,_,journey,ext,_⟩ := res.stage
  have kept := Upward.locators trail mem
  obtain ⟨a,b⟩ := journey.stable kept
  exact ⟨kept,Merger.Physical.SourceSplice.Extends.read ext a,
    Merger.Physical.SourceSplice.Extends.read ext b⟩

theorem LinkedShipment.bill
    (res : LinkedShipment hs ranks d p H node x out n src dst J xs work coins funds) :
    xs.length=n+1 ∧ (∀U∈xs,p∈UpperChain U ∧ U⊆out.lines) ∧
    coins≤392*activation xs.tail ∧ ∃skip, skip≤out.lines.card ∧
    work+7000*remaining p xs+13944*(packet out.lines p).length ≤
      7000*balance xs+2240*skip+7*coins+296 := by
  obtain ⟨_,_,_,journey,_,_,rfl⟩ := res.stage
  obtain ⟨a,b,c,skip,gap,price_⟩ := journey.bill
  exact ⟨a,b,c,skip,gap,by omega⟩

theorem linkedPacket_runs
    (tree : InstalledTree hs ranks d H out node X funds) (hx : x∈X) (pt : x.point=p)
    (trail : Trail hs ranks d p H node x (n+1) out.lines)
    (ok : Descent.Ready src H mate m frame) (closed : Lift.Closed H)
    (arg : src.reg 0=.ptr (d.base p)) (slot : src.reg 2=.ptr x.addr) :
    ∃u k J next xs time coins,
      linkedPacket.Runs src u time (src.size+14*reports p xs+2*(packet out.lines p).length) ∧
      Descent.Ready u J next k frame ∧ Kept H m mate J k next ∧ Lift.Closed J ∧
      LinkedShipment hs ranks d p H node x out n src u J xs time coins funds := by
  obtain ⟨t,a,L,b,xs,time,bank,call,ok_,held,alive,res⟩ :=
    linkedRound_runs tree hx pt trail ok closed arg slot
  obtain ⟨u,k,J,next,send_,after_,kept,closed_,win,nil_,same,ext,actual,size⟩ :=
    send_runs ok_ alive res.output res.clear
  have peak : u.size≤src.size+14*reports p xs+2*(packet out.lines p).length := by
    rw [size]
    exact Nat.add_le_add_right res.peak _
  refine ⟨u,k,J,next,xs,time+56*(packet out.lines p).length+296,bank,
    (Routine.seq_runs 0 call send_).mono (by omega) (by omega),after_,held.trans kept,closed_,
    ⟨t,L,time,res,ext,actual,rfl⟩,win,nil_,?_,peak⟩
  exact fun i hi => (same i hi).trans (res.saved i hi)

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index
