module

public import DCH.Hull.ChartSlotCompanionReturned
import Mathlib.Tactic

/-! Save the original base across the primary 37-register call and add a return locator on that very chart. -/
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

def reserveArg : Script 40 6 := assign (.copy 0 37)
def dispatchPacket : Stage := .seq 0 (reserveArg.code 0) (roundPacket.bank 3)
def arrive : Stage := .seq 0 dispatchPacket (RegisterMap.program issueReturn layout)

theorem dispatchPacket_runs (tree : Family hs ranks ∅ d H out root X)
    (joined : 1<out.weight) (hx : x∈X) (pt : x.point=p) (old : Vacant d H root out.lines)
    (ok : Descent.Ready (local37 src) H mate arena frame) (closed : Lift.Closed H)
    (arg : src.reg 0=.ptr (d.base p)) (slot : src.reg 2=.ptr x.addr) :
    ∃u k K J next xs work,dispatchPacket.Runs src u (work+2) (src.size+space p out.lines xs) ∧
      Descent.Ready (local37 u) J next k frame ∧ Lift.Kept H arena mate J k next ∧ Lift.Closed J ∧
      ReturnedPacket hs ranks d p H out root x (local37 src) (local37 u) K J xs work ∧
      u.reg 37=.ptr (d.base p) := by
  obtain ⟨t,k,K,J,next,xs,work,run,ready,held,closed_,result⟩ :=
    initial_packet tree joined hx pt old ok closed arg slot
  let sent := src.put 37 (src.reg 0)
  let extra : Fin 3 → Word := Store.extra (R:=37) sent
  have copy : reserveArg.exec src=some sent := rfl

  have eq : local37 src=local37 sent := by
    simp only [local37,Store.base,sent,Store.put,PointerMachine.Store.mk.injEq,and_true]
    funext i
    have diff : Fin.castAdd 3 i≠(37 : Fin 40) := by
      intro h
      have b := congrArg Fin.val h
      change i.val=37 at b
      omega
    rw [Function.update_of_ne diff]
  have go := roundPacket.bank_runs extra run
  rw [eq,local37,show (Store.base (K:=3) sent).extend extra=sent from Store.extend_base _] at go
  refine ⟨t.extend extra,k,K,J,next,xs,work,(Routine.seq_runs 0 (reserveArg.sound 0 copy).1 go).mono
    (by change 1+1+work≤_;omega) (max_le (Nat.le_add_right ..) le_rfl),?_,held,closed_,?_,?_⟩
  · simpa only [local37,Store.base_extend] using ready
  · simpa only [local37,Store.base_extend] using result
  change Fin.addCases (motive:=fun _ => Word) t.reg extra (Fin.natAdd 37 0)=_
  rw [Fin.addCases_right]
  exact arg

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire.Mounted
