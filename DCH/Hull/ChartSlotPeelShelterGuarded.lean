module

public import DCH.Hull.ChartSlotPeelShelterGuard
import Mathlib.Tactic

/-! Issue the guarded update on either side, retaining the input-to-child positions. -/
@[expose] public section
noncomputable section
namespace DCH.JoinDelete.Physical.ForkPath.Borrowed
open PointerMachine FingerTree.Code FingerTree.Code.Flow Merger Merger.Physical SourceSplice SharedHandle SharedHandle.Alignment SharedHandle.Creation TwoSource
open Merger.Publish (Allocated)
open ExtractorMove (Local)
open scoped Classical

variable {h k : Storage} {c x : Cell} {i : ℕ} {xs ys : List Cell} {m n : Memory}
open SharedHandle.Register
variable {I : Inputs} {dir l r : ℕ} {A B : List Cell} {es : List Item} {D : Physical.Directory}
  {d : Bool} {p : Point} {L : List Point} {s : Local} {a u v : Memory}
  {pre post : List Cell} {old : Cell} {ids : Cell → ℕ} {pkt : List (Point × ℕ)}
  {st : Transition d a m u v n I dir l r A B es pre old post xs ids pkt}
variable {w : Memory}
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand.Index (Anchors)
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Grove.Prepare.Operand
open Primal.Physical.ChartIndex.Growth.Epoch.Slot.Primary.Wire (pair)
variable {W Z Y : List Cell} {end_ : Word}

namespace Compact
open BridgeCode
variable {loc start : Point → ℕ} {left arc right : List Point} {J : Inputs}
local notation "target_" => (I.replace d p L)
local notation "fresh_" => (I.report target_)
local notation "first_" => (RemovalModel.chain d A B pre xs post false)
local notation "second_" => (RemovalModel.chain d A B pre xs post true)

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

open Compact.Init

def guardedArena : Routine 10 9 := dispatch guardedAlgorithm

theorem guardedArena_runs (initial : Stored D dir l r A B I (locate es) s.heap)
    (ready : Ready m I dir l r A B es) (eq : s.heap=m.heap)
    (slot : s.reg 0=.ptr i)
    (entry : FingerTree.Code.read s.heap i 3=some (.ptr (locate es p)))
    (packet : Packet D s.heap L (s.reg 1))
    (legal : LegalReplace I d p L) (gone : p∉L) (away : p∉I.side (!d))
    (dis : exclusive target_) (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (positions : ArenaEdit.Positions s A B W Z p d L)
    (empty : fresh_=[]) :
    ∃t loc,guardedArena.Runs s t (1159+368*L.length+371*(fresh_).length)
      (s.size+2*L.length+(fresh_).length) ∧
      ArenaResult D s t dir l r A B es I d p L (locate es) loc ∧ OutputOwned s t dir l r A B es ∧
      ∃xs ys,Stored D dir l r xs ys target_ loc t.heap ∧ Anchors t.heap xs ys W Z := by
  obtain ⟨u,open_,heap,handle,pkt,root,test⟩ := openSlot_exec ready eq slot entry legal away
  have saved : u.reg 8=s.reg 8 := by
    obtain ⟨last,_,run⟩ := (openSlot.sound 0 open_).1
    exact trace_reg 8 run (by decide +kernel)
  have pos : ArenaEdit.Positions u A B W Z p d L := by
    obtain ⟨stable,Y,end_,pts,incl,hd,links⟩ := positions
    exact ⟨heap ▸ stable,Y,end_,pts,incl,saved.trans hd,heap ▸ links⟩
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨U,V,view⟩ := Tie.split ready.legal legal gone
  obtain ⟨t,loc,body,out,issued,more⟩ :=
    guarded_end (s:=u) (heap ▸ initial) ready (heap.trans eq) (fun _ _ => rfl) handle root
      (by rw [pkt,heap];exact packet) legal gone away dis pos private_ cut view empty
  have act := Routine.branch_runs (P:=guardedAlgorithm true) (Q:=guardedAlgorithm false) test
    (show (if d then guardedAlgorithm true else guardedAlgorithm false).Runs u t
      (1150+368*L.length+371*(fresh_).length)
      (u.size+2*L.length+(fresh_).length) by
      rw [show (if d then guardedAlgorithm true else guardedAlgorithm false)=guardedAlgorithm d by
        cases d <;> rfl]
      exact body)
  have size : u.size=s.size := congrArg (fun h : Storage => h.keys.card) heap
  rw [size] at act
  refine ⟨t,loc,(Routine.seq_runs 0 (openSlot.sound 0 open_).1 act).mono ?_ (by omega),
    ⟨size ▸ out.size,out.stable,out.valid,out.output,?_,?_,?_,?_⟩,?_,more⟩
  · rw [show openSlot.cost=7 by decide];omega
  · rw [←heap];exact out.resident
  · rw [←heap];exact out.coords
  · rw [←heap];exact out.headers
  · rw [←heap];exact out.frame
  · unfold OutputOwned;rw [←heap];exact issued

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
