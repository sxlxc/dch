module

public import DCH.Merger.Machine.ScanPivotNativeSuspendRepair
import Mathlib.Tactic

/-! A fresh packet never contains the erased point. Dispatch directly to either arena edit after resolving the side at the caller's occurrence. -/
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
local notation "pivot" => locate es old.point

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

def arena : Routine 10 9 := dispatch arenaAlgorithm

theorem arena_runs (initial : Stored D dir l r A B I (locate es) s.heap)
    (ready : Ready m I dir l r A B es) (eq : s.heap=m.heap)
    (slot : s.reg 0=.ptr i)
    (entry : FingerTree.Code.read s.heap i 3=some (.ptr (locate es p)))
    (packet : Packet D s.heap L (s.reg 1))
    (legal : LegalReplace I d p L) (gone : p∉L) (away : p∉I.side (!d))
    (dis : exclusive target_) (private_ : ∀q∈L,D.base q∉[dir,l,r])
    (path : Receipt I d p L skipped) :
    ∃t loc,arena.Runs s t (1149+357*L.length+371*(fresh_).length+320*skipped.length)
      (s.size+2*L.length+(fresh_).length) ∧
      ArenaResult D s t dir l r A B es I d p L (locate es) loc ∧ OutputOwned s t dir l r A B es := by
  obtain ⟨u,open_,heap,handle,pkt,root,test⟩ := openSlot_exec ready eq slot entry legal away
  obtain ⟨_,U,V,left,right,extra,view,cut,plan,rfl⟩ := path.resolve_left (fun h => gone h.1)
  obtain ⟨t,loc,body,out,issued⟩ :=
    arena_end (s:=u) (heap ▸ initial) ready (heap.trans eq) (fun _ _ => rfl) handle root
      (by rw [pkt,heap];exact packet) legal gone away dis private_ cut view plan
  have act := Routine.branch_runs (P:=arenaAlgorithm true) (Q:=arenaAlgorithm false) test
    (show (if d then arenaAlgorithm true else arenaAlgorithm false).Runs u t
      (1140+357*L.length+371*(fresh_).length+320*(due target_ d extra).length)
      (u.size+2*L.length+(fresh_).length) by
      rw [show (if d then arenaAlgorithm true else arenaAlgorithm false)=arenaAlgorithm d by
        cases d <;> rfl]
      exact body)
  have size : u.size=s.size := congrArg (fun h : Storage => h.keys.card) heap
  rw [size] at act
  refine ⟨t,loc,(Routine.seq_runs 0 (openSlot.sound 0 open_).1 act).mono ?_ (by omega),
    ⟨size ▸ out.size,out.stable,out.valid,out.output,?_,?_,?_,?_⟩,?_⟩
  · rw [show openSlot.cost=7 by decide];omega
  · rw [←heap];exact out.resident
  · rw [←heap];exact out.coords
  · rw [←heap];exact out.headers
  · rw [←heap];exact out.frame
  · unfold OutputOwned;rw [←heap];exact issued

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
