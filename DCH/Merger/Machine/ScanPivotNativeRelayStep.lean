module

public import DCH.Merger.Machine.ScanPivotNativeRelayCall
import Mathlib.Tactic

/-! The slot call identifies the edited source on the machine. Its four reserved registers reappear in the next call. -/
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

namespace Zig.Relay
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}
open History

def program : Routine 14 9 := .seq 0 ((Init.openSlot.code 0).bank 4)
  (.branch (.equal 2 3) (algorithm true) (algorithm false))

theorem step (session : Session D h s.heap dir l r A B I start) (valid : Valid I wallet) (law : Law I f)
    (table : Table s.heap I start f)
    (slot : s.reg 0=.ptr i) (entry : Published s.heap dir l r A B I start p i)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F new_ j skipped t C E loc,Receipt I d p L f wallet F new_ j skipped ∧
      program.Runs (enter s start wallet) (enter t loc new_) (2706+357*L.length+371*(fresh_).length+150*j+320*skipped.length)
        (s.size+2*L.length+(fresh_).length) ∧
      Advance D h s t dir l r A B I start d p L C E loc ∧
      Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨reg,es,ready,names⟩ := session.resident.1.expose
  have arg := names _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))
  obtain ⟨u,open_,heap,handle,pkt,root,test⟩ := Init.openSlot_exec (s:=s) ready rfl slot
    (by rw [arg];exact entry.field) legal away
  obtain ⟨F,new_,j,skip,t,es',loc,path,body,⟨r',old⟩,out,_,next⟩ :=
    runs (s:=u) (heap ▸ session.resident) valid law (heap ▸ table) (arg ▸ handle) root
      (by rw [pkt,heap];exact packet) legal away dis private_
  have act := Routine.branch_runs (P:=algorithm true) (Q:=algorithm false)
    (show (Comparison.equal 2 3).target (enter u start wallet)=some d from test)
    (show (if d then algorithm true else algorithm false).Runs (enter u start wallet) (enter t loc new_)
      (2697+357*L.length+371*(fresh_).length+150*j+320*skip.length) (u.size+2*L.length+(fresh_).length) by
      rw [show (if d then algorithm true else algorithm false)=algorithm d by cases d <;> rfl]
      exact body)
  have go := Routine.seq_runs 0 (Routine.bank_runs _ (book start wallet) (Init.openSlot.sound 0 open_).1) act
  have size : u.size=s.size := by simp [Store.size,heap]
  have outer : (enter u start wallet).size=u.size := rfl
  have fee : Init.openSlot.cost=7 := by decide
  obtain ⟨C,E,result⟩ := History.advance session ready names
    (Init.Result_transport old ready heap heap out)
  exact ⟨F,new_,j,skip,t,C,E,loc,path,go.mono (by omega) (by omega),result,next⟩




end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
