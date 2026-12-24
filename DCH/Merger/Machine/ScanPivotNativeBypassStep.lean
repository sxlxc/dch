module

public import DCH.Merger.Machine.ScanPivotNativeBypassBalanced
import Mathlib.Tactic

/-! Recover the directory and edited side from the locator slot. -/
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

namespace Zig.Bypass
open March Memo Trim Region Glide Turn Phase
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
open History

def program : Routine 10 9 := Init.dispatch algorithm

theorem step (session : Session D h s.heap dir l r A B I start) (law : Law I f)
    (table : Table s.heap I start f)
    (slot : s.reg 0=.ptr i) (entry : Published s.heap dir l r A B I start p i)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F j skipped t C E loc,Receipt I d p L f F j skipped ∧
      program.Runs s t (3401+387*L.length+401*(fresh_).length+150*j+350*skipped.length)
        (s.size+2*L.length+(fresh_).length) ∧
      Advance D h s t dir l r A B I start d p L C E loc ∧
      Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨reg,es,ready,names⟩ := session.resident.1.expose
  have arg := names _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))
  obtain ⟨u,open_,heap,handle,pkt,root,test⟩ := Init.openSlot_exec (s:=s) ready rfl slot
    (by rw [arg];exact entry.field) legal away
  obtain ⟨F,j,skip,t,es',loc,path,body,⟨r',old⟩,out,_,next⟩ :=
    runs (s:=u) (heap ▸ session.resident) law (heap ▸ table) (arg ▸ handle) root
      (by rw [pkt,heap];exact packet) legal away dis private_
  have act := Routine.branch_runs (P:=algorithm true) (Q:=algorithm false) test
    (show (if d then algorithm true else algorithm false).Runs u t
      (3392+387*L.length+401*(fresh_).length+150*j+350*skip.length) (u.size+2*L.length+(fresh_).length) by
      rw [show (if d then algorithm true else algorithm false)=algorithm d by cases d <;> rfl]
      exact body)
  have go := Routine.seq_runs 0 (Init.openSlot.sound 0 open_).1 act
  have size : u.size=s.size := by simp [Store.size,heap]
  have fee : Init.openSlot.cost=7 := by decide
  obtain ⟨C,E,result⟩ := History.advance session ready names
    (Init.Result_transport old ready heap heap out)
  exact ⟨F,j,skip,t,C,E,loc,path,go.mono (by omega) (by omega),result,next⟩
end Zig.Bypass

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
