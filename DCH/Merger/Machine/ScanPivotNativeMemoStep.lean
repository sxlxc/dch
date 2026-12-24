module

public import DCH.Merger.Machine.ScanPivotNativeMemoInitialize
import Mathlib.Tactic

/-! Slot dispatch reads the actual public slot, directory and side. The resulting cache and client frame are ready for the next request. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

open History
variable {f F : Mate}

def program : Routine 10 9 := Init.dispatch algorithm

theorem step (session : Session D h s.heap dir l r A B I start) (law : Law I f)
    (table : Table s.heap I start f)
    (slot : s.reg 0=.ptr i) (entry : Published s.heap dir l r A B I start p i)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F skipped t C E loc,Receipt I d p L f F skipped ∧
      program.Runs s t (1726+357*L.length+371*(fresh_).length+320*skipped.length)
        (s.size+2*L.length+(fresh_).length) ∧
      Advance D h s t dir l r A B I start d p L C E loc ∧
      Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨reg,es,ready,names⟩ := session.resident.1.expose
  have arg := names _ (points_of_ready ready (upperVertices_subset _ (mem_upperChain.mp legal.exposed)))
  obtain ⟨u,open_,heap,handle,pkt,root,test⟩ := Init.openSlot_exec (s:=s) ready rfl slot
    (by rw [arg];exact entry.field) legal away
  obtain ⟨F,skip,t,es',loc,path,body,⟨r',old⟩,out,_,next⟩ :=
    runs (s:=u) (heap ▸ session.resident) law (heap ▸ table) (arg ▸ handle) root
      (by rw [pkt,heap];exact packet) legal away dis private_
  have act := Routine.branch_runs (P:=algorithm true) (Q:=algorithm false) test
    (show (if d then algorithm true else algorithm false).Runs u t
      (1717+357*L.length+371*(fresh_).length+320*skip.length) (u.size+2*L.length+(fresh_).length) by
      rw [show (if d then algorithm true else algorithm false)=algorithm d by cases d <;> rfl]
      exact body)
  have go := Routine.seq_runs 0 (Init.openSlot.sound 0 open_).1 act
  have size : u.size=s.size := by simp [Store.size,heap]
  have fee : Init.openSlot.cost=7 := by decide
  obtain ⟨C,E,result⟩ := History.advance session ready names
    (Init.Result_transport old ready heap heap out)
  exact ⟨F,skip,t,C,E,loc,path,go.mono (by omega) (by omega),result,next⟩

structure Valid (D : Physical.Directory) (h : Storage) (dir l r : ℕ) (a : State) (f : Mate) : Prop where
  ordinary : a.Valid D h dir l r
  law : Law a.input f
  table : Table a.heap a.input a.loc f

theorem initial_valid {a : State} (start_ : a.Valid D h dir l r)
    (body : Writes a.heap k a.input a.loc) (tab : Table k a.input a.loc bare) :
    Valid D h dir l r {a with heap:=k} bare := by
  refine ⟨⟨body.stored start_.resident,?_,start_.private_,?_⟩,empty_law,tab⟩
  · intro i v lk
    have off := start_.private_ _ (Finmap.mem_of_lookup_eq_some lk)
    exact (body.outside _ (fun _ m => Ne.symm (off.handles _ m))).trans (start_.ext _ _ lk)
  · intro q hq
    obtain ⟨i,entry⟩ := start_.slots _ hq
    exact ⟨i,entry.external,(body.frame _ _ (by decide)).trans entry.field⟩

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
