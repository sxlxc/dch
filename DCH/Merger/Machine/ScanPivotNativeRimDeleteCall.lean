module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteGate
import Mathlib.Tactic

/-! Total PM call, preserving both public and private tables even when the rightmost point was the only visible guard. -/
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

namespace Zig.RimDelete
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
open Handoff
open Rebound (charge Special)
theorem runs (e : Extra) (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F new_ k j skipped t es loc e',Receipt I d p L f wallet F new_ k j skipped ∧
      (merger d).Runs (wide s start wallet e) (wide t loc new_ e')
        (5676+687*L.length+551*(fresh_).length+180*k+150*j+500*charge (Special I d p L) skipped)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by

  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨b,ev,heap,keep,pkt,dir_,flag⟩ := gate_exec initial arg cut packet
  have size : b.size=s.size := by simp [Store.size,heap]
  have age : (wide b start wallet e).size=s.size := size
  have go := Routine.bank_runs _ e (Routine.bank_runs _ (book start wallet) (gate.sound 0 ev).1)
  have test : (Comparison.equal 4 2).target (wide b start wallet e)=some (decide (Top I p L)) := flag
  have fee : gate.cost≤16 := by decide
  by_cases mode : Top I p L
  · rw [decide_eq_true mode] at test
    obtain ⟨empty_,_,end_⟩ := mode
    obtain ⟨t,es,loc,run,at_,out,frame,law_,tab_⟩ :=
      actual (s:=b) (heap ▸ initial) law (heap ▸ tab) (keep.trans arg) (dir_.trans root)
        (by rw [pkt,heap];exact packet) legal away dis private_ empty_ end_
    rw [size] at run
    have first := Routine.bank_runs _ e (wipe.sound 0 (wipe_exec b start wallet)).1
    have latter := Routine.bank_runs _ e (Routine.bank_runs _ (book loc empty) run)
    have term_ : (terminal d).Runs (wide b start wallet e) (wide t loc empty e)
        (1810+37*L.length+551*(fresh_).length) (s.size+2*L.length+(fresh_).length) := by
      have initialSize : (Relay.enter b start wallet).size=s.size := size
      exact (Routine.seq_runs 0 first latter).mono (by rw [show wipe.cost=8 by decide];omega) (by omega)
    have next := Routine.branch_runs (Q:=Rebound.merger d) test term_
    refine ⟨_,empty,0,0,[],t,es,loc,e,.inl ⟨⟨empty_,_,end_⟩,rfl,rfl,rfl,rfl,rfl⟩,
      (Routine.seq_runs 0 go next).mono (by omega) (by omega),heap ▸ at_,
      result_change out heap rfl rfl,?_,Relay.Valid.empty,law_,tab_⟩
    simpa [OutputOwned,heap] using frame
  · rw [decide_eq_false mode] at test
    obtain ⟨F,new_,k,j,skip,t,es,loc,e',path,run,at_,out,frame,rest⟩ :=
      Rebound.runs e (s:=b) (heap ▸ initial) valid law (heap ▸ tab) (keep.trans arg) (dir_.trans root)
        (by rw [pkt,heap];exact packet) legal away dis private_
    rw [size] at run
    have next := Routine.branch_runs (P:=terminal d) test run
    refine ⟨F,new_,k,j,skip,t,es,loc,e',.inr ⟨mode,path⟩,
      (Routine.seq_runs 0 go next).mono (by omega) (by omega),heap ▸ at_,
      result_change out heap rfl rfl,?_,rest⟩
    simpa [OutputOwned,heap] using frame

end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
