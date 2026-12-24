module

public import DCH.Merger.Machine.ScanPivotNativeShieldPrune
import Mathlib.Tactic

/-! The replacement program first tests the stored interval. On a miss it continues with the endpoint and moving-guard algorithm. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open Handoff
open Rebound (charge Special)

def direct (d : Bool) : Routine 16 9 :=
  .seq 0 (((prune d).code 0).bank 2) ((((algorithm d).bank 4)).bank 2)

def merger (d : Bool) : Routine 16 9 := .seq 0 ((gate d).bank 2)
  (.branch (.equal 6 8) (direct d) (RimDelete.merger d))

def Receipt (I : Inputs) (d : Bool) (p : Point) (L : List Point) (f : Mate) (wallet : Wallet)
    (F : Mate) (new_ : Wallet) (k j : ℕ) (skipped : List Point) :=
  (Test I d p f wallet ∧ F=bookAfter f p L ∧ new_=trim wallet d p ∧ k=0 ∧ j=0 ∧ skipped=[]) ∨
    (¬Test I d p f wallet ∧ RimDelete.Receipt I d p L f wallet F new_ k j skipped)

theorem runs (e : Extra) (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F new_ k j skipped t es loc e',Receipt I d p L f wallet F new_ k j skipped ∧
      (merger d).Runs (wide s start wallet e) (wide t loc new_ e')
        (5898+687*L.length+551*(fresh_).length+180*k+150*j+500*charge (Special I d p L) skipped)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by

  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨b,body,heap,keep,pkt,dir_,flag⟩ := gate_runs initial law tab valid arg root cut d
  have size : b.size=s.size := by simp [Store.size,heap]
  have age : (wide b start wallet e).size=s.size := size
  have go := Routine.bank_runs _ e body
  have test : (Comparison.equal 6 8).target (wide b start wallet e)=some (decide (Test I d p f wallet)) := flag
  by_cases mode : Test I d p f wallet
  · rw [decide_eq_true mode] at test
    obtain ⟨y,next⟩ := mode.next
    obtain ⟨t,es,loc,run,at_,out,frame,law_,tab_⟩ :=
      local_call (s:=b) (heap ▸ initial) law (heap ▸ tab) (keep.trans arg) (dir_.trans root)
        (by rw [pkt,heap];exact packet) legal away dis private_ mode valid
    have hp := upperVertices_subset _ (mem_upperChain.mp legal.exposed)
    have trimmed : Relay.Valid I (trim wallet d p) := fun _ _ _ h => valid _ _ _ (sub h)
    have eq := agree trimmed out.stable
    have first := Routine.bank_runs _ e ((prune d).sound 0 (prune_exec
      (keep.trans arg) (heap ▸ tab) hp valid d)).1
    have latter := Routine.bank_runs _ e (Routine.bank_runs _ (book start (trim wallet d p)) run)
    have term_ : (direct d).Runs (wide b start wallet e) (wide t loc (trim wallet d p) e)
        (450+37*L.length+127*(fresh_).length) (s.size+2*L.length+(fresh_).length) := by
      have initialSize : (Relay.enter b start wallet).size=s.size := size
      unfold wide Relay.enter
      rw [eq]
      have cap : (prune d).cost≤8 := by cases d <;> decide
      exact (Routine.seq_runs 0 first latter).mono (by omega) (by omega)
    have step_ := Routine.branch_runs (Q:=RimDelete.merger d) test term_
    refine ⟨_,_,0,0,[],t,es,loc,e,.inl ⟨mode,rfl,rfl,rfl,rfl,rfl⟩,
      (Routine.seq_runs 0 go step_).mono (by omega) (by omega),heap ▸ at_,
      result_change out heap rfl rfl,?_,prune_valid valid (was_exclusive away dis) legal next,law_,tab_⟩
    simpa [OutputOwned,heap] using frame
  · rw [decide_eq_false mode] at test
    obtain ⟨F,new_,k,j,skip,t,es,loc,e',path,run,at_,out,frame,rest⟩ :=
      RimDelete.runs e (s:=b) (heap ▸ initial) valid law (heap ▸ tab) (keep.trans arg) (dir_.trans root)
        (by rw [pkt,heap];exact packet) legal away dis private_
    rw [size] at run
    have next := Routine.branch_runs (P:=direct d) test run
    refine ⟨F,new_,k,j,skip,t,es,loc,e',.inr ⟨mode,path⟩,
      (Routine.seq_runs 0 go next).mono (by omega) (by omega),heap ▸ at_,
      result_change out heap rfl rfl,?_,rest⟩
    simpa [OutputOwned,heap] using frame


end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
