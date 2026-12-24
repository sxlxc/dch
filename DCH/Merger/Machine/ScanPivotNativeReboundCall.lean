module

public import DCH.Merger.Machine.ScanPivotNativeReboundBank
import Mathlib.Tactic

/-! Unrestricted execution on the original two-bank representation including the opposite-side handoff. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

open Handoff
def merger (d : Bool) : Routine 16 9 :=
  .seq 0 ((((Handoff.gate d).code 0).bank 4).bank 2) (.branch (.equal 3 6)
    ((retreat d).bank 2)
    (.seq 0 (preserve.code 0) (.seq 0 ((retreat d).bank 2) (Handoff.repair d))))

theorem runs (e : Extra) (initial : Stored D dir l r A B I start s.heap)
    (valid : Relay.Valid I wallet) (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) :
    ∃F new_ k j skipped t es loc e',Handoff.Receipt I d p L f wallet F new_ k j skipped ∧
      (merger d).Runs (wide s start wallet e) (wide t loc new_ e')
        (5656+687*L.length+551*(fresh_).length+180*k+150*j+500*charge (Special I d p L) skipped)
        (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Relay.Valid target_ new_ ∧ Law target_ F ∧ Table t.heap target_ loc F := by
  obtain ⟨_,_,ready,_⟩ := initial.1.expose
  obtain ⟨left,right,cut⟩ := List.append_of_mem legal.exposed
  obtain ⟨b,ev,heap,h,pkt,dir_,high,low,flag⟩ := Handoff.gate_exec d initial arg cut
  obtain ⟨F,w,k,j,skip,t,es,loc,path,body,at_,out,frame,valid_,law_,tab_⟩ := retreat_runs
    (s:=b) (heap ▸ initial) valid law (heap ▸ tab) (h.trans arg) (dir_.trans root)
    (by rw [pkt,heap];exact packet) legal away dis private_
  have size : b.size=s.size := by simp [Store.size,heap]
  rw [size] at body
  have first := Routine.bank_runs _ e (Routine.bank_runs _ (book start wallet) ((Handoff.gate d).sound 0 ev).1)
  have test : (Comparison.equal 3 6).target (wide b start wallet e)=
      some (decide (¬Trigger I d left right)) := flag
  have fee (d : Bool) : (Handoff.gate d).cost+preserve.cost≤100 := by cases d <;> decide
  specialize fee d
  by_cases trigger : Trigger I d left right
  · rw [decide_eq_false (not_not.mpr trigger)] at test
    obtain ⟨u,prev_,y,next_,off⟩ := trigger.points cut
    obtain ⟨rfl,_,_⟩ := Handoff.clear path cut trigger.1
    have a : b.reg 5=.ptr (start u) := by rw [low,show left.getLast?=some u from prev_];rfl
    have c : b.reg 4=.ptr (start y) := by rw [high,show right.head?=some y from next_];rfl
    have pick := (preserve.sound 0 (preserve_exec e wallet a c)).1
    have up := Routine.bank_runs _ (Handoff.saved start u y) body
    have align_ : Handoff.saved start u y=Handoff.saved loc u y := by
      simp only [Handoff.saved,out.stable _ (Tangent.side_subset _ _ (List.mem_toFinset.mpr off.1)),
        out.stable _ (Tangent.side_subset _ _ (List.mem_toFinset.mpr off.2.1))]
    obtain ⟨C,E,next,_,_⟩ := out.resident
    obtain ⟨R,z,t',walk,last,eq,reg⟩ := Handoff.repair_runs ready.legal off legal next
    rw [←align_] at last
    have act := Routine.branch_runs (P:=(retreat d).bank 2) test
      (Routine.seq_runs 0 pick (Routine.seq_runs 0 up last))
    have age := out.size
    change (wide b start wallet e).size=s.size at size
    have cap : t.size≤s.size+2*L.length+(fresh_).length := by
      rw [←show b.size=s.size from size];omega
    refine ⟨F,_,k,j,skip,t',es,loc,_,.exit off path walk,(Routine.seq_runs 0 first act).mono
      (by omega) (by simp only [size];omega),heap ▸ at_,result_change out heap eq reg,?_,off.valid legal ready.legal walk,
      law_,eq ▸ tab_⟩
    simpa [OutputOwned,eq,reg,heap] using frame
  · rw [decide_eq_true trigger] at test
    have act := Routine.branch_runs
      (Q:=.seq 0 (preserve.code 0) (.seq 0 ((retreat d).bank 2) (Handoff.repair d))) test
      (Routine.bank_runs _ e body)
    change (wide b start wallet e).size=s.size at size
    refine ⟨F,w,k,j,skip,t,es,loc,e,.regular cut trigger path,(Routine.seq_runs 0 first act).mono
      (by omega) (by simp only [size];omega),heap ▸ at_,result_change out heap rfl rfl,?_,valid_,law_,tab_⟩
    simpa [OutputOwned,heap] using frame
end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
