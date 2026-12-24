module

public import DCH.Merger.Machine.ScanPivotNativeReboundGate
import Mathlib.Tactic

/-! A successful gate finishes the remaining arc. A failed gate executes one original round and reconsiders the direction. -/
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

def single : Routine 10 9 := .seq 0 ((assign (.clear 2)).code 0) Trim.inspect

def round (d : Bool) : Routine 10 9 := .seq 0 ((gate d).code 0)
  (.branch (.equal 2 0) (recover (!d)) single)

def search (d : Bool) : Routine 10 9 := .repeatWhile (.equal 2 0) 0 (round d)

theorem fee (d : Bool) : (gate d).cost≤100 := by cases d <;> decide +kernel

def work (arc skipped : List Point) := 1000+500*(arc.length+skipped.length)

def Answer (d : Bool) (s : Local) (h : Storage) (loc : Point → ℕ) (J : Inputs) (arc : List Point)
    (y : Point) (skipped : List Point) : Prop :=
  ∃t,(search d).Runs s t (work arc skipped) s.size ∧ Wired h t.heap J loc (arc++[y]) ∧
    Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head?

theorem accepted (site : Slice J left arc right g P Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y) (start_ : s.reg 2=.nil)
    (tag : Stop J arc P Q barrier) (m : Marker w.heap dir loc barrier)
    (on : Enabled J d g left P Q barrier) :
    Answer d s w.heap loc J arc y skipped := by
  obtain ⟨b,ev,eq,hold,at_,flag⟩ := gate_exec d st heap m site arg tag
  rw [decide_eq_true on] at flag
  obtain ⟨⟨diff,_,z,low,own⟩,mark⟩ := on
  have id : g=(!d) := by cases g <;> cases d <;> first |rfl|contradiction
  subst g
  obtain ⟨t,last,wired,fr,head_,stop⟩ := recover_runs site tag mark low own st (eq.trans heap) m blank at_
  have act := Routine.seq_runs 0 ((gate d).sound 0 ev).1 (Routine.branch_runs (Q:=single) flag last)
  have size : b.size=s.size := congrArg (fun k => k.keys.card) eq
  have end_ : t.size=s.size := congrArg Finset.card (wired.keys.trans (congrArg _ heap.symm))
  have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,arg.zero]
  have exit_ : (Comparison.equal 2 0).target t=some false := by
    simp [Comparison.target,stop,fr.nil_,at_.zero]
  have run := Routine.while_step (reg:=0) enter act (Routine.while_done exit_)
  exact ⟨t,run.mono (by have n := fee d;unfold work;omega) (by simp [size,end_]),wired,hold.trans fr,head_⟩

theorem declined (site : Slice J left arc right g P Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (arg : Zig.Args s loc left P y) (tag : Stop J arc P Q barrier)
    (m : Marker w.heap dir loc barrier) (off : ¬Enabled J d g left P Q barrier) :
    ∃u,u.heap=s.heap ∧ Stayed s u ∧ Zig.Args u loc left P y ∧ u.reg 2=.nil ∧
      ∀t k,Trim.inspect.Runs u t k u.size → (round d).Runs s t (110+k) s.size := by
  obtain ⟨b,ev,eq,hold,at_,flag⟩ := gate_exec d st heap m site arg tag
  rw [decide_eq_false off] at flag
  let u := b.put 2 .nil
  have clear := ((assign (.clear 2) : Small).sound 0 (s:=b) (t:=u) rfl).1
  refine ⟨u,eq,⟨hold.nil_,hold.base,hold.far_⟩,⟨at_.zero,at_.cur,at_.cand,at_.base⟩,rfl,?_⟩
  intro t k go
  have size : b.size=s.size := congrArg (fun k => k.keys.card) eq
  have sz : u.size=b.size := rfl
  have act := Routine.seq_runs 0 ((gate d).sound 0 ev).1
    (Routine.branch_runs (P:=recover (!d)) flag (Routine.seq_runs 0 clear go))
  have n := fee d
  exact act.mono (by rw [show (assign (.clear 2) : Small).cost=1 by decide];omega) (by simp [size,sz])

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
