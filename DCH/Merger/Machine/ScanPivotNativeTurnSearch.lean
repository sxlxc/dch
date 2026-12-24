module

public import DCH.Merger.Machine.ScanPivotNativeTurnGate
import Mathlib.Tactic

/-! Conditional calibrated sweep, preserving the surrounding registers and all uninvolved heap fields. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

def plain : Routine 10 9 := .seq 0 (yes.code 0) Trim.search
def search (d : Bool) : Routine 10 9 :=
  .seq 0 ((enabled d).code 0) (.branch (.equal 2 0) (seek d) plain)

theorem Trace.runs (walk : Trace J d left arc right g P Q y j skipped)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y)
    (guard_ : Stop J arc P Q barrier) (m : Marker w.heap dir loc barrier)
    (edit : ∀z∈barrier,z∈J.side d) :
    ∃t,(search d).Runs s t (680+350*(arc.length+(clip barrier skipped).length)+150*j) s.size ∧
      Wired w.heap t.heap J loc (arc++[y]) ∧ Stayed s t ∧
      t.reg 1=Publish.encode loc (arc++[y]).head? := by
  obtain ⟨u,ev,f,ok⟩ := enabled_exec d st heap walk.site arg
  have at_ := arg.keep f
  have test : (Comparison.equal 2 0).target u=some (decide (Enabled J d g left)) := by
    simp [Comparison.target,ok,at_.zero]
  have paid : (enabled d).cost≤30 := by cases d <;> decide +kernel
  have start_ := ((enabled d).sound 0 ev).1
  have size := f.size
  cases walk with
  | straight off path =>
    let b := u.put 2 .nil
    have init := (yes.sound 0 (s:=u) (t:=b) rfl).1
    have here : Zig.Args b loc left P y := ⟨at_.zero,at_.cur,at_.cand,at_.base⟩
    obtain ⟨t,go,wire,stay,cur⟩ := Trim.sweep_runs (s:=b) path st (f.heap.trans heap) blank here rfl guard_ m
    rw [decide_eq_false off] at test
    have act := Routine.branch_runs (P:=seek d) (Q:=plain) test (Routine.seq_runs 0 init go)
    have sz : b.size=u.size := rfl
    refine ⟨t,(Routine.seq_runs 0 start_ act).mono ?_ (by simp [sz,size]),
      wire,(stayed f.toFrame).trans ⟨stay.nil_,stay.base,stay.far_⟩,cur⟩
    rw [show yes.cost=1 by decide]
    unfold Trim.work
    omega
  | turn same own low path =>
    subst g
    have on : Enabled J d d left := ⟨rfl,_,low,own⟩
    rw [decide_eq_true on] at test
    obtain ⟨t,go,wire,stay,cur⟩ :=
      path.runs st (f.heap.trans heap) blank at_ (ok.mpr on) guard_ m edit low
    have act := Routine.branch_runs (P:=seek d) (Q:=plain) test go
    exact ⟨t,(Routine.seq_runs 0 start_ act).mono (by unfold fee;omega) (by simp [size]),
      wire,(stayed f.toFrame).trans stay,cur⟩

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
