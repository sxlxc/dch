module

public import DCH.Merger.Machine.ScanPivotNativeSwingTrial
import Mathlib.Tactic

/-! The guarded branch reuses the linked successor search. It restores the original right-hand locator by a source-link read. -/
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

namespace Zig.Swing
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

variable {b : Point} {T : List Point}

def seek (d : Bool) : Routine 10 9 :=
  .seq 0 (arrange.code 0) (.seq 0 (Glide.seekAhead (!d)) ((returnTo d).code 0))
def test (d : Bool) : Routine 10 9 :=
  .seq 0 (trial.code 0) (.branch (.equal 2 0) (seek d) Tangent.halt)
def adjust (d : Bool) : Routine 10 9 :=
  .seq 0 ((enabled d).code 0) (.branch (.equal 2 0) (test d) Tangent.halt)

theorem seek_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left (arc++[q]) right g P Q y)
    (diff : d≠g) (high : Q.getLast?=some q) (low : left.getLast?=some b)
    (path : Glide.Climb J g q b R j) (at_ : s.reg 7=Publish.encode loc Q.getLast?)
    (arg : Zig.Args s loc left T y) :
    ∃t,(seek d).Runs s t (180+150*j) s.size ∧ t.heap=s.heap ∧ Stayed s t ∧ Zig.Args t loc left R y := by
  have eq : g=(!d) := by cases g <;> cases d <;> simp_all
  subst g
  obtain ⟨U,rfl⟩ := List.getLast?_eq_some_iff.mp high
  obtain ⟨tail,cut⟩ := site.own
  have side : J.side d=U++q::y::tail := by simpa using cut
  let c := ((s.put 1 (s.reg 7)).put 4 (s.reg 5)).put 2 .nil
  have prep : arrange.exec s=some c := rfl
  have base : s.reg 5=.ptr (loc b) := by rw [arg.base,low];rfl
  have next_ : Glide.State c loc b q (some b) :=
    ⟨arg.zero,by rw [high] at at_;exact at_,base,base⟩
  obtain ⟨m,go,eq,stay,here⟩ := path.runs (s:=c) st heap site.take_own.visible next_ rfl
  obtain ⟨t,end_,same,hold,out⟩ := return_exec st (eq.trans heap) side here low
  have run := Routine.seq_runs 0 (arrange.sound 0 prep).1
    (Routine.seq_runs 0 go ((returnTo d).sound 0 end_).1)
  have fee : arrange.cost+(returnTo d).cost+152≤180 := by cases d <;> decide +kernel
  have sz : m.size=s.size := by simp [Store.size,eq,c,Store.put]
  have size : c.size=s.size := rfl
  exact ⟨t,run.mono (by omega) (by simp [sz,size]),same.trans eq,
    (show Stayed s c from ⟨rfl,rfl,rfl⟩).trans (stay.trans hold),out⟩

theorem Plan.runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right g P Q y) (plan : Plan J d g left P Q y R j)
    (arg : Zig.Args s loc left P y) :
    ∃t,(adjust d).Runs s t (520+150*j) s.size ∧ t.heap=s.heap ∧ Stayed s t ∧
      Zig.Args t loc left R y := by
  obtain ⟨u,ev,f,ok⟩ := enabled_exec d st heap site arg
  have at_ := arg.keep f
  have check : (Comparison.equal 2 0).target u=some (decide (Enabled J d g left P)) := by
    simp [Comparison.target,ok,at_.zero]
  have fees : (enabled d).cost+trial.cost+184≤520 := by cases d <;> decide +kernel
  have start_ := ((enabled d).sound 0 ev).1
  have size := f.size
  cases plan with
  | off closed =>
    rw [decide_eq_false closed] at check
    have tiny : Tangent.halt.Runs u u 0 u.size := ((.skip : Small).sound 0 (s:=u) (t:=u) rfl).1
    have act := Routine.branch_runs (P:=test d) check tiny
    exact ⟨u,(Routine.seq_runs 0 start_ act).mono (by omega) (by simp [size]),f.heap,stayed f.toFrame,at_⟩
  | stay on face hold =>
    rw [decide_eq_true on] at check
    obtain ⟨m,go,eq,stay,here,_,flag⟩ := trial_exec face site st (f.heap.trans heap) at_
    have test_ : (Comparison.equal 2 0).target m=some false := by simp [Comparison.target,mt flag.mp hold,here.zero]
    have tiny : Tangent.halt.Runs m m 0 m.size := ((.skip : Small).sound 0 (s:=m) (t:=m) rfl).1
    have next_ := Routine.branch_runs (P:=seek d) test_ tiny
    have act := Routine.branch_runs (Q:=Tangent.halt) check (Routine.seq_runs 0 (trial.sound 0 go).1 next_)
    have sz : m.size=u.size := by simp [Store.size,eq]
    exact ⟨m,(Routine.seq_runs 0 start_ act).mono (by omega) (by simp [size,sz]),
      eq.trans f.heap,(stayed f.toFrame).trans stay,here⟩
  | slide on face advance_ high low path =>
    rw [decide_eq_true on] at check
    obtain ⟨m,go,eq,stay,here,link,flag⟩ := trial_exec face site st (f.heap.trans heap) at_
    obtain ⟨_,rfl⟩ := face.advance site advance_ high
    have test_ : (Comparison.equal 2 0).target m=some true := by simp [Comparison.target,flag.mpr advance_,here.zero]
    obtain ⟨t,body,same,kept,out⟩ :=
      seek_runs st ((eq.trans f.heap).trans heap) site on.1 high low path link here
    have next_ := Routine.branch_runs (Q:=Tangent.halt) test_ body
    have act := Routine.branch_runs (Q:=Tangent.halt) check (Routine.seq_runs 0 (trial.sound 0 go).1 next_)
    have sz : m.size=u.size := by simp [Store.size,eq]
    exact ⟨t,(Routine.seq_runs 0 start_ act).mono (by omega) (by simp [size,sz]),
      same.trans (eq.trans f.heap),(stayed f.toFrame).trans (stay.trans kept),out⟩

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
