module

public import DCH.Merger.Machine.ScanPivotNativeGlideWatch
import Mathlib.Tactic

/-! The entire climb executes by pointer steps with one final failed probe and constant live space. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

structure State (s : Local) (loc : Point → ℕ) (p y : Point) (x : Option Point) : Prop where
  zero : s.reg 0=.nil
  cur : s.reg 1=.ptr (loc y)
  tip : s.reg 4=Publish.encode loc x
  base : s.reg 5=.ptr (loc p)

theorem Climb.runs (path : Climb J g y x R j) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (vis : y∈J.visible) (a : State s loc p y (some x))
    (init : s.reg 2=.nil) :
    ∃t,(seekAhead g).Runs s t (150+150*j) s.size ∧ t.heap=s.heap ∧ Stayed s t ∧
      Zig.Args t loc [p] R y := by
  have fee : (tick g).cost+2+1≤150 := by cases g <;> decide +kernel
  induction path generalizing s with
  | @stop x P Q cut done_ =>
    obtain ⟨b,ev,eq,stay,cur,flag,at_⟩ := probe_step st heap vis cut a.zero a.cur a.tip
    have off : b.reg 2≠.nil := by
      intro on
      obtain ⟨_,m,move⟩ := flag.mp on
      exact done_ _ m move
    have begin_ : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,init,a.zero]
    have end_ : (Comparison.equal 2 0).target b=some false := by simp [Comparison.target,off,stay.nil_,a.zero]
    have act := Routine.while_step (reg:=0) begin_ ((tick g).sound 0 ev).1 (Routine.while_done end_)
    have size : b.size=s.size := by simp [Store.size,eq]
    exact ⟨b,act.mono (by omega) (by simp [size]),eq,stay,stay.nil_.trans a.zero,cur.trans a.cur,
      by rw [at_,ite_eq_right off,List.getLast?_concat];rfl,stay.base.trans a.base⟩
  | @step x z P Q R j cut move tail ih =>
    obtain ⟨b,ev,eq,stay,cur,flag,at_⟩ := probe_step st heap vis cut a.zero a.cur a.tip
    have on : b.reg 2=.nil := flag.mpr ⟨_,rfl,move⟩
    have next_ : State b loc p y (some z) :=
      ⟨stay.nil_.trans a.zero,cur.trans a.cur,by rw [at_,ite_eq_left on];rfl,stay.base.trans a.base⟩
    obtain ⟨t,go,same,kept,final⟩ := ih (eq.trans heap) next_ on
    have begin_ : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,init,a.zero]
    have act := Routine.while_step (reg:=0) begin_ ((tick g).sound 0 ev).1 go
    have size : b.size=s.size := by simp [Store.size,eq]
    exact ⟨t,act.mono (by omega) (by simp [size]),same.trans eq,stay.trans kept,final⟩

def beginAhead : Small := .branch (.equal 4 0) no
  (.seq (Tangent.pair 4 1 false) (.branch (.less 2 3) yes (.seq (assign (.clear 4)) no)))
def ahead (g : Bool) : Routine 10 9 := .seq 0 (beginAhead.code 0) (seekAhead g)

theorem test_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (vis : y∈J.visible) (mx : x∈J.side g) (a : State s loc p y (some x)) :
    ∃b,beginAhead.exec s=some b ∧ b.heap=s.heap ∧ Stayed s b ∧
      (x.1<y.1 → State b loc p y (some x) ∧ b.reg 2=.nil) ∧
      (y.1≤x.1 → Zig.Args b loc [p] [] y ∧ b.reg 2=b.reg 1) := by
  have tip : s.reg 4=.ptr (loc x) := a.tip
  have test : (Comparison.equal 4 0).target s=some false := by simp [Comparison.target,tip,a.zero]
  let c := Tangent.pairOut s x y false
  have hx := Tangent.side_subset _ _ (List.mem_toFinset.mpr mx)
  have hy := upperVertices_subset _ (mem_upperChain.mp vis)
  have compare_ : (Tangent.pair 4 1 false).exec s=some c :=
    Tangent.pair_exec (s:=s) (heap ▸ Tangent.fields st hx : Tangent.At s.heap (loc x) x)
      (heap ▸ Tangent.fields st hy) tip a.cur (by decide) _
  have flag : (Comparison.less 2 3).target c=some (decide (x.1<y.1)) := rfl
  by_cases lt : x.1<y.1
  · refine ⟨c.put 2 .nil,?_,rfl,⟨rfl,rfl,rfl⟩,fun _ => ⟨⟨a.zero,a.cur,tip,a.base⟩,rfl⟩,
      fun h => (lt.not_ge h).elim⟩
    simp only [beginAhead,Script.exec,test,Bool.false_eq_true,↓reduceIte,compare_,Option.bind_some,flag,
      decide_eq_true lt]
    rfl
  · refine ⟨(c.put 4 .nil).put 2 (c.reg 1),?_,rfl,⟨rfl,rfl,rfl⟩,fun h => (lt h).elim,
      fun _ => ⟨⟨a.zero,a.cur,rfl,a.base⟩,rfl⟩⟩
    simp only [beginAhead,Script.exec,test,Bool.false_eq_true,↓reduceIte,compare_,Option.bind_some,flag,
      decide_eq_false lt]
    rfl

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
