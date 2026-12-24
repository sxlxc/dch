module

public import DCH.Merger.Machine.ScanPivotNativeMemoCold
import Mathlib.Tactic

/-! The native cold search walks the predecessor links, with one final test and a paid iteration for every discarded point. -/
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

def single : Small := .branch (.equal 4 0) no
  (.seq cold (.branch (.equal 2 0) no discard))

def seek : Routine 10 9 := .repeatWhile (.equal 2 0) 0 (single.code 0)

theorem done_ (arg : Zig.Args s loc left P y) (init : s.reg 2=.nil)
    (atT : Zig.Args t loc left P y) (ev : single.exec s=some t)
    (same : t.heap=s.heap) (end_ : t.reg 2=t.reg 1) :
    seek.Runs s t 180 s.size := by
  have begin_ : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,init,arg.zero]
  have stop : (Comparison.equal 2 0).target t=some false := by simp [Comparison.target,end_,atT.zero,atT.cur]
  have go := Routine.while_step (reg:=0) begin_ (single.sound 0 ev).1 (Routine.while_done stop)
  have sz : t.size=s.size := by simp [Store.size,same]
  have cost : single.cost+2+1≤180 := by decide +kernel
  exact go.mono cost (by simp [sz])

theorem seek_runs (path : Retreat J arc right g Q y P R skipped)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap) (arg : Zig.Args s loc left P y)
    (init : s.reg 2=.nil) :
    ∃t,seek.Runs s t (180+180*skipped.length) s.size ∧ t.heap=s.heap ∧
      Stayed s t ∧ Zig.Args t loc left R y := by
  induction path generalizing s with
  | empty site =>
    let t := s.put 2 (s.reg 1)
    have test : (Comparison.equal 4 0).target s=some true := by
      simp [Comparison.target,arg.cand,arg.zero,Publish.encode]
    have ev : single.exec s=some t := by rw [single,Script.exec,test];rfl
    have atT : Zig.Args t loc left [] y := ⟨arg.zero,arg.cur,arg.cand,arg.base⟩
    have stay : Stayed s t := ⟨rfl,rfl,rfl⟩
    exact ⟨t,done_ arg init atT ev rfl rfl,rfl,stay,atT⟩
  | stop P x site pass =>
    obtain ⟨u,go,f,atU,_,flag⟩ := cold_exec site st heap arg
    let t := u.put 2 (u.reg 1)
    have test : (Comparison.equal 4 0).target s=some false := by simp [Comparison.target,arg.cand,arg.zero,Publish.encode]
    have check : (Comparison.equal 2 0).target u=some true := by simp [Comparison.target,flag,atU.zero,pass]
    have ev : single.exec s=some t := by
      simp only [single,Script.exec,test,Bool.false_eq_true,↓reduceIte,go,Option.bind_some,check]
      rfl
    have atT : Zig.Args t loc left (P++[x]) y := ⟨atU.zero,atU.cur,atU.cand,atU.base⟩
    have stay : Stayed s t := (stayed f).trans ⟨rfl,rfl,rfl⟩
    exact ⟨t,done_ arg init atT ev f.heap rfl,f.heap,stay,atT⟩
  | @step P R skipped x site bad _ ih =>
    obtain ⟨u,go,f,atU,prev,flag⟩ := cold_exec site st heap arg
    let b := (u.put 4 (u.reg 7)).put 2 .nil
    have test : (Comparison.equal 4 0).target s=some false := by simp [Comparison.target,arg.cand,arg.zero,Publish.encode]
    have check : (Comparison.equal 2 0).target u=some false := by simp [Comparison.target,flag,atU.zero,bad]
    have ev : single.exec s=some b := by
      simp only [single,Script.exec,test,Bool.false_eq_true,↓reduceIte,go,Option.bind_some,check]
      rfl
    have atB : Zig.Args b loc left P y := ⟨atU.zero,atU.cur,prev,atU.base⟩
    obtain ⟨t,walk,same,hold,end_⟩ := ih (s:=b) (f.heap.trans heap) atB rfl
    have begin_ : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,init,arg.zero]
    have full := Routine.while_step (reg:=0) begin_ (single.sound 0 ev).1 walk
    have sz : b.size=s.size := f.size
    refine ⟨t,full.mono ?_ (by simp [sz]),same.trans f.heap,
      ((stayed f).trans (show Stayed u b from ⟨rfl,rfl,rfl⟩)).trans hold,end_⟩
    have cost : single.cost+2≤180 := by decide +kernel
    rw [List.length_cons];omega

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
