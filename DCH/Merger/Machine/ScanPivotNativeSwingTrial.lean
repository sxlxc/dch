module

public import DCH.Merger.Machine.ScanPivotNativeSwingTest
import Mathlib.Tactic

/-! Classify the winner from the actual predecessor and orientation routines before committing either incoming bridge. -/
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

variable {T : List Point}

def choose : Small := .seq probe (.branch (.equal 2 0) .skip (assign (.copy 7 4)))
def trial : Small := .seq choose contest

theorem choose_exec (face : Face left y P T x)
    (site : Slice J left arc right g P Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (arg : Zig.Args s loc left P y) :
    ∃t,choose.exec s=some t ∧ t.heap=s.heap ∧ Stayed s t ∧ Zig.Args t loc left (T++[x]) y := by
  cases face with
  | direct pass =>
    obtain ⟨t,go,f,hit,_,flag⟩ := probe_exec site st heap arg
    have test : (Comparison.equal 2 0).target t=some true := by
      simp [Comparison.target,flag.mpr pass,hit.zero]
    exact ⟨t,by simp [choose,Script.exec,go,test],f.heap,stayed f,hit⟩
  | tied bad _ =>
    obtain ⟨t,go,f,hit,next_,flag⟩ := probe_exec site st heap arg
    have test : (Comparison.equal 2 0).target t=some false := by
      have off := mt flag.mp bad
      simp [Comparison.target,off,hit.zero]
    refine ⟨t.put 4 (t.reg 7),?_,f.heap,(stayed f).trans ⟨rfl,rfl,rfl⟩,hit.zero,hit.cur,next_,hit.base⟩
    simp only [choose,Script.exec,go,Option.bind_some,test,Bool.false_eq_true,↓reduceIte];rfl

theorem trial_exec (face : Face left y P T x)
    (site : Slice J left arc right g P Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (arg : Zig.Args s loc left P y) :
    ∃t,trial.exec s=some t ∧ t.heap=s.heap ∧ Stayed s t ∧ Zig.Args t loc left (T++[x]) y ∧
      t.reg 7=Publish.encode loc Q.getLast? ∧ (t.reg 2=.nil ↔ Move x y Q.getLast?) := by
  obtain ⟨u,act,eq,stay,hit⟩ := choose_exec face site st heap arg
  obtain ⟨t,go,f,at_,next_,flag⟩ := contest_exec (face.site site) st (eq.trans heap) hit
  exact ⟨t,by simp only [trial,Script.exec,act,Option.bind_some,go],f.heap.trans eq,stay.trans (stayed f),
    at_,next_,flag⟩

def arrange : Small := ops [.assignment (.copy 7 1),.assignment (.copy 5 4),.assignment (.clear 2)]

def returnTo (d : Bool) : Small :=
  .seq (ops [.assignment (.copy 4 6),.assignment (.copy 1 4)])
    (.seq (Glide.follow 4 d) (ops [.assignment (.copy 7 1),.assignment (.copy 6 4)]))

theorem return_exec {b : Point}
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.side d=Q++q::y::right) (arg : Zig.Args s loc [b] R q)
    (low : left.getLast?=some b) :
    ∃t,(returnTo d).exec s=some t ∧ t.heap=s.heap ∧ Stayed s t ∧ Zig.Args t loc left R y := by
  let c := (s.put 6 (s.reg 4)).put 4 (s.reg 1)
  let m := c.put 7 (.ptr (loc y))
  let t := (m.put 1 (m.reg 7)).put 4 (m.reg 6)
  have first : (ops [.assignment (.copy 4 6),.assignment (.copy 1 4)]).exec s=some c := rfl
  have go : (Glide.follow 4 d).exec c=some m := Glide.follow_next (s:=c) st heap cut arg.cur arg.zero
  refine ⟨t,?_,rfl,⟨rfl,rfl,rfl⟩,arg.zero,rfl,arg.cand,by rw [low];exact arg.base⟩
  simp only [returnTo,Script.exec,first,Option.bind_some,go];rfl

end Zig.Swing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
