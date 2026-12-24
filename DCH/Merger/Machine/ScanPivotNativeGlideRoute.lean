module

public import DCH.Merger.Machine.ScanPivotNativeGlideRun
import Mathlib.Tactic

/-! The small entry script checks whether even the initial opposing handle lies past the guard. -/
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

theorem short (g : Bool) (arg : Zig.Args t loc [p] [] y) (ev : beginAhead.exec s=some t)
    (same : t.heap=s.heap) (off : t.reg 2=t.reg 1) :
    (ahead g).Runs s t 175 s.size := by
  have end_ : (Comparison.equal 2 0).target t=some false := by simp [Comparison.target,off,arg.zero,arg.cur]
  have empty : (seekAhead g).Runs t t 1 t.size := Routine.while_done end_
  have run := Routine.seq_runs 0 (beginAhead.sound 0 ev).1 empty
  have size : t.size=s.size := by simp [Store.size,same]
  exact run.mono (by decide +kernel) (by simp [size])

theorem Route.runs (path : Route J g y edge R j) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (vis : y∈J.visible) (a : State s loc p y edge)
    (mem : ∀x∈edge,x∈J.side g) :
    ∃t,(ahead g).Runs s t (175+150*j) s.size ∧ t.heap=s.heap ∧ Stayed s t ∧
      Zig.Args t loc [p] R y := by
  cases path with
  | empty =>
    have test : (Comparison.equal 4 0).target s=some true := by simp [Comparison.target,a.tip,a.zero,Publish.encode]
    let t := s.put 2 (s.reg 1)
    have ev : beginAhead.exec s=some t := by rw [beginAhead,Script.exec,test];rfl
    have arg : Zig.Args t loc [p] [] y := ⟨a.zero,a.cur,a.tip,a.base⟩
    exact ⟨t,short g arg ev rfl rfl,rfl,⟨rfl,rfl,rfl⟩,arg⟩
  | wide ge =>
    obtain ⟨b,ev,eq,stay,_,finish⟩ := test_exec st heap vis (mem _ rfl) a
    exact ⟨b,short g (finish ge).1 ev eq (finish ge).2,eq,stay,(finish ge).1⟩
  | climb lt path =>
    obtain ⟨b,ev,eq,stay,init,_⟩ := test_exec st heap vis (mem _ rfl) a
    obtain ⟨t,go,same,hold,end_⟩ := path.runs st (eq.trans heap) vis (init lt).1 (init lt).2
    have size : b.size=s.size := by simp [Store.size,eq]
    have cost : beginAhead.cost≤24 := by decide +kernel
    exact ⟨t,(Routine.seq_runs 0 (beginAhead.sound 0 ev).1 go).mono (by omega) (by simp [size]),
      same.trans eq,stay.trans hold,end_⟩

theorem Start.members (seed : Start (J.side g) f p y) : ∀z∈cursor f p y (J.side g),z∈J.side g := by
  rcases seed.initial with ⟨eq,_⟩|⟨x,eq,low,_⟩
  · rw [eq];exact fun _ h => List.mem_of_mem_head? h
  · rw [eq];simpa using low.member

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
