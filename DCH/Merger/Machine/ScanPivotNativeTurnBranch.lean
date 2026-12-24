module

public import DCH.Merger.Machine.ScanPivotNativeTurnRebase
import Mathlib.Tactic

/-! The loop reads the owner of the newly selected cursor after each completed round. -/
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

theorem live_body (st : Staged w J dir l r A B loc seen) (heap : t.heap=w.heap)
    (site : Slice J left arc right d P Q y)
    (run : Trim.inspect.Runs s t 318 s.size)
    (arg : Zig.Args t loc left P y) (flag : t.reg 2=.nil) :
    ∃u,(body d).Runs s u 343 s.size ∧ u.heap=t.heap ∧ Stayed t u ∧
      Zig.Args u loc left P y ∧ u.reg 2=.nil := by
  obtain ⟨a,go,f,ok⟩ := Swing.membership_exec d st heap site.visible arg.cur arg.zero arg.cur
  have off : y∉J.side d := fun h => distinct site.dis h site.own_y rfl
  have stay := stayed f.toFrame
  have zero := stay.nil_.trans arg.zero
  have check : (Comparison.equal 2 0).target a=some false := by
    simp [Comparison.target,zero,ok,off]
  have u := (yes.sound 0 (s:=a) (t:=a.put 2 .nil) rfl).1
  have yes_ := Routine.branch_runs (P:=rest d) (Q:=yes.code 0) check u
  have next := Routine.seq_runs 0 ((Swing.membership 1 d).sound 0 go).1 yes_
  have test : (Comparison.equal 2 0).target t=some true := by simp [Comparison.target,flag,arg.zero]
  have act := Routine.seq_runs 0 run (Routine.branch_runs (P:=branch d) (Q:=Tangent.halt) test next)
  have size := run.output_size
  have last := arg.keep f
  refine ⟨a.put 2 .nil,act.mono ?_ (by simpa [f.size] using size),f.heap,
    ⟨stay.nil_,stay.base,stay.far_⟩,⟨last.zero,last.cur,last.cand,last.base⟩,rfl⟩
  cases d <;> decide +kernel

theorem crossed_body (site : Slice J left (arc++[x]) right d (P++[x]) Q y)
    (path : Glide.Climb J (!d) x b R j)
    (walk : Trail J left arc (y::right) (!d) R P x skipped)
    (st : Staged w J dir l r A B loc seen) (heap : t.heap=w.heap)
    (run : Trim.inspect.Runs s t 318 s.size)
    (blank : Blank w.heap loc arc) (arg : Zig.Args t loc left Q x) (start_ : t.reg 2=.nil)
    (guard_ : Stop J arc R P barrier) (m : Marker w.heap dir loc barrier)
    (low : left.getLast?=some b) :
    ∃u,(body d).Runs s u (735+320*(arc.length+(clip barrier skipped).length)+150*j) s.size ∧
      Wired w.heap u.heap J loc (arc++[x]) ∧ Stayed t u ∧
      u.reg 1=Publish.encode loc (arc++[x]).head? ∧ u.reg 2≠.nil := by
  obtain ⟨a,go,f,ok⟩ := Swing.membership_exec d st heap site.exchange.visible arg.cur arg.zero arg.cur
  have on : x∈J.side d := site.candidates _ (by simp)
  have stay := stayed f.toFrame
  have zero := stay.nil_.trans arg.zero
  have check : (Comparison.equal 2 0).target a=some true := by
    simp [Comparison.target,zero,ok,on]
  obtain ⟨u,finish,wire,keep,cur,halt⟩ :=
    rest_runs site.exchange path walk st (f.heap.trans heap) blank (arg.keep f)
      (ok.mpr on) guard_ m low
  have yes_ := Routine.branch_runs (P:=rest d) (Q:=yes.code 0) check finish
  have next := Routine.seq_runs 0 ((Swing.membership 1 d).sound 0 go).1 yes_
  have test : (Comparison.equal 2 0).target t=some true := by simp [Comparison.target,start_,arg.zero]
  have act := Routine.seq_runs 0 run (Routine.branch_runs (P:=branch d) (Q:=Tangent.halt) test next)
  have size := run.output_size
  refine ⟨u,act.mono ?_ (by simpa [f.size] using size),wire,stay.trans keep,cur,halt⟩
  have cost : (Swing.membership 1 d).cost≤10 := by cases d <;> decide +kernel
  omega

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
