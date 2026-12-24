module

public import DCH.Merger.Machine.ScanPivotNativeReboundRound
import Mathlib.Tactic

/-! The original trim marker still closes the arc when the recovery gate is false. -/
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
theorem terminal (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right d P Q y)
    (closed : P.getLast?=barrier ∨ ¬openLeft left.getLast? P)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y)
    (guard_ : Stop J arc P Q barrier) (m : Marker w.heap dir loc barrier) :
    ∃t,Trim.inspect.Runs s t (210+76*arc.length) s.size ∧ Wired w.heap t.heap J loc (arc++[y]) ∧
      Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head? ∧ t.reg 2≠.nil := by
  obtain ⟨a,ev,same,fr,atA,test⟩ := read_exec st heap m site arg (marker_valid site guard_)
  have init := readMarker.sound 0 ev
  have branch : ∃t,(Routine.branch (.equal 4 3) endNow Zig.body).Runs a t
      (200+76*arc.length) a.size ∧ Wired w.heap t.heap J loc (arc++[y]) ∧
      Stayed a t ∧ t.reg 1=Publish.encode loc (arc++[y]).head? ∧ t.reg 2≠.nil := by
    by_cases eq : P.getLast?=barrier
    · have yes_ : (Comparison.equal 4 3).target a=some true := by simp [test,eq]
      let b := a.put 4 .nil
      have setup := ((assign (.clear 4)).sound 0 (s:=a) (t:=b) rfl).1
      obtain ⟨t,go,wire,g,cur,halt⟩ := close_runs (s:=b) st (same.trans heap) (guard_.closed site eq)
        (by simp [openLeft]) blank ⟨atA.zero,atA.cur,rfl,atA.base⟩
      have act := Routine.branch_runs (P:=endNow) (Q:=Zig.body) yes_ (Routine.seq_runs 0 setup go)
      have size : b.size=a.size := rfl
      exact ⟨t,act.mono (by rw [show (assign (.clear 4) : Small).cost=1 by decide];omega) (by simp [size]),wire,⟨g.nil_,g.base,g.far_⟩,cur,halt⟩
    · have no : (Comparison.equal 4 3).target a=some false := by simp [test,eq]
      have stop := closed.resolve_left eq
      obtain ⟨u,act,f,flag⟩ := Zig.gate_exec site st (same.trans heap) atA
      have cmp : (Comparison.equal 2 0).target u=some false := by
        simp [Comparison.target,(atA.keep f).zero,flag,stop]
      obtain ⟨t,go,wire,g,cur,halt⟩ := close_runs st (f.heap.trans (same.trans heap)) site stop blank (atA.keep f)
      have run := Routine.branch_runs (P:=Zig.round.code 0) (Q:=close) cmp go
      have result := Routine.branch_runs (P:=endNow) (Q:=Zig.body) no
        (Routine.seq_runs 0 (Zig.gate.sound 0 act).1 run)
      rw [f.size] at result
      refine ⟨t,result.mono ?_ (by simp),wire,(stayed f.toFrame).trans g,cur,halt⟩
      have bound : Zig.gate.cost≤40 := by decide
      omega
  obtain ⟨t,go,wire,g,cur,halt⟩ := branch
  have run := Routine.seq_runs 0 init.1 go
  have bound : readMarker.cost≤6 := by decide
  exact ⟨t,run.mono (by omega) (by simp [init.2]),wire,fr.trans g,cur,halt⟩

theorem finish (site : Slice J left arc right g P Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y) (start_ : s.reg 2=.nil)
    (tag : Stop J arc P Q barrier) (m : Marker w.heap dir loc barrier)
    (closed : P.getLast?=barrier ∨ ¬openLeft left.getLast? P) :
    Answer d s w.heap loc J arc y skipped := by
  by_cases on : Enabled J d g left P Q barrier
  · exact accepted site st heap blank arg start_ tag m on
  obtain ⟨u,eq,hold,at_,_,run⟩ := declined site st heap arg tag m on
  obtain ⟨t,step,wire,fr,head_,stop⟩ := terminal st (eq.trans heap) site closed blank at_ tag m
  have size : t.size=s.size := congrArg Finset.card (wire.keys.trans (congrArg _ heap.symm))
  have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,arg.zero]
  have exit_ : (Comparison.equal 2 0).target t=some false := by
    simp [Comparison.target,stop,fr.nil_,at_.zero]
  have go := Routine.while_step (reg:=0) enter (run t _ step) (Routine.while_done exit_)
  exact ⟨t,go.mono (by unfold work;omega) (by simp [size]),wire,hold.trans fr,head_⟩

theorem active (site : Slice J left arc right g (P++[x]) Q y)
    (live : Live left.getLast? x) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (arg : Zig.Args s loc left (P++[x]) y)
    (tag : Stop J arc (P++[x]) Q barrier) (m : Marker w.heap dir loc barrier)
    (ne : barrier≠some x) (off : ¬Enabled J d g left (P++[x]) Q barrier) :
    ∃u,u.heap=s.heap ∧ Stayed s u ∧ Zig.Args u loc left (P++[x]) y ∧
      ∀t,Zig.round.exec u=some t → (round d).Runs s t 428 s.size := by
  obtain ⟨a,eq,hold,at_,_,run⟩ := declined site st heap arg tag m off
  obtain ⟨b,f,fr,atB,step⟩ := Trim.active site live st (eq.trans heap) at_ tag m ne
  exact ⟨b,f.trans eq,hold.trans fr,atB,fun t ev => run t _ (step t ev)⟩

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
