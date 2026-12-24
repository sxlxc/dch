module

public import DCH.Merger.Machine.ScanPivotNativeTrimFence
import Mathlib.Tactic

/-! Either stopping condition finishes the visible suffix with the same bounded tangent walk. Neither branch crosses the left bypass. -/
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

namespace Zig.Trim
open March
variable {x y z q : Point} {edge barrier : Option Point} {P Q seen skipped U V : List Point} {t : Local}

def work (arc skipped : List Point) := 220+320*(arc.length+skipped.length)
def Answer (s : Local) (h : Storage) (loc : Point → ℕ) (J : Inputs) (arc : List Point)
    (y : Point) (skipped : List Point) : Prop :=
  ∃t,search.Runs s t (work arc skipped) s.size ∧ Wired h t.heap J loc (arc++[y]) ∧
    Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head?

theorem finish (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right d P Q y)
    (closed : P.getLast?=barrier ∨ ¬openLeft left.getLast? P)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y) (start_ : s.reg 2=.nil)
    (guard_ : Stop J arc P Q barrier) (m : Marker w.heap dir loc barrier) :
    Answer s w.heap loc J arc y skipped := by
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
      obtain ⟨u,act,f,flag⟩ := gate_exec site st (same.trans heap) atA
      have cmp : (Comparison.equal 2 0).target u=some false := by
        simp [Comparison.target,(atA.keep f).zero,flag,stop]
      obtain ⟨t,go,wire,g,cur,halt⟩ := close_runs st (f.heap.trans (same.trans heap)) site stop blank (atA.keep f)
      have run := Routine.branch_runs (P:=round.code 0) (Q:=close) cmp go
      have result := Routine.branch_runs (P:=endNow) (Q:=Zig.body) no
        (Routine.seq_runs 0 (gate.sound 0 act).1 run)
      rw [f.size] at result
      refine ⟨t,result.mono ?_ (by simp),wire,(stayed f.toFrame).trans g,cur,halt⟩
      have bound : gate.cost≤40 := by decide
      omega
  obtain ⟨t,go,wire,g,cur,halt⟩ := branch
  have keep := fr.trans g
  have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,arg.zero]
  have end_ : (Comparison.equal 2 0).target t=some false := by simp [Comparison.target,keep.nil_,arg.zero,halt]
  have size : t.size=s.size := congrArg Finset.card (wire.keys.trans (congrArg _ heap.symm))
  have run := Routine.while_step (reg:=0) enter (Routine.seq_runs 0 init.1 go) (Routine.while_done end_)
  rw [init.2,size] at run
  refine ⟨t,run.mono ?_ (by simp),wire,keep,cur⟩
  have bound : readMarker.cost≤6 := by decide
  unfold work
  omega

end Zig.Trim

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
