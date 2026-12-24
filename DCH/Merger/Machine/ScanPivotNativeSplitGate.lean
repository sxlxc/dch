module

public import DCH.Merger.Machine.ScanPivotNativeDuoTotal
import Mathlib.Tactic

/-! Stop the capped search immediately on reaching the edited input. Inspect the actual side field of the current handle. -/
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

namespace Zig.Split
open March Trim
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def Ordered (J : Inputs) (d : Bool) (P : List Point) :=
  P.Pairwise fun a b => b∈J.side d → a∈J.side d

def Allows (I : Inputs) (d : Bool) (p : Point) (L : List Point) :=
  p∉L → ∀left right,I.visible=left++p::right →
    Ordered (I.replace d p L) d (I.report (I.replace d p L)++right.head?.toList)

def probe (d : Bool) : Small := load 1 (SharedHandle.side d) 3
def round (d : Bool) : Routine 10 9 :=
  .seq 0 ((probe d).code 0) (.branch (.equal 3 0) Trim.inspect Trim.endNow)
def search (d : Bool) : Routine 10 9 := .repeatWhile (.equal 2 0) 0 (round d)

def work (arc skipped : List Point) := 230+340*(arc.length+skipped.length)
def charged (J : Inputs) (d : Bool) (P : List Point) :=
  P.filter (fun z => decide (z∈J.side d))

def Answer (d : Bool) (s : Local) (h : Storage) (loc : Point → ℕ) (J : Inputs) (arc : List Point)
    (y : Point) (skipped : List Point) : Prop :=
  ∃t,(search d).Runs s t (work arc skipped) s.size ∧ Wired h t.heap J loc (arc++[y]) ∧
    Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head?

theorem probe_runs (d : Bool) (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right g P Q y) (arg : Zig.Args s loc left P y) :
    ∃t,(probe d).exec s=some t ∧ t.heap=s.heap ∧ Stayed s t ∧ Zig.Args t loc left P y ∧
      (Comparison.equal 3 0).target t=some (decide (d=g)) := by
  obtain ⟨val,read,owner⟩ := Mark.members st y site.visible d
  let m := s.put 3 val
  have ev : (probe d).exec s=some m := load_exec arg.cur (heap ▸ read)
  refine ⟨m,ev,rfl,⟨rfl,rfl,rfl⟩,⟨arg.zero,arg.cur,arg.cand,arg.base⟩,?_⟩
  by_cases same : d=g
  · have none_ : val=.nil := by
      by_contra ne
      exact distinct site.dis (show y∈J.side g from same ▸ owner.mp ne) site.own_y rfl
    simp [Comparison.target,m,Store.put,arg.zero,same,none_]
  · have opp : d=(!g) := by cases d <;> cases g <;> first |rfl|contradiction
    have ne : val≠.nil := owner.mpr (opp ▸ site.own_y)
    simp [Comparison.target,m,Store.put,arg.zero,same,ne]

theorem ordinary (site : Slice J left arc right d P Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (arg : Zig.Args s loc left P y) :
    ∃u,u.heap=s.heap ∧ Stayed s u ∧ Zig.Args u loc left P y ∧
      ∀t k,Trim.inspect.Runs u t k u.size → (round d).Runs s t (k+6) s.size := by
  obtain ⟨u,ev,same,keep,args,test⟩ := probe_runs d st heap site arg
  rw [decide_eq_true rfl] at test
  refine ⟨u,same,keep,args,?_⟩
  intro t k run
  have first := ((probe d).sound 0 ev)
  have cap : (probe d).cost≤4 := by cases d <;> decide
  have go := Routine.branch_runs (Q:=Trim.endNow) test run
  exact (Routine.seq_runs 0 first.1 go).mono (by omega) (by simp [first.2])

theorem halt
    (heap : s.heap=w.heap)
    (arg : Zig.Args s loc left P y) (start_ : s.reg 2=.nil)
    (go : (round d).Runs s t (220+76*arc.length) s.size)
    (wire : Wired w.heap t.heap J loc (arc++[y])) (keep : Stayed s t)
    (cur : t.reg 1=Publish.encode loc (arc++[y]).head?) (stop : t.reg 2≠.nil) :
    Answer d s w.heap loc J arc y skipped := by
  have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,arg.zero]
  have end_ : (Comparison.equal 2 0).target t=some false := by simp [Comparison.target,keep.nil_,arg.zero,stop]
  have size : t.size=s.size := congrArg Finset.card (wire.keys.trans (congrArg _ heap.symm))
  have run := Routine.while_step (reg:=0) enter go (Routine.while_done end_)
  rw [size] at run
  refine ⟨t,run.mono ?_ (by simp),wire,keep,cur⟩
  unfold work
  omega

end Zig.Split

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
