module

public import DCH.Merger.Machine.ScanPivotNativeMarchTrial
import Mathlib.Tactic

/-! Read the physical source predecessor and advance the opposing cursor precisely when it wins the bridge comparison. -/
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

namespace March
variable {x y z q : Point} {edge prior : Option Point} {P mid seen : List Point} {t : Local}

def oppose : Small := .branch (.equal 7 0) no duel

theorem oppose_exec (pair : Pair s loc x y) (cand : s.reg 7=Publish.encode loc prior)
    (valid : ∀q∈prior,Tangent.At s.heap (loc q) q) :
    Tests oppose s (Move x y prior) := by
  have cmp : (Comparison.equal 7 0).target s=some (decide (prior=none)) := by
    rw [Comparison.target,cand,pair.nil_]
    cases prior <;> simp [Publish.encode]
  refine check_if cmp (fun empty => (reject pair.right).weaken (by simp [Move,empty])) ?_
  intro pos
  obtain ⟨z,rfl⟩ := Option.ne_none_iff_exists'.mp pos
  have args : Args s loc x z y := ⟨pair.a,valid z rfl,pair.b,pair.left,cand,pair.right⟩
  exact (duel_exec args pair.nil_).weaken (by simp [Move])

def choose : Small := .seq oppose
  (.branch (.equal 2 0) (assign (.copy 7 1)) (assign (.copy 1 1)))

def inspectPrev : Routine 10 9 := .seq 0 (narrow report (ownPrevious.code 5)) (choose.code 0)
def inspectCost := ownPrevious.cost+1+choose.cost

theorem inspect_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (pair : Pair s loc x y) (mem : y∈J.visible) (prev : Selected J y prior) :
    ∃t,inspectPrev.Runs s t inspectCost s.size ∧ Tangent.Frame s t ∧
      (t.reg 2=.nil ↔ Move x y prior) ∧
      (Move x y prior → t.reg 1=Publish.encode loc prior) := by
  obtain ⟨src⟩ : Nonempty (SourcePred s.heap J loc y) := heap ▸ PaperReplace.staged_source st mem
  let v := (widen s).put 32 (Publish.encode loc prior)
  let u := select report v
  have read : ownPrevious.exec (widen s)=some v := by
    have run := ownPrevious_exec (s:=widen s) (I:=J) (loc:=loc) (p:=y) src pair.right pair.nil_
    rwa [Publish.previous_unique upperVertex_x_injective src.geom prev] at run
  have start : (narrow report (ownPrevious.code 5)).Runs s u ownPrevious.cost s.size := by
    have first := runs report _ Tangent.read_ports (ownPrevious.sound 5 read).1
    rwa [select_widen] at first
  have before : Tangent.Frame s u := by
    refine ⟨rfl,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
  have valid : ∀q∈prior,Tangent.At u.heap (loc q) q := by
    intro q hq
    rw [show prior=some q from hq] at prev
    change Tangent.At s.heap _ _
    rw [heap]
    exact Tangent.fields st (Tangent.side_subset J _ (upperVertices_subset _ prev.1))
  obtain ⟨b,go,f,flag⟩ := oppose_exec (s:=u)
    ⟨pair.nil_,pair.left,pair.right,pair.a,pair.b⟩ rfl valid
  let t := b.put 1 (if Move x y prior then b.reg 7 else b.reg 1)
  have nil_ : b.reg 0=.nil := (f.preserved 0 (by decide)).trans pair.nil_
  have decide_ : choose.exec u=some t := by
    by_cases move : Move x y prior <;>
      simp [choose,Script.exec,go,Comparison.target,nil_,flag,t,move,assign,Atom.exec,Assignment.eval]
  have act := Routine.seq_runs 0 start (choose.sound 0 decide_).1
  refine ⟨t,act.mono le_rfl (max_self _).le,before.trans (f.toFrame.trans ⟨rfl,?_⟩),flag,?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
  · intro move
    simp only [t,Store.put,move,ite_true,Function.update_self]
    exact f.cand

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
