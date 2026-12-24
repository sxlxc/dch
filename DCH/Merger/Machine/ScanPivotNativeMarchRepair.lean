module

public import DCH.Merger.Machine.ScanPivotNativeMarchWindow
import Mathlib.Tactic

/-! End-to-end bridge repair on the original staged merger. The routine branches on actual payload fields and charges packet and source retreats separately. -/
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

def branch (d : Bool) : Routine 10 9 := .branch (.equal 2 0) (Clip.resolve (pick d)) Tangent.code
def repair (d : Bool) : Routine 10 9 := .seq 0 ((boot d).code 0) (branch d)

theorem branch_runs (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (snap : Snapshot D h w dir l r first_ second_ I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (src : ∀q∈L,q∈(target_).side d) (ok : Allowed I target_ p L)
    (prepared : Prepared ⟨w.regs,w.heap⟩ s loc target_ L left right d)
    (first : Publish.encode loc L.head?=.ptr i) (scratch : Scratch w.heap i dir) :
    ∃n : Memory,(branch d).Runs s ⟨n.regs,n.heap⟩
      (203+250*L.length+326*(fresh_).length) s.size ∧ Repaired ⟨s.reg,s.heap⟩ n target_ loc := by
  have here := Clip.move_snapshot snap prepared.toFrame
  have zero : s.reg 0=.nil := here.nil_
  rcases route prepared snap.now src dis (ok _ _ snap.old) with ⟨sw,mixed⟩|⟨stay,same⟩
  · obtain ⟨mid,arc,y,tail,rest,report,sub,one,edge,cut,cap,across,group⟩ := mixed
    obtain ⟨t,win,picked⟩ := pick_runs (s:=s) snap.staged prepared.heap dis cut (d:=d)
      (pre:=pre) (xs:=xs) (post:=post) (by cases d <;> rfl) update.inserts (Clip.facts update)
      src sub across group scratch first zero (prepared.lo.trans first) here.lo
      (by rw [prepared.edge,edge];rfl) prepared.hi here.staged.roots.current
    have lead : ∀q∈mid,q∈(target_).side d := fun q hq => src q (sub hq)
    obtain ⟨n,go,out⟩ := Clip.repair_with (chooser:=pick d) (cost:=30+250*L.length+250*tail.length)
      here legal missing dis report ⟨t,win,picked⟩ lead one
    have test : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,zero,sw]
    have act := Routine.branch_runs (P:=Clip.resolve (pick d)) (Q:=Tangent.code) test go
    refine ⟨n,act.mono ?_ (by simp [Store.size]),out⟩
    rw [report,List.length_append]
    omega
  · obtain ⟨n,go,out⟩ := Tangent.repair here legal missing dis same
    have test : (Comparison.equal 2 0).target s=some false := by simp [Comparison.target,zero,stay]
    have act := Routine.branch_runs (P:=Clip.resolve (pick d)) (Q:=Tangent.code) test go
    exact ⟨n,act.mono (by omega) (by simp [Store.size]),out⟩

theorem choose_runs (update : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (snap : Snapshot D h w dir l r first_ second_ I d p L left right loc)
    (old : I.Legal) (legal : LegalReplace I d p L) (gone : p∉L)
    (missing : p∉(target_).points) (dis : exclusive target_) (ne : L≠[]) (ok : Allowed I target_ p L) :
    ∃n : Memory,(repair d).Runs ⟨w.regs,w.heap⟩ ⟨n.regs,n.heap⟩
      (280+250*L.length+326*(fresh_).length) w.heap.keys.card ∧ Repaired w n target_ loc := by
  obtain ⟨s,ev,prepared,i,first,space⟩ := boot_exec update snap old legal gone ne
  have src := fun q (h : q∈L) => Tie.inserted old legal gone h
  obtain ⟨n,go,out⟩ := branch_runs update snap legal missing dis src ok prepared first space
  have act := Routine.seq_runs 0 ((boot d).sound 0 ev).1 go
  have heap : s.heap=w.heap := prepared.heap
  rw [prepared.size] at act
  refine ⟨n,act.mono ?_ (by simp [Store.size]),out.size.trans (congrArg _ heap),
    (fun j hj => (out.guards j hj).trans (prepared.preserved j hj)),?_,out.installed⟩
  · have bound : (boot d).cost≤76 := by cases d <;> decide +kernel
    omega
  · intro i f safe
    exact (out.frame i f safe).trans (congrArg (fun h => FingerTree.Code.read h i f) heap)

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
