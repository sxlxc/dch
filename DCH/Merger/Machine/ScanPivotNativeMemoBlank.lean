module

public import DCH.Merger.Machine.ScanPivotNativeMemoBudget
import Mathlib.Tactic

/-! A linear initialization walk clears each source shell's handle cache and preserves all live addresses, point data and public links. Both source lists may initially be empty. -/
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

def clearOne : Small := .branch (.equal 2 3) (assign (.copy 9 5))
  (.seq (load 2 2 4) (.seq (.atom (.write 4 7 3)) (load 2 1 2)))
def clearList : Routine 10 9 := .repeatWhile (.equal 3 5) 0 (clearOne.code 0)

structure Washed (h k : Storage) (I : Inputs) (loc : Point → ℕ) (xs : List Cell) : Prop where
  writes : Writes h k I loc
  kept : ∀i,FingerTree.Code.read h i 7=some .nil → FingerTree.Code.read k i 7=some .nil
  cleared : ∀q∈xs,FingerTree.Code.read k (loc q.point) 7=some .nil

theorem clear_step {x : Cell} (ref : FingerTree.Code.read s.heap x.addr 2=some (.ptr (loc x.point)))
    (next_ : FingerTree.Code.read s.heap x.addr 1=some (head xs))
    (live : loc x.point∈s.heap.keys) (cur : s.reg 2=.ptr x.addr) (nil_ : s.reg 3=.nil) :
    ∃t,clearOne.exec s=some t ∧ t.heap=setField s.heap (loc x.point) 7 .nil ∧
      t.reg 2=head xs ∧ ∀j : Fin 10,j∈[0,3,5,9] → t.reg j=s.reg j := by
  let b := s.put 4 (.ptr (loc x.point))
  let c : Local := {b with heap:=setField s.heap (loc x.point) 7 .nil}
  have test : (Comparison.equal 2 3).target s=some false := by simp [Comparison.target,cur,nil_]
  have a : (load 2 2 4).exec s=some b := load_exec cur ref
  have go : (.atom (.write 4 7 3) : Small).exec b=some c := by
    have zero : b.reg 3=.nil := nil_
    simpa only [zero,c,show b.heap=s.heap from rfl] using store (s:=b) (r:=4) (j:=3) (i:=loc x.point) rfl live
  have step : (load 2 1 2).exec c=some (c.put 2 (head xs)) := load_exec (s:=c) cur (by
    change FingerTree.Code.read (setField s.heap _ _ _) _ _=_
    simp [set_read live,next_])
  refine ⟨c.put 2 (head xs),?_,rfl,rfl,?_⟩
  · simp only [Script.exec] at go
    simp only [clearOne,Script.exec,test,Bool.false_eq_true,↓reduceIte,a,Option.bind_some,go,step]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl

theorem clear_runs (pts : ∀q∈xs,q.point∈I.points)
    (ref : ∀q∈xs,FingerTree.Code.read s.heap q.addr 2=some (.ptr (loc q.point)))
    (live : ∀q∈xs,loc q.point∈s.heap.keys) (links : Links s.heap 1 (xs.map Cell.addr) .nil)
    (cur : s.reg 2=head xs) (nil_ : s.reg 3=.nil) (init : s.reg 5=.nil) (root : s.reg 9=.ptr dir) :
    ∃t,clearList.Runs s t (10*(1+xs.length)) s.size ∧ Washed s.heap t.heap I loc xs ∧
      t.reg 0=s.reg 0 ∧ t.reg 9=s.reg 9 := by
  induction xs generalizing s with
  | nil =>
    let t := s.put 5 (s.reg 9)
    have go : clearOne.exec s=some t := by
      have check : (Comparison.equal 2 3).target s=some true := by simp [Comparison.target,cur,head,nil_]
      rw [clearOne,Script.exec,check];rfl
    have enter : (Comparison.equal 3 5).target s=some true := by simp [Comparison.target,nil_,init]
    have done_ : (Comparison.equal 3 5).target t=some false := by simp [Comparison.target,t,Store.put,root,nil_]
    have full := Routine.while_step (reg:=0) enter (clearOne.sound 0 go).1 (Routine.while_done done_)
    exact ⟨t,full.mono (by decide +kernel) (by simp [show t.size=s.size from rfl]),
      ⟨Writes.refl _,fun _ => id,by simp⟩,rfl,rfl⟩
  | cons x xs ih =>
    have live_ := live _ List.mem_cons_self
    have here := pts _ List.mem_cons_self
    have next_ : FingerTree.Code.read s.heap x.addr 1=some (head xs) := by cases xs <;> exact links.1
    obtain ⟨b,go,eq,pos,reg⟩ := clear_step (ref _ List.mem_cons_self) next_ live_ cur nil_
    have frame : Writes s.heap b.heap I loc := by rw [eq];exact Writes.field live_ here
    have links' : Links b.heap 1 (xs.map Cell.addr) .nil :=
      links.2.copy (fun _ _ => frame.frame _ _ (by decide))
    obtain ⟨t,rest,washed,front,tail⟩ := ih (s:=b) (fun _ h => pts _ (.tail _ h))
      (fun _ h => (frame.frame _ _ (by decide)).trans (ref _ (.tail _ h)))
      (fun _ h => frame.size ▸ live _ (.tail _ h)) links' pos
      ((reg _ (by decide)).trans nil_) ((reg _ (by decide)).trans init) ((reg _ (by decide)).trans root)
    have enter : (Comparison.equal 3 5).target s=some true := by simp [Comparison.target,nil_,init]
    have full := Routine.while_step (reg:=0) enter (clearOne.sound 0 go).1 rest
    have size : b.size=s.size := congrArg Finset.card frame.size
    refine ⟨t,full.mono ?_ (by simp [size]),⟨frame.trans washed.writes,?_,?_⟩,front.trans (reg _ (by decide)),
      tail.trans (reg _ (by decide))⟩
    · have cost : clearOne.cost+2≤10 := by decide +kernel
      rw [List.length_cons];omega
    · intro i read_
      apply washed.kept
      simp [eq,set_read live_,read_]
    · intro q hq
      rcases List.mem_cons.mp hq with rfl|old
      · apply washed.kept;simp [eq,set_read live_]
      · exact washed.cleared _ old

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
