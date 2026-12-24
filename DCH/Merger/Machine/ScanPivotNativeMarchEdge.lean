module

public import DCH.Merger.Machine.ScanPivotNativeMarchPick
import Mathlib.Tactic

/-! Read the far endpoint from the old right guard. Without a right guard, compute the lexicographically rightmost source endpoint directly from the two headers. -/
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

def far (J : Inputs) (right : List Point) : Option Point :=
  match right with
  | [] => J.visible.getLast?
  | y::_ => some y

def toRim : Small := .seq (save 8)
  (.seq (assign (.copy 1 5)) (.seq openEnd
    (.seq (pop 5 8) (ops [.assignment (.copy 1 7),.assignment (.copy 5 1),.assignment (.clear 5)]))))

def chooseEdge : Small := .branch (.equal 5 0) toRim (assign (.copy 5 7))

structure KeptEdge (s t : Local) (loc : Point → ℕ) (edge : Option Point) : Prop
    extends Tangent.Frame s t where
  lo : t.reg 1=s.reg 1
  hi : t.reg 8=s.reg 8
  far_ : t.reg 7=Publish.encode loc edge

theorem rim_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (scratch : Scratch w.heap i dir) (first : s.reg 1=.ptr i)
    (nil_ : s.reg 0=.nil) (empty : s.reg 5=.nil) (root : s.reg 9=.ptr dir) :
    ∃t,toRim.exec s=some t ∧ KeptEdge s t loc J.visible.getLast? := by
  let v : Local := {s with heap:=setField w.heap i 5 (s.reg 8)}
  let m := v.put 5 (v.reg 1)
  have save_ : (save 8).exec s=some v := save_exec scratch heap first 8
  have copy : (assign (.copy 1 5)).exec v=some m := rfl
  obtain ⟨u,ev,out,f⟩ := open_exec (s:=m) (scratch.retarget (value:=s.reg 8) st) rfl root nil_
  have preserved : u.reg 9=m.reg 9 := by
    obtain ⟨_,_,trace⟩ := (openEnd.sound 0 ev).1
    exact trace_reg (M:=(openEnd.code 0).machine) 9 trace (by decide +kernel)
  let n : Local := {u.put 8 (s.reg 8) with heap:=w.heap}
  have pop_ : (pop 5 8).exec u=some n :=
    pop_exec scratch f.heap (f.hi.trans first) (f.blank.trans nil_) (by decide) (by decide)
  let t := ((n.put 7 (n.reg 1)).put 1 (n.reg 5)).put 5 .nil
  refine ⟨t,?_,⟨heap.symm,?_⟩,f.hi,rfl,out⟩
  · simp only [toRim,Script.exec,save_,Option.bind_some,copy,ev,pop_]
    rfl
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact f.blank
    · exact f.lo
    · exact empty.symm
    · exact preserved

theorem edge_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (scratch : Scratch w.heap i dir) (first : s.reg 1=.ptr i)
    (nil_ : s.reg 0=.nil) (hi : s.reg 5=Publish.encode loc right.head?)
    (root : s.reg 9=.ptr dir) :
    ∃t,chooseEdge.exec s=some t ∧ KeptEdge s t loc (far J right) := by
  cases right with
  | nil =>
    obtain ⟨t,ev,f⟩ := rim_exec st heap scratch first nil_ hi root
    exact ⟨t,by simp [chooseEdge,Script.exec,Comparison.target,hi,nil_,Publish.encode,ev],f⟩
  | cons q qs =>
    refine ⟨s.put 7 (s.reg 5),?_,⟨rfl,?_⟩,rfl,rfl,hi⟩
    · simp [chooseEdge,Script.exec,Comparison.target,hi,nil_,Publish.encode,assign,Atom.exec,Assignment.eval]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> rfl

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
