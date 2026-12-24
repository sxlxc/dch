module

public import DCH.Merger.Machine.ScanPivotNativeMarchScratch
import Mathlib.Tactic

/-! Bracket the mixed bridge walk by a save and an inverse load. Only the winner register is used by the following publication routine. -/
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

variable {value : Word}

def setup : Small := .seq (save 5) (ops [.assignment (.copy 1 9),.assignment (.copy 7 1),
  .assignment (.copy 4 5),.assignment (.copy 8 4),.assignment (.clear 2)])
def back : Small := .seq (ops [.assignment (.copy 4 8),.assignment (.copy 5 4)])
  (.seq (pop 9 5) (load 9 8 9))

def pick (d : Bool) : Routine 10 9 :=
  .seq 0 (setup.code 0) (.seq 0 (sweep d) (back.code 0))

theorem back_exec (a : Scratch h i dir)
    (heap : s.heap=setField h i 5 value) (nil_ : s.reg 0=.nil)
    (first : s.reg 9=.ptr i) :
    ∃t,back.exec s=some t ∧ t.heap=h ∧ t.reg 0=s.reg 0 ∧ t.reg 4=s.reg 5 ∧
      t.reg 5=value ∧ t.reg 8=s.reg 4 ∧ t.reg 9=.ptr dir := by
  let m := (s.put 8 (s.reg 4)).put 4 (s.reg 5)
  let n : Local := {m.put 5 value with heap:=h}
  have save_ : (ops [.assignment (.copy 4 8),.assignment (.copy 5 4)] : Small).exec s=some m := rfl
  have pop_ : (pop 9 5).exec m=some n := pop_exec (s:=m) a heap first nil_ (by decide) (by decide)
  have load_ : (load 9 8 9).exec n=some (n.put 9 (.ptr dir)) := load_exec first a.root
  exact ⟨n.put 9 (.ptr dir),by simp only [back,Script.exec,save_,Option.bind_some,pop_,load_],rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem pick_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (dis : exclusive J) (cut : J.visible=left++mid++arc++y::right)
    (shape : cells d A B=pre++xs++post) (points : xs.map Cell.point=L)
    (facts : Clip.PacketFacts h J d loc L) (src : ∀q∈L,q∈J.side d) (sub : mid⊆L)
    (across : y∈J.side (!d)) (same : ∀q∈arc,q∈J.side (!d))
    (scratch : Scratch w.heap i dir) (at_ : Publish.encode loc L.head?=.ptr i)
    (nil_ : s.reg 0=.nil) (first : s.reg 1=.ptr i) (base : s.reg 4=Publish.encode loc left.getLast?)
    (cur : s.reg 7=.ptr (loc y)) (last : s.reg 8=Publish.encode loc L.getLast?)
    (root : s.reg 9=.ptr dir) :
    ∃t,(pick d).Runs s t (30+250*L.length+250*arc.length) s.size ∧ Clip.Picked s t loc left mid := by
  let v : Local := {s with heap:=setField w.heap i 5 (s.reg 5)}
  let m := ((((v.put 9 (v.reg 1)).put 1 (v.reg 7)).put 5 (v.reg 4)).put 4 (v.reg 8)).put 2 .nil
  have ne : L≠[] := by rintro rfl; contradiction
  have entry : Entry m loc L left.getLast? L y := by
    refine ⟨nil_,base,first.trans at_.symm,cur,?_,by simp [m,Store.put,ne]⟩
    simp [m,v,Store.put,tip,ne,last]
  have stay := scratch.retarget (value:=s.reg 5) st
  have spine := packet_spine stay shape points facts
  obtain ⟨u,go,f,winner⟩ := find_runs stay rfl dis cut spine src facts.increasing sub across same entry
  have save_ : setup.exec s=some m := by
    have ev : (save 5).exec s=some v := save_exec scratch heap first 5
    rw [setup,Script.exec,ev]
    rfl
  obtain ⟨t,recover,h',zero,low,high,won,head_⟩ := back_exec (s:=u) (value:=s.reg 5) scratch f.heap
    (f.nil_.trans nil_) (f.first.trans first)
  have start := setup.sound 0 save_
  have end_ := (back.sound 0 recover).1
  have res := Routine.seq_runs 0 start.1 (Routine.seq_runs 0 go end_)
  rw [f.size,start.2] at res
  refine ⟨t,res.mono ?_ (by simp),⟨h'.trans heap.symm,?_⟩,won.trans winner⟩
  · have cap : setup.cost+1+(2+1+back.cost)≤30 := by decide +kernel
    omega
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact zero.trans f.nil_
    · exact low.trans f.base
    · exact high
    · exact head_.trans root.symm

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
