module

public import DCH.Merger.Machine.ScanPivotNativeBypassChord
import Mathlib.Tactic

/-! One forward turn, following the mixed handle and its source successor. Registers 0, 1 and 9 are restored without copying any rows. -/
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

namespace Zig.Bypass
open March Memo Trim Region Glide Turn Phase
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

def enter : Small := .seq stage (.seq (load 5 5 7) pack)
def sample (g : Bool) : Small :=
  .branch (.equal 4 0) (assign (.clear 2)) (Glide.tick g)
def observe (d : Bool) : Small :=
  .seq enter (.seq (sample (!d)) Glide.restore)

theorem enter_exec (arg : s.reg 0=.ptr (loc p)) (next_ : s.reg 4=.ptr (loc y))
    (link : FingerTree.Code.read s.heap (loc p) 5=some (Publish.encode loc edge)) :
    ∃t,enter.exec s=some t ∧ t.heap=s.heap ∧ t.reg 9=s.reg 1 ∧
      Glide.State t loc p y edge := by
  let a := (s.put 5 (s.reg 0)).put 0 .nil
  let b := a.put 7 (Publish.encode loc edge)
  let c := ((b.put 9 (b.reg 1)).put 1 (b.reg 4)).put 4 (b.reg 7)
  have ev : stage.exec s=some a := rfl
  have go : (load 5 5 7).exec a=some b := load_exec (i:=loc p) arg link
  have put : pack.exec b=some c := rfl
  exact ⟨c,by simp [enter,Script.exec,ev,go,put],rfl,rfl,rfl,next_,rfl,arg⟩

theorem sample_exec (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (hp : p∈I.side d) (dis : exclusive I) (cut : I.visible=left++p::right)
    (at_ : y∈right.head?) (side : y∈I.side d)
    (arg : Glide.State s loc p y (BridgeCode.mixed I left.getLast? p)) :
    ∃t,(sample (!d)).exec s=some t ∧ t.heap=s.heap ∧ Stayed s t ∧
      (t.reg 2=.nil ↔ ¬Chord I d p left right) := by
  have eq : Chord I d p left right ↔
      ∃x∈BridgeCode.mixed I left.getLast? p,Ceiling (I.side (!d)) y (some x) := by
    refine ⟨?_,fun h => ⟨_,at_,side,h⟩⟩
    rintro ⟨z,hz,_,h⟩
    obtain rfl : y=z := Option.some.inj ((show right.head?=some y from at_).symm.trans hz)
    exact h
  have tip := arg.tip
  cases id : BridgeCode.mixed I left.getLast? p with
  | none =>
    have test : (Comparison.equal 4 0).target s=some true := by
      simp [Comparison.target,tip,id,Publish.encode,arg.zero]
    refine ⟨s.put 2 .nil,?_,rfl,⟨rfl,rfl,rfl⟩,?_⟩
    · simp only [sample,Script.exec,test];rfl
    · simp [eq,id,Store.put]
  | some x =>
    obtain ⟨mx,cap⟩ := Anchor.contact dis hp cut (show x∈_ from id)
    obtain ⟨P,Q,source⟩ := List.append_of_mem mx
    have test : (Comparison.equal 4 0).target s=some false := by
      simp [Comparison.target,tip,id,Publish.encode,arg.zero]
    obtain ⟨vy,lt⟩ := advance_guard cut at_
    have low := (move_lower mx cap (by simp [cut]) vy lt).1
    obtain ⟨t,ev,same,stay,_,flag,_⟩ :=
      Glide.probe_step st heap vy source arg.zero arg.cur (by rw [tip,id];rfl)
    refine ⟨t,by simp [sample,Script.exec,test,ev],same,stay,?_⟩
    rw [flag,eq,id]
    simp [←test_iff vy low source st.legal]

theorem observe_exec (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (hp : p∈I.side d) (dis : exclusive I) (cut : I.visible=left++p::right)
    (at_ : y∈right.head?) (side : y∈I.side d)
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir) (next_ : s.reg 4=.ptr (loc y))
    (link : FingerTree.Code.read s.heap (loc p) 5=some (Publish.encode loc (BridgeCode.mixed I left.getLast? p))) :
    ∃t,(observe d).exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧
      t.reg 9=s.reg 9 ∧ (t.reg 2=.nil ↔ ¬Chord I d p left right) := by
  obtain ⟨a,go,eq,saved,pos⟩ := enter_exec arg next_ link
  obtain ⟨b,run,same,stay,flag⟩ := sample_exec st (eq.trans heap) hp dis cut at_ side pos
  have pivot_ := stay.base.trans pos.base
  have dir_ : FingerTree.Code.read b.heap (loc p) 8=some (.ptr dir) := by
    rw [same,eq,heap];exact (st.refs p (st.mem_visible (by simp [cut]))).2.2.1
  let e := (b.put 0 (b.reg 5)).put 1 (b.reg 9)
  let t := e.put 9 (.ptr dir)
  have last : (load 0 8 9).exec e=some t := load_exec (i:=loc p) pivot_ dir_
  have start_ : (ops [.assignment (.copy 5 0),.assignment (.copy 9 1)]).exec b=some e := rfl
  have end_ : Glide.restore.exec b=some t := by simp only [Glide.restore,Script.exec,start_,Option.bind_some,last]
  exact ⟨t,by simp [observe,Script.exec,go,run,end_],same.trans eq,pivot_.trans arg.symm,
    stay.far_.trans saved,root.symm,flag⟩

end Zig.Bypass

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
