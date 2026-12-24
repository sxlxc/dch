module

public import DCH.Merger.Machine.ScanPivotNativeOperands
import Mathlib.Tactic

/-! Finite orientation routine. Registers four and five retain the public guards, one and seven hold current and candidate handles. The strict column test precedes the strict upper turn test. -/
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

namespace Tangent

def products : Small :=
  .seq (diff 1 7 6 true) <| .seq (diff 7 4 8 false) <|
  .seq (assign (.arithmetic .mul 6 8 6)) <|
  .seq (diff 7 4 8 true) <| .seq (diff 1 7 2 false) (assign (.arithmetic .mul 8 2 8))

def stepLeft : Small := .seq (assign (.copy 7 1)) (assign (.clear 7))

def turn : Small :=
  .seq (pair 7 4 false) <| .branch (.less 3 2)
    (.seq products (.branch (.less 6 8) stepLeft .skip)) .skip

structure Frame (s t : Local) : Prop where
  heap : t.heap=s.heap
  preserved : ∀j : Fin 10,j∈[0,4,5,9] → t.reg j=s.reg j

theorem Frame.trans {s t z : Local} (fst : Frame s t) (snd : Frame t z) :
    Frame s z := ⟨snd.heap.trans fst.heap,fun _ hj => (snd.preserved _ hj).trans (fst.preserved _ hj)⟩

theorem Frame.size {s t : Local} (fr : Frame s t) :
    t.size=s.size := by simp [Store.size,fr.heap]

variable {a b v : Point}

theorem products_both
    (c : At s.heap (loc a) a) (q : At s.heap (loc v) v) (h : At s.heap (loc b) b)
    (left : s.reg 4=.ptr (loc a)) (cand : s.reg 7=.ptr (loc v)) (cur : s.reg 1=.ptr (loc b)) :
    ∃t,products.exec s=some t ∧ Frame s t ∧ t.reg 1=s.reg 1 ∧ t.reg 7=s.reg 7 ∧
      (Comparison.less 6 8).target t=some (decide (Scan.strictTurn a v b)) ∧
      (Comparison.less 8 6).target t=some (decide (Scan.strictTurn v a b)) := by
  let w := diffOut s b v 6 true
  let x := diffOut w v a 8 false
  let y := x.put 6 (.scalar ((b.2-v.2)*(v.1-a.1)))
  let z := diffOut y v a 8 true
  let r := diffOut z b v 2 false
  let t := r.put 8 (.scalar ((v.2-a.2)*(b.1-v.1)))
  have wx : (diff 7 4 8 false).exec w=some x :=
    diff_exec (s:=w) (i:=7) (j:=4) q c cand left (by decide) _ _
  have xy : (assign (.arithmetic .mul 6 8 6)).exec x=some y := rfl
  have yz : (diff 7 4 8 true).exec y=some z :=
    diff_exec (s:=y) (i:=7) (j:=4) q c cand left (by decide) _ _
  have zr : (diff 1 7 2 false).exec z=some r :=
    diff_exec (s:=z) (i:=1) (j:=7) h q cur cand (by decide) _ _
  have rt : (assign (.arithmetic .mul 8 2 8)).exec r=some t := rfl
  refine ⟨t,?_,⟨rfl,?_⟩,rfl,rfl,?_,?_⟩
  · have sw : (diff 1 7 6 true).exec s=some w := diff_exec h q cur cand (by decide) _ _
    simp only [products,Script.exec,sw,wx,xy,yz,zr,rt,Option.bind_some]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
  · change (do
      let .scalar x := Word.scalar ((b.2-v.2)*(v.1-a.1)) | none
      let .scalar y := Word.scalar ((v.2-a.2)*(b.1-v.1)) | none
      return decide (x<y))=_
    simp [Scan.strictTurn]
  · change (do
      let .scalar y := Word.scalar ((v.2-a.2)*(b.1-v.1)) | none
      let .scalar x := Word.scalar ((b.2-v.2)*(v.1-a.1)) | none
      return decide (y<x))=_
    have rev : ((v.2-a.2)*(b.1-v.1)<(b.2-v.2)*(v.1-a.1)) ↔ Scan.strictTurn v a b := by
      unfold Scan.strictTurn
      constructor <;> intro h <;> linarith
    simp [rev]

theorem products_exec
    (c : At s.heap (loc a) a) (q : At s.heap (loc v) v) (h : At s.heap (loc b) b)
    (left : s.reg 4=.ptr (loc a)) (cand : s.reg 7=.ptr (loc v)) (cur : s.reg 1=.ptr (loc b)) :
    ∃t,products.exec s=some t ∧ Frame s t ∧ t.reg 1=s.reg 1 ∧ t.reg 7=s.reg 7 ∧
      (Comparison.less 6 8).target t=some (decide (Scan.strictTurn a v b)) := by
  obtain ⟨t,go,f,before,next,yes,_⟩ := products_both c q h left cand cur
  exact ⟨t,go,f,before,next,yes⟩

theorem turn_exec
    (c : At s.heap (loc a) a) (q : At s.heap (loc v) v) (h : At s.heap (loc b) b)
    (left : s.reg 4=.ptr (loc a)) (cand : s.reg 7=.ptr (loc v)) (cur : s.reg 1=.ptr (loc b)) :
    ∃t,turn.exec s=some t ∧ Frame s t ∧
      t.reg 1=(if test b v a then .ptr (loc v) else .ptr (loc b)) ∧
      (t.reg 7=.nil ↔ test b v a) := by
  let m := pairOut s v a false
  have go : (pair 7 4 false).exec s=some m := pair_exec q c cand left (by decide) _
  have base : Frame s m := by
    refine ⟨rfl,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
  have check : (Comparison.less 3 2).target m=some (decide (a.1<v.1)) := rfl
  by_cases lo : a.1<v.1
  · obtain ⟨z,act,frame,before,next,tag⟩ := products_exec (s:=m) c q h left cand cur
    rw [decide_eq_true lo] at check
    by_cases valid : Scan.strictTurn a v b
    · rw [decide_eq_true valid] at tag
      refine ⟨(z.put 1 (z.reg 7)).put 7 .nil,?_,base.trans (frame.trans ⟨rfl,?_⟩),?_,?_⟩
      · simp only [turn,Script.exec,go,check,act,tag,Option.bind_some,↓reduceIte]
        rfl
      · intro j hj
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl|rfl|rfl|rfl <;> rfl
      · simp [Store.put,test,lo,valid,next,show m.reg 7=.ptr (loc v) from cand]
      · simp [Store.put,test,lo,valid]
    · rw [decide_eq_false valid] at tag
      refine ⟨z,?_,base.trans frame,?_,?_⟩
      · simp [turn,Script.exec,go,check,act,tag]
      · simp [test,lo,valid,before,show m.reg 1=.ptr (loc b) from cur]
      · simp [test,lo,valid,next,show m.reg 7=.ptr (loc v) from cand]
  · rw [decide_eq_false lo] at check
    refine ⟨m,?_,base,?_,?_⟩
    · simp [turn,Script.exec,go,check]
    · simp [test,lo,show m.reg 1=.ptr (loc b) from cur]
    · simp [test,lo,show m.reg 7=.ptr (loc v) from cand]

end Tangent

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
