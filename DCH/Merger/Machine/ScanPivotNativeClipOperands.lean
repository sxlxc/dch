module

public import DCH.Merger.Machine.ScanPivotNativeClipGeometry
import Mathlib.Tactic

/-! Select between a candidate handle and a running best handle. The x comparisons reject candidates on the wrong side of either endpoint. A strict turn uses the same four differences and two products as the bridge walk. -/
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

namespace Clip
open Tangent
variable {b q : Point} {edge : Option Point}

def keep : Small := assign (.copy 7 4)
def below : Small :=
  .seq (pair 7 4 false) <| .branch (.less 3 2)
    (.seq products (.branch (.less 6 8) keep .skip)) .skip
def inspect : Small :=
  .seq (pair 7 1 false) <| .branch (.less 2 3)
    (.branch (.equal 4 0) keep below) .skip

structure Held (s t : Local) : Prop where
  heap : t.heap=s.heap
  cur : t.reg 1=s.reg 1
  cand : t.reg 7=s.reg 7
  nil_ : t.reg 0=s.reg 0
  last : t.reg 5=s.reg 5
  edge : t.reg 9=s.reg 9

theorem Held.trans {s t u : Local} (a : Held s t) (b : Held t u) : Held s u :=
  ⟨b.heap.trans a.heap,b.cur.trans a.cur,b.cand.trans a.cand,b.nil_.trans a.nil_,b.last.trans a.last,b.edge.trans a.edge⟩

theorem below_exec {x : Point}
    (c : Tangent.At s.heap (loc x) x) (v : Tangent.At s.heap (loc q) q) (u : Tangent.At s.heap (loc b) b)
    (low : s.reg 4=.ptr (loc x)) (candidate : s.reg 7=.ptr (loc q)) (guard_ : s.reg 1=.ptr (loc b)) :
    ∃t,below.exec s=some t ∧ Held s t ∧
      t.reg 4=(if Tangent.test b q x then .ptr (loc q) else .ptr (loc x)) := by
  let m := pairOut s q x false
  have go : (pair 7 4 false).exec s=some m := pair_exec v c candidate low (by decide) _
  have base : Held s m := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have check : (Comparison.less 3 2).target m=some (decide (x.1<q.1)) := rfl
  by_cases lt : x.1<q.1
  · obtain ⟨z,act,frame,before,next,tag⟩ := products_exec (s:=m) c v u low candidate guard_
    rw [decide_eq_true lt] at check
    have hold : Held s z := base.trans ⟨frame.heap,before,next,frame.preserved 0 (by decide),
      frame.preserved 5 (by decide),frame.preserved 9 (by decide)⟩
    by_cases valid : Scan.strictTurn x q b
    · rw [decide_eq_true valid] at tag
      refine ⟨z.put 4 (z.reg 7),?_,hold.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
      · simp [below,Script.exec,go,check,act,tag,keep,assign,Atom.exec,Assignment.eval]
      · simp [Store.put,Tangent.test,lt,valid,hold.cand,candidate]
    · rw [decide_eq_false valid] at tag
      refine ⟨z,?_,hold,?_⟩
      · simp [below,Script.exec,go,check,act,tag]
      · simp [Tangent.test,lt,valid,frame.preserved 4 (by decide),show m.reg 4=.ptr (loc x) from low]
  · rw [decide_eq_false lt] at check
    refine ⟨m,?_,base,?_⟩
    · simp [below,Script.exec,go,check]
    · simp [Tangent.test,lt,show m.reg 4=.ptr (loc x) from low]

theorem inspect_exec
    (fixed : ∀x∈edge,Tangent.At s.heap (loc x) x) (v : Tangent.At s.heap (loc q) q) (u : Tangent.At s.heap (loc b) b)
    (low : s.reg 4=Publish.encode loc edge) (candidate : s.reg 7=.ptr (loc q))
    (guard_ : s.reg 1=.ptr (loc b)) (nil_ : s.reg 0=.nil) :
    ∃t,inspect.exec s=some t ∧ Held s t ∧ t.reg 4=Publish.encode loc (selectPoint b edge q) := by
  let m := pairOut s q b false
  have go : (pair 7 1 false).exec s=some m := pair_exec v u candidate guard_ (by decide) _
  have base : Held s m := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  have check : (Comparison.less 2 3).target m=some (decide (q.1<b.1)) := rfl
  have e : m.reg 4=Publish.encode loc edge := low
  by_cases lt : q.1<b.1
  · rw [decide_eq_true lt] at check
    cases edge with
    | none =>
      refine ⟨m.put 4 (m.reg 7),?_,base.trans ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,?_⟩
      · simp only [inspect,Script.exec,go,check,Option.bind_some,↓reduceIte]
        simp [Comparison.target,e,base.nil_,nil_,Publish.encode,keep,assign,Script.exec,Atom.exec,Assignment.eval]
      · simp [Store.put,base.cand,candidate,selectPoint,lt,Publish.encode]
    | some x =>
      obtain ⟨z,act,held,out⟩ := below_exec (s:=m) (loc:=loc) (fixed x rfl) v u low candidate guard_
      refine ⟨z,?_,base.trans held,?_⟩
      · simp only [inspect,Script.exec,go,check,Option.bind_some,↓reduceIte]
        simp [Comparison.target,e,base.nil_,nil_,Publish.encode,act]
      · rw [out,selectPoint,ite_eq_left lt]
        by_cases pass : Tangent.test b q x <;> simp [pass,Publish.encode]
  · rw [decide_eq_false lt] at check
    refine ⟨m,?_,base,?_⟩
    · simp [inspect,Script.exec,go,check]
    · simpa [selectPoint,lt] using e

end Clip

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
