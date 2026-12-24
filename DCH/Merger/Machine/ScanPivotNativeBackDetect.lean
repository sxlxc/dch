module

public import DCH.Merger.Machine.ScanPivotNativeBackPull
import Mathlib.Tactic

/-! Only a strict leftward move on a same-source public successor triggers the backward tangent search. -/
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

namespace Zig.Back
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def test : Small := .seq (assign (.clear 6))
  (.branch (.equal 6 5) (assign (.clear 3))
    (.seq (Tangent.pair 4 5 false)
      (.branch (.less 2 3) (assign (.copy 0 3)) (assign (.clear 3)))))

theorem test_exec (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (valid : Relay.Valid I wallet) (vis : y∈I.visible)
    (arg : s.reg 0=.ptr (loc p)) (next : s.reg 4=.ptr (loc y))
    (bank : s.reg 5=Publish.encode loc ((wallet d).map Prod.fst)) :
    ∃t,test.exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧
      t.reg 4=s.reg 4 ∧ t.reg 9=s.reg 9 ∧
      (Comparison.equal 3 0).target t=some (decide (Earlier wallet d y)) := by
  let c := s.put 6 .nil
  have first : (assign (.clear 6) : Small).exec s=some c := rfl
  cases h : wallet d with
  | none =>
    have zero : (Comparison.equal 6 5).target c=some true := by
      simp [Comparison.target,c,Store.put,bank,h,Publish.encode]
    refine ⟨c.put 3 .nil,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
    · simp only [test,Script.exec,first,Option.bind_some,zero,↓reduceIte];rfl
    · simp [Comparison.target,c,Store.put,arg,Earlier,h]
  | some pair =>
    obtain ⟨u,x⟩ := pair
    have pos := valid _ _ _ h
    have nz : (Comparison.equal 6 5).target c=some false := by
      simp [Comparison.target,c,Store.put,bank,h,Publish.encode]
    have known : c.reg 5=.ptr (loc u) := by simp [c,Store.put,bank,h,Publish.encode]
    have access (q : Point) (hq : q∈I.visible) : Tangent.At c.heap (loc q) q :=
      heap ▸ Tangent.fields st (upperVertices_subset _ (mem_upperChain.mp hq))
    let t := Tangent.pairOut c y u false
    have go : (Tangent.pair 4 5 false).exec c=some t :=
      Tangent.pair_exec (i:=4) (access _ vis) (access _ pos.1.2) next known (by decide) _
    have cmp : (Comparison.less 2 3).target t=some (decide (y.1<u.1)) := rfl
    by_cases lt : y.1<u.1
    · refine ⟨t.put 3 (t.reg 0),?_,rfl,rfl,rfl,rfl,rfl,?_⟩
      · simp only [test,Script.exec,first,Option.bind_some,nz,go,cmp,
          decide_eq_true lt,↓reduceIte,Bool.false_eq_true];rfl
      · simp [Comparison.target,Store.put,Earlier,h,lt]
    · refine ⟨t.put 3 .nil,?_,rfl,rfl,rfl,rfl,rfl,?_⟩
      · simp only [test,Script.exec,first,Option.bind_some,nz,go,cmp,
          decide_eq_false lt,↓reduceIte,Bool.false_eq_true];rfl
      · simp [Comparison.target,t,Tangent.pairOut,c,Store.put,arg,Earlier,h,lt]

def detect (d : Bool) : Routine 14 9 :=
  .seq 0 ((Stride.loadKey d).code 0) ((test.code 0).bank 4)

theorem detect_runs (d : Bool) (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (valid : Relay.Valid I wallet) (vis : y∈I.visible)
    (arg : s.reg 0=.ptr (loc p)) (next : s.reg 4=.ptr (loc y)) :
    ∃t,(detect d).Runs (Relay.enter s loc wallet) (Relay.enter t loc wallet) 30 s.size ∧
      t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 4=s.reg 4 ∧ t.reg 9=s.reg 9 ∧
      (Comparison.equal 3 0).target (Relay.enter t loc wallet)=some (decide (Earlier wallet d y)) := by
  let b := s.put 5 (Publish.encode loc ((wallet d).map Prod.fst))
  have head := ((Stride.loadKey d).sound 0 (Stride.loadKey_exec s loc wallet d)).1
  obtain ⟨t,ev,eq,a,b',c,e,flag⟩ := test_exec (s:=b) (d:=d) st heap valid vis arg next rfl
  have go := Routine.seq_runs 0 head (Routine.bank_runs _ (book loc wallet) (test.sound 0 ev).1)
  have bound : (Stride.loadKey d).cost+1+test.cost≤30 := by cases d <;> decide
  exact ⟨t,go.mono bound (by change max s.size s.size≤s.size;simp),eq,a,b',c,e,flag⟩

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
