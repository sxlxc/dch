module

public import DCH.Merger.Machine.ScanPivotNativeRelayJourney
import Mathlib.Tactic

/-! An interior replacement may resume from any earlier saved guard. At a mixed edge, prefer the contact at the actual pivot. -/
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

namespace Zig.Stride
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

def Earlier (wallet : Wallet) (d : Bool) (p : Point) :=
  ∃u x,wallet d=some (u,x) ∧ u.1<p.1

def Jump (I : Inputs) (d : Bool) (left : List Point) (p : Point) (wallet : Wallet) :=
  mixed I left.getLast? p=none ∧ Earlier wallet d p

def compare : Small := .seq (Tangent.pair 5 0 false)
  (.branch (.less 2 3) (assign (.copy 0 3)) (assign (.clear 3)))

def test : Small := .seq (assign (.clear 6)) (.seq (load 0 5 7)
  (.branch (.equal 6 7) (.branch (.equal 6 5) (assign (.clear 3)) compare) (assign (.clear 3))))

theorem test_exec (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (valid : Relay.Valid I wallet) (vis : p∈I.visible)
    (arg : s.reg 0=.ptr (loc p)) (bank : s.reg 5=Publish.encode loc ((wallet d).map Prod.fst))
    (incoming : FingerTree.Code.read s.heap (loc p) 5=some (Publish.encode loc edge)) :
    ∃t,test.exec s=some t ∧ t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧
      t.reg 4=s.reg 4 ∧ t.reg 5=s.reg 5 ∧ t.reg 9=s.reg 9 ∧
      (Comparison.equal 3 0).target t=some (decide (edge=none ∧ Earlier wallet d p)) := by
  let b := s.put 6 .nil
  let c := b.put 7 (Publish.encode loc edge)
  have first : (assign (.clear 6) : Small).exec s=some b := rfl
  have second : (load 0 5 7).exec b=some c := load_exec arg incoming
  cases e : edge with
  | some z =>
    have flag : (Comparison.equal 6 7).target c=some false := by
      simp [Comparison.target,c,b,e,Store.put,Publish.encode]
    refine ⟨c.put 3 .nil,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
    · simp only [test,Script.exec,first,second,Option.bind_some,flag,Bool.false_eq_true,↓reduceIte];rfl
    · simp [Comparison.target,c,b,Store.put,arg]
  | none =>
    have flag : (Comparison.equal 6 7).target c=some true := by
      simp [Comparison.target,c,b,e,Store.put,Publish.encode]
    cases h : wallet d with
    | none =>
      have zero : (Comparison.equal 6 5).target c=some true := by
        simp [Comparison.target,c,b,Store.put,bank,h,Publish.encode]
      refine ⟨c.put 3 .nil,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
      · simp only [test,Script.exec,first,second,Option.bind_some,flag,zero,↓reduceIte];rfl
      · simp [Comparison.target,c,b,Store.put,arg,Earlier,h]
    | some pair =>
      obtain ⟨u,x⟩ := pair
      have pos := valid _ _ _ h
      have nz : (Comparison.equal 6 5).target c=some false := by
        simp [Comparison.target,c,b,Store.put,bank,h,Publish.encode]
      have known : c.reg 5=.ptr (loc u) := by simp [c,b,Store.put,bank,h,Publish.encode]
      have access (q : Point) (hq : q∈I.visible) : Tangent.At c.heap (loc q) q :=
        heap ▸ Tangent.fields st (upperVertices_subset _ (mem_upperChain.mp hq))
      let t := Tangent.pairOut c u p false
      have go : (Tangent.pair 5 0 false).exec c=some t :=
        Tangent.pair_exec (j:=0) (access _ pos.1.2) (access _ vis) known arg (by decide) _
      have cmp : (Comparison.less 2 3).target t=some (decide (u.1<p.1)) := rfl
      by_cases lt : u.1<p.1
      · refine ⟨t.put 3 (t.reg 0),?_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
        · simp only [test,compare,Script.exec,first,second,Option.bind_some,flag,nz,go,cmp,
            decide_eq_true lt,↓reduceIte,Bool.false_eq_true];rfl
        · simp [Comparison.target,Store.put,Earlier,h,lt]
      · refine ⟨t.put 3 .nil,?_,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
        · simp only [test,compare,Script.exec,first,second,Option.bind_some,flag,nz,go,cmp,
            decide_eq_false lt,↓reduceIte,Bool.false_eq_true];rfl
        · simp [Comparison.target,t,Tangent.pairOut,c,b,Store.put,arg,Earlier,h,lt]

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
