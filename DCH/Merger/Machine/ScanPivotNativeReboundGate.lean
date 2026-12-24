module

public import DCH.Merger.Machine.ScanPivotNativeReboundRecover
import Mathlib.Tactic

/-! The decision to change search direction tests resident links and the stop marker. It does not inspect the unreported suffix. -/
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

namespace Zig.Rebound
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def Enabled (J : Inputs) (d g : Bool) (left P Q : List Point) (barrier : Option Point) :=
  Swing.Enabled J d g left P ∧ Q.getLast?=barrier

def gate (d : Bool) : Small := .seq (Swing.enabled d)
  (.branch (.equal 2 0) (.seq (priorLink 1)
    (.seq readMarker (.branch (.equal 3 7) .skip no))) .skip)

theorem gate_exec (d : Bool) (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (m : Marker w.heap dir loc barrier) (site : Slice J left arc right g P Q y)
    (arg : Zig.Args s loc left P y) (tag : Stop J arc P Q barrier) :
    ∃b,(gate d).exec s=some b ∧ b.heap=s.heap ∧ Stayed s b ∧ Zig.Args b loc left P y ∧
      (Comparison.equal 2 0).target b=some (decide (Enabled J d g left P Q barrier)) := by
  obtain ⟨a,first,f,on⟩ := Swing.enabled_exec d st heap site arg
  have at_ := arg.keep f
  have test : (Comparison.equal 2 0).target a=some (decide (Swing.Enabled J d g left P)) := by
    simp [Comparison.target,on,at_.zero]
  by_cases ok : Swing.Enabled J d g left P
  · rw [decide_eq_true ok] at test
    let u := a.put 7 (Publish.encode loc Q.getLast?)
    have pre : (priorLink 1).exec a=some u := prior_exec st (f.heap.trans heap) site.dis
      site.own at_.cur (by decide) at_.zero
    let v := u.put 3 (.ptr dir)
    let b := v.put 3 (Publish.encode loc barrier)
    have left_ : (load 1 8 3).exec u=some v := load_exec (i:=loc y) at_.cur
      (show FingerTree.Code.read a.heap _ _=_ by rw [f.heap,heap];exact (st.refs _ (st.mem_visible site.visible)).2.2.1)
    have right_ : (load 3 5 3).exec v=some b := load_exec (i:=dir) rfl
      (show FingerTree.Code.read a.heap _ _=_ by rw [f.heap,heap];exact m)
    have check : (Comparison.equal 3 7).target b=some (decide (Q.getLast?=barrier)) := by
      have at_mem (x : Point) (mem : x∈J.points) : x∈(A++B).map Cell.point := by
        rw [List.map_append,st.left,st.right]
        exact List.mem_append.mpr ((Finset.mem_union.mp mem).imp List.mem_toFinset.mp List.mem_toFinset.mp)
      rw [Comparison.target,show b.reg 3=Publish.encode loc barrier by rfl,
        show b.reg 7=Publish.encode loc Q.getLast? by rfl]
      have valid := marker_valid site tag
      obtain ⟨_,cut⟩ := site.own
      cases e : Q.getLast? <;> cases barrier <;> simp [Publish.encode]
      exact ⟨fun eq => (st.unique _ (at_mem _ (valid _ rfl)) _ (at_mem _ (Tangent.side_subset _ _
        (List.mem_toFinset.mpr (cut ▸ List.mem_append_left _ (List.mem_of_getLast? e))))) eq).symm,
        fun eq => congrArg loc eq.symm⟩
    have g : Stayed s b := (stayed f.toFrame).trans ⟨rfl,rfl,rfl⟩
    have args : Zig.Args b loc left P y := ⟨at_.zero,at_.cur,at_.cand,at_.base⟩
    by_cases eq : Q.getLast?=barrier
    · refine ⟨b,?_,f.heap,g,args,?_⟩
      · simp only [gate,Script.exec,first,Option.bind_some,test,↓reduceIte,pre,readMarker,left_,right_,check,
          decide_eq_true eq]
      · have yes : b.reg 2=.nil := on.mpr ok
        simp [Comparison.target,args.zero,yes,Enabled,eq,ok]
    · refine ⟨b.put 2 (b.reg 1),?_,f.heap,⟨g.nil_,g.base,g.far_⟩,
        ⟨args.zero,args.cur,args.cand,args.base⟩,?_⟩
      · simp only [gate,Script.exec,first,Option.bind_some,test,↓reduceIte,pre,readMarker,left_,right_,check,
          decide_eq_false eq,Bool.false_eq_true]
        rfl
      · simp [Comparison.target,Store.put,args.zero,args.cur,Enabled,eq]
  · rw [decide_eq_false ok] at test
    refine ⟨a,?_,f.heap,stayed f.toFrame,at_,?_⟩
    · simp [gate,Script.exec,first,test]
    · simp [test,Enabled,ok]

end Zig.Rebound

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
