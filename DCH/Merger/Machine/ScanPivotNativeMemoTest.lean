module

public import DCH.Merger.Machine.ScanPivotNativeMemoHit
import Mathlib.Tactic

/-! Both cache-miss branches and the guard computation are implemented in the same ten registers used by the merger. -/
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

variable {f : Mate}

theorem missed (old : Law J f) (tab : Table s.heap J loc f) (site : Slice J left arc right g R Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (arg : Zig.Args s loc left R y) (a : ¬Active f y) :
    ∃t,probePair.exec s=some t ∧ t.heap=s.heap ∧ Stayed s t ∧ Zig.Args t loc left R y ∧ t.reg 2=.nil := by
  let b := s.put 7 (Publish.encode loc (f y))
  have hy := upperVertices_subset _ (mem_upperChain.mp site.visible)
  have pre : (load 1 7 7).exec s=some b := load_exec arg.cur (tab.row _ hy)
  have zero : b.reg 0=.nil := arg.zero
  have cur : b.reg 1=.ptr (loc y) := arg.cur
  cases eq : f y with
  | none =>
    have on : (Comparison.equal 7 0).target b=some true := by
      rw [Comparison.target,zero];simp [b,Store.put,eq,Publish.encode]
    refine ⟨b.put 2 .nil,?_,rfl,⟨rfl,rfl,rfl⟩,⟨arg.zero,arg.cur,arg.cand,arg.base⟩,rfl⟩
    simp only [probePair,Script.exec,pre,Option.bind_some,on,↓reduceIte]
    rfl
  | some x =>
    have ref : b.reg 7=.ptr (loc x) := by simp [b,Store.put,eq,Publish.encode]
    have gt : y.1<x.1 := lt_of_not_ge (fun le => a ⟨x,eq,le⟩)
    have hx := (old.close _ hy _ eq).1
    have ne : loc x≠loc y := fun e => gt.ne' (congrArg Prod.fst (tab.keys hx hy e))
    have on : (Comparison.equal 7 0).target b=some false := by simp [Comparison.target,ref,zero]
    have check : (Comparison.equal 7 1).target b=some false := by simp [Comparison.target,ref,cur,ne]
    let c := Tangent.pairOut b x y false
    have step : (Tangent.pair 7 1 false).exec b=some c :=
      Tangent.pair_exec (s:=b) (heap ▸ Tangent.fields st hx : Tangent.At s.heap (loc x) x)
        (heap ▸ Tangent.fields st hy) ref cur (by decide) _
    have flag : (Comparison.less 2 3).target c=some false :=
      congrArg some (decide_eq_false gt.not_gt)
    refine ⟨c.put 2 .nil,?_,rfl,⟨rfl,rfl,rfl⟩,⟨arg.zero,arg.cur,arg.cand,arg.base⟩,rfl⟩
    simp only [probePair,Script.exec,pre,Option.bind_some,on,Bool.false_eq_true,↓reduceIte,check,step,flag]
    rfl

def clipOff : Small := .branch (.equal 4 0) .skip (.seq (assign (.copy 5 7))
  (.seq compareGuard (.branch (.equal 2 0) .skip (assign (.clear 4)))))

theorem clip_exec (site : Slice J left arc right g R Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (arg : Zig.Args s loc left P y) (h : Head J g y P) :
    ∃t,clipOff.exec s=some t ∧ t.heap=s.heap ∧ Stayed s t ∧
      Zig.Args t loc left (reduced left.getLast? y P) y := by
  cases P using List.reverseRecOn with
  | nil =>
    have on : (Comparison.equal 4 0).target s=some true := by
      simp [Comparison.target,arg.cand,arg.zero,Publish.encode]
    exact ⟨s,by simp [clipOff,Script.exec,on],rfl,⟨rfl,rfl,rfl⟩,by simpa [reduced] using arg⟩
  | append_singleton P x =>
    have cap : Ceiling (J.side g) y (some x) := by simpa using h.cap
    have hx := Tangent.side_subset J g (List.mem_toFinset.mpr (h.members (show x∈P++[x] by simp)))
    have hy := upperVertices_subset _ (mem_upperChain.mp site.visible)
    have cand : s.reg 4=.ptr (loc x) := by simpa [Publish.encode] using arg.cand
    have on : (Comparison.equal 4 0).target s=some false := by simp [Comparison.target,cand,arg.zero]
    let b := s.put 7 (s.reg 5)
    have pair : Pair b loc x y := ⟨arg.zero,cand,arg.cur,heap ▸ Tangent.fields st hx,heap ▸ Tangent.fields st hy⟩
    obtain ⟨u,go,f,flag⟩ := guard_exec pair (edge:=left.getLast?) arg.base
      (fun _ h => show Tangent.At s.heap _ _ from heap ▸ Tangent.fields st
        (upperVertices_subset _ (mem_upperChain.mp (site.bound h))))
    have start_ : (assign (.copy 5 7)).exec s=some b := rfl
    have same := (hold s (s.reg 5)).trans (stayed f.toFrame)
    have zero := same.nil_.trans arg.zero
    have cur := f.right.trans arg.cur
    have base := same.base.trans arg.base
    have check : (Comparison.equal 2 0).target u=some (decide (Pass left.getLast? y (P++[x]))) := by
      rw [Comparison.target,zero];simp [Pass,flag,cap.1]
    by_cases yes_ : Pass left.getLast? y (P++[x])
    · have eq := (f.preserved 4 (by decide)).trans arg.cand
      refine ⟨u,?_,f.heap,same,⟨zero,cur,by simpa [reduced,yes_] using eq,base⟩⟩
      simp [clipOff,Script.exec,start_,go,on,check,yes_]
    · refine ⟨u.put 4 .nil,?_,f.heap,⟨same.nil_,same.base,same.far_⟩,
        ⟨zero,cur,by simp [Store.put,reduced,yes_,Publish.encode],base⟩⟩
      simp only [clipOff,Script.exec,start_,go,on,check,decide_eq_false yes_,Option.bind_some,
        Bool.false_eq_true,↓reduceIte]
      rfl

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
