module

public import DCH.Merger.Machine.ScanPivotNativeShieldVisible
import Mathlib.Tactic

/-! Find the left supporting contact of a selected public guard and account for the full initial search along the opposing chain. -/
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

namespace Zig.Shield
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def begin_ : Small := .seq outer (ops [.assignment (.copy 7 4),.assignment (.clear 5),.assignment (.clear 2)])
def adjust : Small := .branch (.equal 4 0) (assign (.copy 1 4)) .skip
def contact : Routine 10 9 := .seq 0 (begin_.code 0) (.seq 0 Memo.seek (adjust.code 0))

theorem contact_runs (initial : Stored D dir l r A B I loc s.heap) (off : exclusive I)
    (high : Public I d u) (root : s.reg 9=.ptr dir) (zero : s.reg 0=.nil)
    (cur : s.reg 1=.ptr (loc u)) :
    ∃t x,contact.Runs s t (230+180*(I.side (!d)).length) s.size ∧
      t.heap=s.heap ∧ t.reg 9=.ptr dir ∧ t.reg 1=.ptr (loc u) ∧ t.reg 4=.ptr (loc x) ∧
      Directed I x u ∧ x∈I.points := by
  obtain ⟨reg,v⟩ := initial.1.index
  let w : Memory := ⟨reg,s.heap⟩
  have st : Staged w I dir l r A B loc I.visible :=
    ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
      v.privateHeaders,v.refs,fun _ _ => id⟩
  obtain ⟨P,Q,cut⟩ := List.append_of_mem high.2
  obtain ⟨R,T,own⟩ := List.append_of_mem high.1
  have site : Slice I [] P Q (!d) (I.side (!d)) R u :=
    ⟨v.legal,off,by simpa using cut,⟨T,by simpa using own⟩,⟨[],by simp⟩,fun _ _ hit => hit⟩
  obtain ⟨Z,bad,path⟩ := retreat site
  have cap := path.complete high.2
  have fee : bad.length≤(I.side (!d)).length := by
    rw [path.best.1,List.length_append,List.length_reverse]
    omega
  let a := s.put 7 (Publish.encode loc (I.side (!d)).getLast?)
  let b := ((a.put 4 (a.reg 7)).put 5 .nil).put 2 .nil
  have ev : outer.exec s=some a := outer_exec st rfl site cur zero root
  have begin : begin_.exec s=some b := by rw [begin_,Script.exec,ev];rfl
  have args : Zig.Args b loc [] (I.side (!d)) u := ⟨zero,cur,rfl,rfl⟩
  obtain ⟨q,walk,heap,stay,end_⟩ := seek_runs (s:=b) path st rfl args rfl
  have last : ∃t,adjust.exec q=some t ∧ t.heap=q.heap ∧ t.reg 9=q.reg 9 ∧
      t.reg 1=.ptr (loc u) ∧ t.reg 4=.ptr (loc (target Z u)) := by
    cases h : Z.getLast? with
    | none =>
      have flag : (Comparison.equal 4 0).target q=some true := by
        simp [Comparison.target,end_.cand,end_.zero,h,Publish.encode]
      exact ⟨q.put 4 (q.reg 1),by rw [adjust,Script.exec,flag];rfl,rfl,rfl,end_.cur,
        by simp [Store.put,target,h,end_.cur]⟩
    | some x =>
      have flag : (Comparison.equal 4 0).target q=some false := by
        simp [Comparison.target,end_.cand,end_.zero,h,Publish.encode]
      exact ⟨q,by simp [adjust,Script.exec,flag],rfl,rfl,end_.cur,
        by simp [end_.cand,Publish.encode,target,h]⟩
  obtain ⟨t,done_,eq,saved,held,pos⟩ := last
  have go := Routine.seq_runs 0 (begin_.sound 0 begin).1
    (Routine.seq_runs 0 walk (adjust.sound 0 done_).1)
  have size : q.size=s.size := congrArg Finset.card (congrArg Finmap.keys heap)
  have cost : begin_.cost+1+(180+1+adjust.cost)≤230 := by decide +kernel
  refine ⟨t,_,go.mono (by omega) (by rw [size,show b.size=s.size from rfl];simp),
    eq.trans heap,(saved.trans stay.far_).trans root,held,pos,cap.directed site.own_y,?_⟩
  unfold target
  cases e : Z.getLast? with
  | none => exact upperVertices_subset _ (mem_upperChain.mp high.2)
  | some x => exact Tangent.side_subset _ _ (List.mem_toFinset.mpr (cap.members (List.mem_of_getLast? e)))

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
