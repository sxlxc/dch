module

public import DCH.Merger.Machine.ScanPivotNativeZigGate
import Mathlib.Tactic

/-! Read the real predecessor of the candidate and test the local supporting line. A successful probe compares its winner against the other source predecessor. -/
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

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

def probe : Small := .seq (assign (.copy 5 7))
  (.seq compareGuard (.seq (priorLink 4) lastTest))

theorem prior_frame (v : Word) : Tangent.Frame s (s.put 7 v) := by
  refine ⟨rfl,?_⟩
  intro j hj
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  rcases hj with rfl|rfl|rfl|rfl <;> rfl

theorem probe_exec (site : Slice J left arc right d (P++[x]) Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap) (arg : Args s loc left (P++[x]) y) :
    ∃t,probe.exec s=some t ∧ Tangent.Frame s t ∧ Args t loc left (P++[x]) y ∧
      t.reg 7=Publish.encode loc P.getLast? ∧ (t.reg 2=.nil ↔ Good left.getLast? P.getLast? x y) := by
  let m := s.put 7 (s.reg 5)
  have a := arg.pair site st heap
  obtain ⟨u,step,f,ok⟩ := guard_exec (s:=m) ⟨a.nil_,a.left,a.right,a.a,a.b⟩ arg.base
    (fun _ h => show Tangent.At s.heap _ _ from heap ▸ Tangent.fields st
      (upperVertices_subset _ (mem_upperChain.mp (site.bound h))))
  have same := (prior_frame (s:=s) (s.reg 5)).trans f.toFrame
  have atU : Args u loc left (P++[x]) y :=
    ⟨(same.preserved 0 (by decide)).trans arg.zero,f.right.trans arg.cur,
      (same.preserved 4 (by decide)).trans arg.cand,(same.preserved 5 (by decide)).trans arg.base⟩
  have uh := same.heap.trans heap
  let b := u.put 7 (Publish.encode loc P.getLast?)
  have next : (priorLink 4).exec u=some b :=
    prior_exec st uh site.dis site.otherPrev (atU.pair site st uh).left (by decide) atU.zero
  have atB : Args b loc left (P++[x]) y := ⟨atU.zero,atU.cur,atU.cand,atU.base⟩
  have cmp : (Comparison.equal 2 0).target b=some (decide
      (x.1<y.1 ∧ ∀z∈left.getLast?,Tangent.test y x z)) := by
    rw [Comparison.target,atB.zero,show b.reg 2=u.reg 2 from rfl]
    simp [ok]
  have cand : b.reg 7=Publish.encode loc P.getLast? := rfl
  have verdict : Tests lastTest b (Good left.getLast? P.getLast? x y) := by
    refine check_if cmp ?_ (fun bad => (reject atB.cur).weaken (by simp only [Good,←and_assoc,bad,false_and]))
    intro yes_
    have none_ : (Comparison.equal 7 0).target b=some (decide (P.getLast?=none)) := by
      rw [Comparison.target,cand,atB.zero]
      cases P.getLast? <;> simp [Publish.encode]
    refine check_if none_ (fun empty => accept.weaken (by rw [Good,←and_assoc,and_iff_right yes_,empty];simp)) ?_
    intro pos
    obtain ⟨z,eq⟩ := Option.ne_none_iff_exists'.mp pos
    have here : z∈J.points := site.member (List.mem_append_left _ (List.mem_of_getLast? eq))
    rw [eq] at cand ⊢
    have pair := atB.pair site st uh
    have read : Tangent.At u.heap (loc z) z := uh ▸ Tangent.fields st here
    have vals : March.Args b loc x z y := ⟨pair.a,read,pair.b,pair.left,cand,pair.right⟩
    exact (turn_exec vals false).weaken (by rw [Good,←and_assoc,and_iff_right yes_];simp)
  obtain ⟨t,result,fr,out⟩ := verdict
  have mid : Tangent.Frame u b := prior_frame _
  refine ⟨t,?_,(same.trans mid).trans fr.toFrame,atB.keep fr,fr.cand.trans cand,out⟩
  have copy : (assign (.copy 5 7)).exec s=some m := rfl
  simp only [probe,Script.exec,copy,Option.bind_some,step,next,result]

def contest : Small := .seq (priorLink 1) oppose

theorem contest_exec (site : Slice J left arc right d (P++[x]) Q y)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap) (arg : Args s loc left (P++[x]) y) :
    ∃t,contest.exec s=some t ∧ Tangent.Frame s t ∧ Args t loc left (P++[x]) y ∧
      t.reg 7=Publish.encode loc Q.getLast? ∧ (t.reg 2=.nil ↔ Move x y Q.getLast?) := by
  let m := s.put 7 (Publish.encode loc Q.getLast?)
  have read : (priorLink 1).exec s=some m := prior_exec st heap site.dis site.own arg.cur (by decide) arg.zero
  have valid : ∀z∈Q.getLast?,Tangent.At m.heap (loc z) z := by
    intro z hz
    obtain ⟨tail,eq⟩ := site.own
    have inside : z∈J.side (!d) := eq ▸ List.mem_append_left _ (List.mem_of_mem_getLast? hz)
    change Tangent.At s.heap _ _
    rw [heap]
    exact Tangent.fields st (Tangent.side_subset J _ (List.mem_toFinset.mpr inside))
  have atM : Args m loc left (P++[x]) y := ⟨arg.zero,arg.cur,arg.cand,arg.base⟩
  obtain ⟨t,run,f,ok⟩ := oppose_exec (atM.pair site st heap) rfl valid
  exact ⟨t,by simp only [contest,Script.exec,read,Option.bind_some,run],
    (prior_frame _).trans f.toFrame,atM.keep f,f.cand,ok⟩

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
