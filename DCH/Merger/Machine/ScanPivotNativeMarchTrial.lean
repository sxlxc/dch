module

public import DCH.Merger.Machine.ScanPivotNativeMarchLinks
import Mathlib.Tactic

/-! Test the current packet candidate against the old left guard and its actual predecessor. Both failures deliver the predecessor to register 7 for the next iteration. -/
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

def lastTest : Small := .branch (.equal 2 0) (.branch (.equal 7 0) yes (orientation false)) no

def trial (d : Bool) : Small := .seq (assign (.copy 5 7))
  (.seq compareGuard (.seq (previous d) lastTest))

theorem trial_exec (pair : Pair s loc x y) (base : s.reg 5=Publish.encode loc edge)
    (onEdge : ∀q∈edge,Tangent.At s.heap (loc q) q)
    (spine : PacketSpine s.heap J d loc L) (prefix_ : ∃tail,L=P++x::tail)
    (first : s.reg 9=Publish.encode loc L.head?)
    (onPacket : ∀q∈L,Tangent.At s.heap (loc q) q) :
    ∃t,(trial d).exec s=some t ∧ Tangent.Frame s t ∧ t.reg 1=s.reg 1 ∧
      t.reg 7=Publish.encode loc P.getLast? ∧ (t.reg 2=.nil ↔ Good edge P.getLast? x y) := by
  let m := s.put 7 (s.reg 5)
  obtain ⟨a,step,f,ok⟩ := guard_exec (s:=m)
    ⟨pair.nil_,pair.left,pair.right,pair.a,pair.b⟩ base onEdge
  have frame : Tangent.Frame s m := by
    refine ⟨rfl,?_⟩
    intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl <;> rfl
  have same := frame.trans f.toFrame
  obtain ⟨b,prev,g,right,flag,cand⟩ := previous_exec (s:=a)
    (show PacketSpine a.heap J d loc L from same.heap ▸ spine) prefix_
    ((same.preserved 4 (by decide)).trans pair.left) ((same.preserved 9 (by decide)).trans first)
  have all_ := same.trans g
  have atB : Pair b loc x y := ⟨(all_.preserved 0 (by decide)).trans pair.nil_,
    (all_.preserved 4 (by decide)).trans pair.left,(right.trans f.right).trans pair.right,
    all_.heap ▸ pair.a,all_.heap ▸ pair.b⟩
  have cmp : (Comparison.equal 2 0).target b=some (decide
      (x.1<y.1 ∧ ∀z∈edge,Tangent.test y x z)) := by
    simp [Comparison.target,atB.nil_,flag,ok]
  have verdict : Tests lastTest b (Good edge P.getLast? x y) := by
    refine check_if cmp ?_ (fun bad => (reject atB.right).weaken (by simp only [Good,←and_assoc,bad,false_and]))
    intro yes_
    have none_ : (Comparison.equal 7 0).target b=some (decide (P.getLast?=none)) := by
      rw [Comparison.target,cand,atB.nil_]
      cases P.getLast? <;> simp [Publish.encode]
    refine check_if none_ (fun empty => accept.weaken (by rw [Good,←and_assoc,and_iff_right yes_,empty];simp)) ?_
    intro pos
    obtain ⟨z,eq⟩ := Option.ne_none_iff_exists'.mp pos
    obtain ⟨tail,cut⟩ := prefix_
    have here : z∈L := cut ▸ List.mem_append_left _ (List.mem_of_getLast? eq)
    rw [eq] at cand ⊢
    have args : Args b loc x z y := ⟨atB.a,all_.heap ▸ onPacket z here,atB.b,atB.left,cand,atB.right⟩
    exact (turn_exec args false).weaken (by rw [Good,←and_assoc,and_iff_right yes_];simp)
  obtain ⟨t,result,fr,out⟩ := verdict
  refine ⟨t,?_,all_.trans fr.toFrame,fr.right.trans (right.trans f.right),fr.cand.trans cand,out⟩
  have copy : (assign (.copy 5 7)).exec s=some m := rfl
  simp only [trial,Script.exec,copy,Option.bind_some,step,prev,result]

end March

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
