module

public import DCH.Merger.Machine.ScanPivotNativeMemoCreate
import Mathlib.Tactic

/-! Mixed histories from physical creation. For an entire screened stretch the measured execution satisfies a linear creation charge and output-sensitive total work, with no residual sibling traversal term. -/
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

open History

variable {S T : Finset Point} {jobs : List Request}

theorem fork_sequence (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (legal : Zig.Legal D m.heap (inputsAt false S T) jobs) :
    let I := inputsAt false S T
    let total := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ) (after : State) (F : Mate)
      (time peak : ℕ) (skipped : List Point),
      create.Runs m n (180*total+246) (m.size+3*total+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧
      Executes D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare jobs after F time peak skipped ∧
      Valid D m.heap dir u v after F ∧ after.input=final I jobs ∧
      180*total+246+time≤1726*(1+total+units I jobs)+320*skipped.length ∧
      (∀d y, Stretch d y I jobs →
        180*total+246+time+reserve after.input F d y≤1726*(1+total+units I jobs)) ∧
      max (m.size+3*total+4) peak ≤ m.size+3*total+4+volume I jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs := by
  obtain ⟨n,node,dir,u,v,out,C,E,loc,go,root,hull,valid,_⟩ := create_runs m lhs rhs a b leftReg rightReg
  obtain ⟨after,F,time,peak,skipped,path⟩ := sequence valid legal
  obtain ⟨ok,equal,fee,space,size⟩ := path.bounds
  refine ⟨n,node,dir,u,v,out,C,E,loc,after,F,time,peak,skipped,go,root,hull,valid,path,ok,equal,?_,?_,?_,size⟩
  · change time≤1726*units (inputsAt false S T) jobs+320*skipped.length at fee
    omega
  · intro d y screened
    have cost := path.amortized screened
    change time+reserve after.input F d y≤reserve (inputsAt false S T) bare d y+
      1726*units (inputsAt false S T) jobs at cost
    have len : ((inputsAt false S T).side (!d)).length≤A.length+B.length := by
      have al := congrArg List.length a.points
      have bl := congrArg List.length b.points
      rw [List.length_map] at al bl
      cases d <;> simp [Inputs.side,inputsAt,←al,←bl]
    have remaining : reserve (inputsAt false S T) bare d y≤320*(A.length+B.length) := by
      unfold reserve;split <;> omega
    omega
  · change peak≤n.size+volume (inputsAt false S T) jobs at space
    have room := go.output_size
    omega

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
