module

public import DCH.Merger.Machine.ScanPivotNativeBackCourse
import Mathlib.Tactic

/-! A single physical creation and arbitrary disjoint replacement sequence, with the sharp charge for the mixed two-direction course. -/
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
open History
variable {S T : Finset Point}

variable {jobs : List Request}

theorem fork_course (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (legal : Zig.Legal D m.heap (inputsAt false S T) jobs) :
    let I := inputsAt false S T
    let count_ := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ) (after : History.State) (F : Mate) (new_ : Wallet)
      (time peak k j : ℕ) (skipped : List Point),
      Relay.create.Runs m n (180*count_+257) (m.size+3*count_+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Memo.Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧ registers n=book loc empty ∧
      Executes D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare empty jobs after F new_ time peak k j skipped ∧
      Memo.Valid D m.heap dir u v after F ∧ Relay.Valid after.input new_ ∧ after.input=final I jobs ∧
      180*count_+257+time≤3055*(1+count_+units I jobs)+180*k+150*j+320*skipped.length ∧
      (∀mode, Course mode (guards empty) I jobs →
        180*count_+257+time+potential after.input new_ mode≤4655*(1+count_+units I jobs)) ∧
      max (m.size+3*count_+4) peak ≤ m.size+3*count_+4+volume I jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs := by
  obtain ⟨n,node,dir,u,v,out,C,E,loc,go,root,hull,valid,bank,_⟩ :=
    Relay.create_runs m lhs rhs a b leftReg rightReg
  obtain ⟨after,F,new_,time,peak,k,j,skipped,path⟩ := sequence valid Relay.Valid.empty legal
  obtain ⟨ok,held,equal,fee,space,size⟩ := path.bounds
  refine ⟨n,node,dir,u,v,out,C,E,loc,after,F,new_,time,peak,k,j,skipped,
    go,root,hull,valid,bank,path,ok,held,equal,?_,?_,?_,size⟩
  · change time≤3055*units (inputsAt false S T) jobs+180*k+150*j+320*skipped.length at fee
    omega
  · intro mode screened
    have cost := billed_course path screened
    change time+potential after.input new_ mode≤potential (inputsAt false S T) empty mode+
      4655*units (inputsAt false S T) jobs at cost
    have len : (inputsAt false S T).left.length+(inputsAt false S T).right.length≤A.length+B.length := by
      have al := congrArg List.length a.points
      have bl := congrArg List.length b.points
      rw [List.length_map] at al bl
      simp [inputsAt,←al,←bl]
    have remaining : potential (inputsAt false S T) empty mode≤1450*(A.length+B.length) :=
      cap.trans (Nat.mul_le_mul_left _ len)
    omega
  · change peak≤n.size+volume (inputsAt false S T) jobs at space
    have room := go.output_size
    omega

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
