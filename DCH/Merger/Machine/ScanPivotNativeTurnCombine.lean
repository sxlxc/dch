module

public import DCH.Merger.Machine.ScanPivotNativeTurnProgress
import Mathlib.Tactic

/-! Native creation, storage and composition for the calibrated two-source sweep. -/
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

namespace Zig.Turn
open March Memo Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point}

namespace Full
open Glide
open History





variable {S T : Finset Point} {jobs : List Request}

theorem fork_billed (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (legal : Zig.Legal D m.heap (inputsAt false S T) jobs) :
    let I := inputsAt false S T
    let count_ := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ) (after : History.State) (F : Mate)
      (time peak j : ℕ) (skipped : List Point),
      create.Runs m n (180*count_+246) (m.size+3*count_+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Memo.Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧
      Executes D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare jobs after F time peak j skipped ∧
      Memo.Valid D m.heap dir u v after F ∧ after.input=final I jobs ∧
      180*count_+246+time≤3181*(1+count_+units I jobs)+150*j+350*skipped.length ∧
      (CrossingEdits I jobs → 180*count_+246+time≤3831*(1+count_+units I jobs)) ∧
      (∀d, Regional.Fixed d I jobs →
        180*count_+246+time+Full.potential after.input d F≤4421*(1+count_+units I jobs)) ∧
      max (m.size+3*count_+4) peak ≤ m.size+3*count_+4+volume I jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs := by
  obtain ⟨n,node,dir,u,v,out,C,E,loc,go,root,hull,valid,_⟩ := create_runs m lhs rhs a b leftReg rightReg
  obtain ⟨after,F,time,peak,j,skipped,path⟩ := sequence valid legal
  obtain ⟨ok,equal,fee,space,size⟩ := path.bounds
  refine ⟨n,node,dir,u,v,out,C,E,loc,after,F,time,peak,j,skipped,go,root,hull,valid,path,ok,equal,?_,?_,?_,?_,size⟩
  · change time≤3181*units (inputsAt false S T) jobs+150*j+350*skipped.length at fee
    omega
  · intro pass
    have cost := crossing path pass
    change time≤3831*units (inputsAt false S T) jobs at cost
    omega
  · intro d screened
    have cost := Regional.amortized path screened
    change time+Full.potential after.input d F≤Full.potential (inputsAt false S T) d bare+
      4421*units (inputsAt false S T) jobs at cost
    have len : (inputsAt false S T).left.length+(inputsAt false S T).right.length≤A.length+B.length := by
      have al := congrArg List.length a.points
      have bl := congrArg List.length b.points
      rw [List.length_map] at al bl
      simp [inputsAt,←al,←bl]
    have both : ((inputsAt false S T).side (!d)).length≤A.length+B.length := by
      cases d <;> simp [Inputs.side] <;> omega
    have remaining : Full.potential (inputsAt false S T) d bare≤1240*(A.length+B.length) :=
      potential_le.trans (Nat.mul_le_mul_left _ both)
    omega
  · change peak≤n.size+volume (inputsAt false S T) jobs at space
    have room := go.output_size
    omega







end Full

end Zig.Turn

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
