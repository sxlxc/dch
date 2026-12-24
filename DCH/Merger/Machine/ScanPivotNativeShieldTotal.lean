module

public import DCH.Merger.Machine.ScanPivotNativeShieldHorizontal
import Mathlib.Tactic

/-! Combined creation, edits on any certified input-only windows, and subsequent deletions. Peak and time are linear in the initial rows plus the packet volume. -/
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
open History Boundary
open Rebound (potential)
variable {S T : Finset Point} {jobs : List Request}

theorem fork_simple (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (legal : Zig.Legal D m.heap (inputsAt false S T) jobs)
    (path : Simple (inputsAt false S T) jobs) :
    let I := inputsAt false S T
    let count_ := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ) (after : History.State) (F : Mate) (new_ : Wallet)
      (time peak : ℕ) (mark_ : Marks) (log_ : Trace),
      Relay.create.Runs m n (180*count_+257) (m.size+3*count_+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Memo.Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧ registers n=book loc empty ∧
      Executes D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare empty jobs after F new_ time peak 0 0 [] log_ ∧
      Memo.Valid D m.heap dir u v after F ∧ Relay.Valid after.input new_ ∧ after.input=final I jobs ∧
      time+415*RimDelete.packetSize jobs=5907*jobs.length+551*volume I jobs ∧
      180*count_+257+time≤6638*count_+257+7145*RimDelete.packetSize jobs ∧
      max (m.size+3*count_+4) peak ≤ m.size+4*count_+4+3*RimDelete.packetSize jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs ∧
      Through cold I jobs log_ mark_ ∧ Boundary.Live mark_ ∧ Match new_ mark_ ∧
      180*count_+257+time+potential after.input F new_ mark_≤9427*(1+count_+units I jobs) := by
  obtain ⟨n,node,dir,u,v,out,C,E,loc,after,F,new_,time,peak,k,j,skipped,log_,
    go,root,hull,valid,bank,run,ok,held,equal,_,bill,cap,size⟩ :=
    fork_mixed m lhs rhs a b leftReg rightReg legal
  have covered_ := simple run path
  obtain ⟨rfl,rfl,rfl,fee⟩ := paid run covered_
  obtain ⟨b',steps,active⟩ := admissible run covered_ (a₀:=cold) (fun _ h => by cases h)
  refine ⟨n,node,dir,u,v,out,C,E,loc,after,F,new_,time,peak,b',log_,
    go,root,hull,valid,bank,run,ok,held,equal,fee,?_,cap,size,steps,active,bill b' steps⟩
  have len : RimDelete.count (inputsAt false S T) ≤ A.length+B.length := by
    have al := congrArg List.length a.points
    have bl := congrArg List.length b.points
    rw [List.length_map] at al bl
    simp [RimDelete.count,inputsAt,←al,←bl]
  have bound := local_bound run covered_
  simp only at bound
  omega

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
