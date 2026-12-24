module

public import DCH.Merger.Machine.ScanPivotNativeShieldReserve
import Mathlib.Tactic

/-! Create and operate on retained intervals. The only interval hypotheses use the initial geometry and request coordinates. Neither the contacts nor per-step certificates are supplied by the caller. -/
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
variable {S T : Finset Point} {jobs : List Request} {intervals : List Interval}

theorem fork_intervals (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (off : exclusive (inputsAt false S T)) (legal : Zig.Legal D m.heap (inputsAt false S T) jobs)
    (stable : ∀a∈intervals,Stable (inputsAt false S T) a)
    (inside : ∀e∈jobs,Inside intervals e.point) :
    let I := inputsAt false S T
    let count_ := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ) (wallet : Wallet) (after : History.State) (F : Mate)
      (time peak : ℕ) (log_ : Trace),
      create.Runs m n (384*count_+913) (m.size+3*count_+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Memo.Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧ Primed I wallet ∧ registers n=book loc wallet ∧
      Executes D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare wallet jobs after F wallet time peak 0 0 [] log_ ∧
      Memo.Valid D m.heap dir u v after F ∧ Relay.Valid after.input wallet ∧ after.input=final I jobs ∧
      (∀a∈intervals,Guarded after.input wallet a) ∧
      time+415*RimDelete.packetSize jobs=5907*jobs.length+551*volume I jobs ∧
      384*count_+913+time≤6842*count_+913+7145*RimDelete.packetSize jobs ∧
      max (m.size+3*count_+4) peak≤m.size+4*count_+4+3*RimDelete.packetSize jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs ∧
      Through (marks wallet) I jobs log_ (marks wallet) ∧
      384*count_+913+time+potential after.input F wallet (marks wallet)≤9427*(1+count_+units I jobs) := by
  obtain ⟨n,node,dir,u,v,out,C,E,loc,wallet,go,root,hull,valid,primed,bank,_⟩ :=
    create_runs m lhs rhs a b leftReg rightReg off
  obtain ⟨after,F,new_,time,peak,k,j,skipped,log_,run⟩ := sequence valid primed.1 legal
  have guards := fun z hz => (stable z hz).guarded off primed
  obtain ⟨covered_,rfl,kept⟩ := retained run guards inside
  obtain ⟨rfl,rfl,rfl,fee⟩ := paid run covered_
  obtain ⟨ok,held,equal,_,_,size⟩ := run.bounds
  have pass := through run guards inside
  have len : RimDelete.count (inputsAt false S T)≤A.length+B.length := by
    have al := congrArg List.length a.points
    have bl := congrArg List.length b.points
    rw [List.length_map] at al bl
    simp [RimDelete.count,inputsAt,←al,←bl]
  refine ⟨n,node,dir,u,v,out,C,E,loc,_,after,F,time,peak,log_,
    go,root,hull,valid,primed,bank,run,ok,held,equal,kept,fee,?_,?_,size,pass,?_⟩
  · have bound := local_bound run covered_
    simp only at bound
    omega
  · have room := go.output_size
    have bound := space run
    change peak+(inputsAt false S T).visible.length≤n.size+RimDelete.count (inputsAt false S T)+
      3*RimDelete.packetSize jobs at bound
    omega
  · have fee := (mixed run (holds _) pass).2
    simp only at fee
    have stock := reserve (I:=inputsAt false S T) (f:=bare) (wallet:=new_)
    omega

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
