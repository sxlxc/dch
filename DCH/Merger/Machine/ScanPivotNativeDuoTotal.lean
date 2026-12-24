module

public import DCH.Merger.Machine.ScanPivotNativeDuoBudget
import Mathlib.Tactic

/-! One fixed surviving base suffices for arbitrary deletion order on either side. Arbitrary insertion packets are admitted away from the moving maximum. -/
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

namespace Zig.Duo
open March Memo Trim Glide Region Anchor Relay
open Shield (Shelter Test)
open Peel (Tracked Span Allowed stock)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
open History
open Shield (Primed)
variable {S T : Finset Point} {jobs : List Request}

theorem fork_edits (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (off : exclusive (inputsAt false S T)) (legal : Zig.Legal D m.heap (inputsAt false S T) jobs)
    (span : Span (inputsAt false S T) d lo hi)
    (allowed : Edits d lo (inputsAt false S T) jobs) :
    let I := inputsAt false S T
    let count_ := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ) (wallet : Wallet) (after : History.State) (F : Mate)
      (new_ : Wallet) (y : Point) (time peak : ℕ),
      Shield.create.Runs m n (384*count_+913) (m.size+3*count_+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Memo.Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧ Primed I wallet ∧ registers n=book loc wallet ∧
      Executes D m.heap dir u v d lo ⟨n.heap,I,C,E,loc⟩ bare wallet hi jobs after F new_ y time peak ∧
      Memo.Valid D m.heap dir u v after F ∧ Tracked after.input d lo y new_ ∧ after.input=final I jobs ∧
      384*count_+913+time+stock after.input d y new_≤5505*count_+913+6043*RimDelete.packetSize jobs ∧
      max (m.size+3*count_+4) peak≤m.size+4*count_+4+3*RimDelete.packetSize jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs ∧
      384*count_+913+time+stock after.input d y new_≤4390*(1+count_+units I jobs) := by
  obtain ⟨n,node,dir,u,v,out,C,E,loc,wallet,go,root,hull,valid,primed,bank,_⟩ :=
    Shield.create_runs m lhs rhs a b leftReg rightReg off
  obtain ⟨_,_,ready,_⟩ := valid.ordinary.resident.1.expose
  have tracked : Tracked (inputsAt false S T) d lo hi wallet :=
    ⟨span,primed.1,primed.2 d hi (span.public_last ready.legal)⟩
  obtain ⟨after,F,new_,y,time,peak,run⟩ := sequence valid tracked legal allowed
  obtain ⟨ok,held,equal,fee,_,size⟩ := run.bounds
  have len : RimDelete.count (inputsAt false S T)≤A.length+B.length := by
    have al := congrArg List.length a.points
    have bl := congrArg List.length b.points
    rw [List.length_map] at al bl
    simp [RimDelete.count,inputsAt,←al,←bl]
  refine ⟨n,node,dir,u,v,out,C,E,loc,_,after,F,_,_,time,peak,
    go,root,hull,valid,primed,bank,run,ok,held,equal,?_,?_,size,?_⟩
  · have bound := paid run
    simp only at bound
    omega
  · have room := go.output_size
    have bound := space run
    change peak+(inputsAt false S T).visible.length≤n.size+RimDelete.count (inputsAt false S T)+
      3*RimDelete.packetSize jobs at bound
    omega
  · simp only at fee
    have initial := cap (I:=inputsAt false S T) (d:=d) (u:=hi) (wallet:=wallet)
    omega

theorem fork_deletions (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (off : exclusive (inputsAt false S T)) (legal : Zig.Legal D m.heap (inputsAt false S T) jobs)
    (span : Span (inputsAt false S T) d lo hi)
    (actions : ∀e∈jobs,lo.1<e.point.1 ∧ e.packet=[]) :
    let I := inputsAt false S T
    let count_ := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ) (wallet : Wallet) (after : History.State) (F : Mate)
      (new_ : Wallet) (y : Point) (time peak : ℕ),
      Shield.create.Runs m n (384*count_+913) (m.size+3*count_+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Memo.Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧ Primed I wallet ∧ registers n=book loc wallet ∧
      Executes D m.heap dir u v d lo ⟨n.heap,I,C,E,loc⟩ bare wallet hi jobs after F new_ y time peak ∧
      Memo.Valid D m.heap dir u v after F ∧ Tracked after.input d lo y new_ ∧ after.input=final I jobs ∧
      384*count_+913+time+stock after.input d y new_≤5505*count_+913 ∧
      max (m.size+3*count_+4) peak≤m.size+4*count_+4 ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs ∧
      384*count_+913+time+stock after.input d y new_≤4390*(1+count_+units I jobs) := by
  have empty : RimDelete.packetSize jobs=0 := by
    clear legal
    induction jobs with
    | nil => rfl
    | cons e es ih =>
      rw [RimDelete.packetSize,(actions _ List.mem_cons_self).2,ih (fun _ m =>
        actions _ (List.mem_cons_of_mem _ m))]
      rfl
  simpa only [empty,Nat.mul_zero,Nat.add_zero] using
    fork_edits m lhs rhs a b leftReg rightReg off legal span (deletes _ actions)

end Zig.Duo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
