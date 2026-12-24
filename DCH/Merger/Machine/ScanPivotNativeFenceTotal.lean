module

public import DCH.Merger.Machine.ScanPivotNativeFenceGate
import Mathlib.Tactic

/-! The unchanged physical execution has the linear history bound across source changes and joins of visible runs. -/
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

namespace Zig.Fence
open March Memo Trim Region Glide Turn Phase Bypass
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}
theorem Gate.billed (initial : Stored D dir l r A B I start s.heap)
    (law : Law I f) (tab : Table s.heap I start f)
    (arg : s.reg 0=.ptr (start p)) (root : s.reg 9=.ptr dir)
    (packet : Packet D s.heap L (s.reg 1)) (legal : LegalReplace I d p L)
    (away : p∉I.side (!d)) (dis : exclusive target_)
    (private_ : ∀q∈L,D.base q∉[dir,l,r]) (pass : Gate I d p L) :
    ∃F j skipped t es loc time,Bypass.Receipt I d p L f F j skipped ∧
      (Bypass.algorithm d).Runs s t time (s.size+2*L.length+(fresh_).length) ∧
      (∃reg,Ready ⟨reg,s.heap⟩ I dir l r A B es) ∧
      Compact.Result D s t dir l r A B es I d p L start loc ∧ OutputOwned s t dir l r A B es ∧
      Law target_ F ∧ Table t.heap target_ loc F ∧
      time+joint target_ F≤joint I f+4042*(1+L.length+(fresh_).length) := by
  obtain ⟨F,j,skipped,t,es,loc,path,run,⟨reg,ready⟩,result,out,ok,fields⟩ :=
    Bypass.runs initial law tab arg root packet legal away dis private_
  have cost := pass.paid ready law ok legal away dis path
  exact ⟨F,j,skipped,t,es,loc,_,path,run,⟨reg,ready⟩,result,out,ok,fields,by omega⟩
open History
variable {before after : History.State} {jobs : List Request} {time peak : ℕ} {e : Request}

theorem Gate.invoked (call : Bypass.Invoked D h dir l r before e after s t i f F j skipped)
    (enter : Gate before.input e.side e.point e.packet) :
    Bypass.clock e before.input j skipped+joint after.input F≤
      joint before.input f+4051*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  have fee := enter.paid ready call.old.law call.law call.eligible.edit call.eligible.away
    call.eligible.exclusive call.receipt
  rw [call.update,Bypass.clock,Request.units,Request.output,Request.next]
  omega

def Mixed : Inputs → List Request → Prop
  | _,[] => True
  | I,e::es => Gate I e.side e.point e.packet ∧ Mixed (e.next I) es

theorem mixed (run : Bypass.Executes D h dir l r before f jobs after F time peak j skipped)
    (h : Mixed before.input jobs) :
    time+joint after.input F≤joint before.input f+4051*units before.input jobs := by
  induction run with
  | nil => simp [units]
  | cons head _ ih =>
    obtain ⟨enter,rest⟩ := h
    have fee := Gate.invoked head enter
    rw [←head.update] at rest
    have later := ih rest
    rw [units,←head.update]
    omega

variable {S T : Finset Point} {jobs : List Request}

theorem fork_mixed (m : ExtractorMove.Mem)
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
      Bypass.Executes D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare jobs after F time peak j skipped ∧
      Memo.Valid D m.heap dir u v after F ∧ after.input=final I jobs ∧
      180*count_+246+time≤3401*(1+count_+units I jobs)+150*j+350*skipped.length ∧
      (Mixed I jobs → 180*count_+246+time+joint after.input F≤4051*(1+count_+units I jobs)) ∧
      max (m.size+3*count_+4) peak ≤ m.size+3*count_+4+volume I jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs := by
  obtain ⟨n,node,dir,u,v,out,C,E,loc,go,root,hull,valid,_⟩ := create_runs m lhs rhs a b leftReg rightReg
  obtain ⟨after,F,time,peak,j,skipped,path⟩ := Bypass.sequence valid legal
  obtain ⟨ok,equal,fee,space,size⟩ := path.bounds
  refine ⟨n,node,dir,u,v,out,C,E,loc,after,F,time,peak,j,skipped,go,root,hull,valid,path,ok,equal,?_,?_,?_,size⟩
  · change time≤3401*units (inputsAt false S T) jobs+150*j+350*skipped.length at fee
    omega
  · intro pass
    have cost := mixed path pass
    change time+joint after.input F≤joint (inputsAt false S T) bare+
      4051*units (inputsAt false S T) jobs at cost
    have len : (inputsAt false S T).left.length+(inputsAt false S T).right.length≤A.length+B.length := by
      have al := congrArg List.length a.points
      have bl := congrArg List.length b.points
      rw [List.length_map] at al bl
      simp [inputsAt,←al,←bl]
    have remaining : joint (inputsAt false S T) bare≤800*(A.length+B.length) :=
      joint_cap.trans (Nat.mul_le_mul_left _ len)
    omega
  · change peak≤n.size+volume (inputsAt false S T) jobs at space
    have room := go.output_size
    omega
end Zig.Fence

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
