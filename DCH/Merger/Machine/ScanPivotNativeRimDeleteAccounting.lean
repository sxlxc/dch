module

public import DCH.Merger.Machine.ScanPivotNativeRimDeleteSequence
import Mathlib.Tactic

/-! One native merged directory admits both the unrestricted execution bound and paid mixed trajectories. -/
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

namespace Zig.RimDelete
open March Memo Trim Glide Region Anchor Relay
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}
open Rebound (potential)
open Boundary
open History
variable {S T : Finset Point}
variable {a₀ a₁ : Marks} {before after : History.State} {jobs : List Request}
  {time peak : ℕ} {e : Request}

theorem invoked (call : Invoked D h dir l r before e after s t i f wallet F new_ k j skipped)
    (live : Match wallet a₀) (enter : Motion before.input e.side e.point e.packet a₀ a₁) :
    Match new_ a₁ ∧ clock e before.input k j skipped+potential after.input F new_ a₁≤
      potential before.input f wallet a₀+9205*e.units before.input := by
  obtain ⟨_,_,ready,_⟩ := call.old.ordinary.resident.1.expose
  obtain ⟨held,fee⟩ := combined call.receipt ready call.old.law call.ready call.eligible.edit
    call.eligible.away call.eligible.exclusive live enter
  rw [call.update,clock,Request.units,Request.next]
  exact ⟨held,by omega⟩

def Through : Marks → Inputs → List Request → Marks → Prop
  | a,_,[],b => a=b
  | a,I,e::es,b => ∃mid,Motion I e.side e.point e.packet a mid ∧ Through mid (e.next I) es b

theorem mixed (run : Executes D h dir l r before f wallet jobs after F new_ time peak k j skipped)
    (live : Match wallet a₀) (h : Through a₀ before.input jobs a₁) :
    Match new_ a₁ ∧ time+potential after.input F new_ a₁≤potential before.input f wallet a₀+
      9205*units before.input jobs := by
  induction run generalizing a₀ with
  | nil => obtain rfl : a₀=a₁ := h;exact ⟨live,by simp [units]⟩
  | cons head _ ih =>
    obtain ⟨mid,enter,rest⟩ := h
    obtain ⟨held,fee⟩ := invoked head live enter
    rw [←head.update] at rest
    obtain ⟨done_,later⟩ := ih held rest
    rw [units,←head.update]
    exact ⟨done_,by omega⟩


theorem fork_mixed (m : ExtractorMove.Mem)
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
      180*count_+257+time≤5685*(1+count_+units I jobs)+180*k+150*j+500*skipped.length ∧
      (∀b, Through cold I jobs b → Match new_ b ∧
        180*count_+257+time+potential after.input F new_ b≤9205*(1+count_+units I jobs)) ∧
      max (m.size+3*count_+4) peak ≤ m.size+3*count_+4+volume I jobs ∧
      after.heap.keys.card+2*jobs.length=n.size+volume I jobs := by
  obtain ⟨n,node,dir,u,v,out,C,E,loc,go,root,hull,valid,bank,_⟩ :=
    Relay.create_runs m lhs rhs a b leftReg rightReg
  obtain ⟨after,F,new_,time,peak,k,j,skipped,path⟩ := sequence valid Relay.Valid.empty legal
  obtain ⟨ok,held,equal,fee,space,size⟩ := path.bounds
  refine ⟨n,node,dir,u,v,out,C,E,loc,after,F,new_,time,peak,k,j,skipped,
    go,root,hull,valid,bank,path,ok,held,equal,?_,?_,?_,size⟩
  · change time≤5685*units (inputsAt false S T) jobs+180*k+150*j+500*skipped.length at fee
    omega
  · intro b' screened
    obtain ⟨done_,cost⟩ := mixed path (show Match empty cold from fun _ => rfl) screened
    refine ⟨done_,?_⟩
    change time+potential after.input F new_ b'≤potential (inputsAt false S T) bare empty cold+
      9205*units (inputsAt false S T) jobs at cost
    have len : (inputsAt false S T).left.length+(inputsAt false S T).right.length≤A.length+B.length := by
      have al := congrArg List.length a.points
      have bl := congrArg List.length b.points
      rw [List.length_map] at al bl
      simp [inputsAt,←al,←bl]
    have remaining : potential (inputsAt false S T) bare empty cold≤2840*(A.length+B.length) := by
      rw [Rebound.potential,Boundary.initial];omega
    omega
  · change peak≤n.size+volume (inputsAt false S T) jobs at space
    have room := go.output_size
    omega


end Zig.RimDelete

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
