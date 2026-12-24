module

public import DCH.Merger.Machine.ScanPivotNativeShieldSeed
import Mathlib.Tactic

/-! A single 16-register creator builds the heap, computes one protected interval per input and restores the initial output head and node handle. -/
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

open Handoff (wide same16)
def prime : Routine 16 9 := .seq 0 ((assign (.copy 0 14)).code 0)
  (.seq 0 (seed.bank 2) ((assign (.copy 14 0)).code 0))

def create : Routine 16 9 := .seq 0 Relay.create prime

theorem primed_run {m : ExtractorMove.Mem} (init : Stored D dir l r A B I loc m.heap)
    (off : exclusive I) (root : m.reg 9=.ptr dir) (bank : registers m=book loc empty) :
    ∃n wallet,prime.Runs m n (655+204*RimDelete.count I) m.size ∧
      n.heap=m.heap ∧ n.reg 0=m.reg 0 ∧ n.reg 9=.ptr dir ∧ n.reg 15=m.reg 15 ∧
      registers n=book loc wallet ∧ Primed I wallet := by
  let s : Local := ⟨fun i => m.reg (Fin.castAdd 2 (Fin.castAdd 4 i)),m.heap⟩
  let e : Handoff.Extra := ![m.reg 0,m.reg 15]
  have eq : m.put 14 (m.reg 0)=wide s loc empty e := by
    refine same16 ?_ rfl
    intro j
    fin_cases j <;> first |rfl|exact congrFun bank 0|exact congrFun bank 1|exact congrFun bank 2|exact congrFun bank 3
  have entry : (assign (.copy 0 14) : Script 16 9).exec m=some (wide s loc empty e) := congrArg some eq
  obtain ⟨t,wallet,go,heap,dir_,ready⟩ := seed_runs (s:=s) init off root
  let n := (wide t loc wallet e).put 0 (m.reg 0)
  have exit_ : (assign (.copy 14 0) : Script 16 9).exec (wide t loc wallet e)=some n := rfl
  have act := Routine.seq_runs 0 ((assign (.copy 0 14)).sound 0 entry).1
    (Routine.seq_runs 0 (Routine.bank_runs _ e go) ((assign (.copy 14 0)).sound 0 exit_).1)
  have size : (wide t loc wallet e).size=m.size := congrArg Finset.card (congrArg Finmap.keys heap)
  refine ⟨n,wallet,act.mono ?_ ?_,heap,rfl,dir_,rfl,?_,ready⟩
  · rw [show (assign (.copy 0 14) : Script 16 9).cost=1 by decide,
      show (assign (.copy 14 0) : Script 16 9).cost=1 by decide];omega
  · rw [size,show s.size=m.size from rfl];simp
  · funext i;fin_cases i <;> rfl

variable {S T : Finset Point}

theorem create_runs (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r)
    (off : exclusive (inputsAt false S T)) :
    let I := inputsAt false S T
    let count_ := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ) (wallet : Wallet),
      create.Runs m n (384*count_+913) (m.size+3*count_+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Memo.Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧
      Primed I wallet ∧ registers n=book loc wallet ∧
      n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ n.reg 15=.ptr node := by
  obtain ⟨z,node,dir,u,v,out,C,E,loc,run,root,hull,valid,bank,hd,current,node_⟩ :=
    Relay.create_runs m lhs rhs a b leftReg rightReg
  obtain ⟨n,wallet,go,heap,keep,at_,saved,loaded_,prime_⟩ :=
    primed_run valid.ordinary.resident off current bank
  have len : RimDelete.count (inputsAt false S T)≤A.length+B.length := by
    have al := congrArg List.length a.points
    have bl := congrArg List.length b.points
    rw [List.length_map] at al bl
    simp [RimDelete.count,inputsAt,←al,←bl]
  exact ⟨n,node,dir,u,v,out,C,E,loc,wallet,(Routine.seq_runs 0 run go).mono (by simp only;omega)
    (max_le le_rfl run.output_size),heap ▸ root,heap ▸ hull,by rw [heap];exact valid,prime_,loaded_,
    keep.trans hd,at_,saved.trans node_⟩

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
