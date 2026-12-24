module

public import DCH.Merger.Machine.ScanPivotNativeRelayMotion
import Mathlib.Tactic

/-! Initialize the register bank immediately after the physical merger is built. Move the node handle to register 15 and retain the directory and result. -/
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

namespace Zig.Relay
open March Memo Trim Glide Region Anchor
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

def clearBank : Script 16 9 := ops [.assignment (.copy 13 15),
  .assignment (.clear 10),.assignment (.clear 11),.assignment (.clear 12),.assignment (.clear 13)]

def create : Routine 16 9 := .seq 0 Memo.create (clearBank.code 0)

def registers (n : ExtractorMove.Mem) : Fin 4 → Word :=
  fun i => n.reg (Fin.castAdd 2 (Fin.natAdd 10 i))

variable {S T : Finset Point}

theorem create_runs (m : ExtractorMove.Mem)
    (lhs : Thread m.heap l A) (rhs : Thread m.heap r B)
    (a : JoinVisibility.HullList D m.heap S A) (b : JoinVisibility.HullList D m.heap T B)
    (leftReg : m.reg 12=.ptr l) (rightReg : m.reg 15=.ptr r) :
    let I := inputsAt false S T
    let count_ := A.length+B.length
    ∃(n : ExtractorMove.Mem) (node dir u v : ℕ) (out : List Cell)
      (C E : List Cell) (loc : Point → ℕ),
      create.Runs m n (180*count_+257) (m.size+3*count_+4) ∧
      JoinLevel.Root n.heap node dir l r out ∧ JoinVisibility.HullList D n.heap (S∪T) out ∧
      Memo.Valid D m.heap dir u v ⟨n.heap,I,C,E,loc⟩ bare ∧
      registers n=book loc empty ∧ n.reg 0=head out ∧ n.reg 9=.ptr dir ∧ n.reg 15=.ptr node := by
  obtain ⟨k,node,dir,u,v,out,C,E,loc,run,root,hull,valid,hd,current,node_⟩ :=
    Memo.create_runs m lhs rhs a b leftReg rightReg
  let n := ((((k.put 15 (k.reg 13)).put 10 .nil).put 11 .nil).put 12 .nil).put 13 .nil
  have ev : clearBank.exec k=some n := rfl
  have fee : clearBank.cost=10 := by decide
  have go := Routine.seq_runs 0 run (clearBank.sound 0 ev).1
  exact ⟨n,node,dir,u,v,out,C,E,loc,go.mono (by omega) (max_le le_rfl run.output_size),
    root,hull,valid,by funext i;fin_cases i <;> rfl,hd,current,node_⟩

end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
