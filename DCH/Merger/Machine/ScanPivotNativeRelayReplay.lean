module

public import DCH.Merger.Machine.ScanPivotNativeRelayBank
import Mathlib.Tactic

/-! Restore a saved reciprocal pair by detaching conflicting entries. The guard pointer, packet head and directory survive the replay. -/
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

def reset : Small := ops [.assignment (.copy 5 0),.assignment (.copy 6 1)]

def install (d : Bool) : Routine 14 9 :=
  .seq 0 ((pick d).code 0) (Routine.seq 0 (pairOff.code 0) (reset.code 0) |>.bank 4)

def replay (d : Bool) : Routine 14 9 :=
  .seq 0 ((assign (.clear 3) : Small).code 0 |>.bank 4)
    (.branch (.equal 3 (key d)) (.skip 14 9) (install d))

theorem install_runs (s : Local) (valid : Valid I wallet) (old : Law I f)
    (tab : Table s.heap I loc f) (hit : wallet d=some (y,x)) :
    ∃t,(install d).Runs (enter s loc wallet) (enter t loc wallet) 60 s.size ∧
      Installed s t I loc (revive f wallet d) := by
  have h := valid _ _ _ hit
  obtain ⟨b,ev,keep,frame,book'⟩ := pair_exec (s:=hand s loc y x) old tab h.2.2
    (upperVertices_subset _ (mem_upperChain.mp h.1.2)) rfl rfl rfl
  let t := (b.put 0 (b.reg 5)).put 1 (b.reg 6)
  have done_ : reset.exec b=some t := rfl
  have step := Routine.seq_runs 0 (pairOff.sound 0 ev).1 (reset.sound 0 done_).1
  have go := Routine.seq_runs 0 ((pick d).sound 0 (pick_exec s loc hit)).1
    (Routine.bank_runs _ (book loc wallet) step)
  have bound : (pick d).cost+1+(pairOff.cost+1+reset.cost)≤60 := by cases d <;> decide +kernel
  have size : b.size=s.size := congrArg Finset.card frame.size
  refine ⟨t,go.mono bound ?_,keep 5 (by decide),keep 6 (by decide),keep 9 (by decide),frame,?_⟩
  · change max s.size (max s.size b.size)≤s.size
    simp [size]
  · unfold revive
    rw [hit]
    exact book'

theorem replay_runs (s : Local) (d : Bool) (valid : Valid I wallet) (old : Law I f)
    (tab : Table s.heap I loc f) :
    ∃t,(replay d).Runs (enter s loc wallet) (enter t loc wallet) 63 s.size ∧
      Installed s t I loc (revive f wallet d) := by
  let b := s.put 3 .nil
  let clear := (assign (.clear 3) : Small).code 0
  have go : (clear.bank 4).Runs (enter s loc wallet) (enter b loc wallet) 1 s.size :=
    clear.bank_runs (book loc wallet) ((assign (.clear 3) : Small).sound 0 (s:=s) (t:=b) rfl).1
  have test : (enter b loc wallet).reg 3=.nil := rfl
  cases eq : wallet d with
  | none =>
    have flag : (Comparison.equal 3 (key d)).target (enter b loc wallet)=some true := by
      simp [Comparison.target,test,by_key,eq,Publish.encode]
    have act := Routine.branch_runs (Q:=install d) flag (Routine.skip_runs (enter b loc wallet))
    refine ⟨b,(Routine.seq_runs 0 go act).mono (by decide) (by change max s.size (max s.size s.size)≤s.size;simp),
      rfl,rfl,rfl,Writes.refl _,?_⟩
    unfold revive
    rw [eq]
    exact tab
  | some pair =>
    obtain ⟨y,x⟩ := pair
    have flag : (Comparison.equal 3 (key d)).target (enter b loc wallet)=some false := by
      simp [Comparison.target,test,by_key,eq,Publish.encode]
    obtain ⟨t,body,res⟩ := install_runs b valid old (show Table b.heap I loc f from tab) eq
    have act := Routine.branch_runs (P:=.skip 14 9) flag body
    exact ⟨t,(Routine.seq_runs 0 go act).mono (by decide) (by change max s.size (max s.size s.size)≤s.size;simp),
      res.pivot_,res.packet,res.root,res.frame,res.table⟩

end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
