module

public import DCH.Merger.Machine.ScanPivotNativeRelayReplay
import Mathlib.Tactic

/-! The machine tests the right guard's owner after the prepass. It copies the same-owner guard and reads its contact with one field access. -/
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

def wipe : Wide := ops [.assignment (.clear 10),.assignment (.clear 11),
  .assignment (.clear 12),.assignment (.clear 13)]
def record (d : Bool) : Wide := .seq (assign (.copy 4 (key d))) (load 4 7 (value d))

theorem wipe_exec (s : Local) (loc : Point→ℕ) (w : Wallet) :
    wipe.exec (enter s loc w)=some (enter s loc empty) := by
  simp only [wipe,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Option.some.injEq]
  refine same_store ?_ rfl
  intro i
  fin_cases i <;> rfl

theorem record_exec (s : Local) (d : Bool) (wallet : Wallet) (tab : Table s.heap I loc f)
    (vis : y∈I.visible) (arg : s.reg 4=.ptr (loc y)) (pair : f y=some x) :
    (record d).exec (enter s loc wallet)=some (enter s loc (renew wallet d y x)) := by
  have hit := tab.row _ (upperVertices_subset _ (mem_upperChain.mp vis))
  rw [pair] at hit
  obtain ⟨row,lk,eq⟩ := fetch hit
  let m := (enter s loc wallet).put (key d) (s.reg 4)
  have ready : (assign (.copy 4 (key d)) : Wide).exec (enter s loc wallet)=some m := rfl
  have at_ : m.reg 4=.ptr (loc y) := by cases d <;> exact arg
  have step : (load 4 7 (value d)).exec m=some (m.put (value d) (.ptr (loc x))) := by
    have h : m.heap=s.heap := rfl
    simp [load,Script.exec,Atom.exec,at_,h,lk,eq,Publish.encode]
  simp only [record,Script.exec,ready,Option.bind_some,step,Option.some.injEq]
  refine same_store ?_ rfl
  intro i
  cases d <;> fin_cases i <;> first |rfl|exact arg

def save (d : Bool) : Routine 14 9 :=
  .seq 0 (((inspectRight d).code 0).bank 4)
    (.branch (.equal 2 3) (wipe.code 0) ((record d).code 0))

inductive Saved (I : Inputs) (d : Bool) (right : List Point) (f : Mate) (wallet : Wallet) :
    Wallet → Prop
  | end_ (other : ¬Same I d right) : Saved I d right f wallet empty
  | next {y x : Point} (pos : y∈right.head?) (high : y∈I.side d)
      (hit : f y=some x) (le : x.1≤y.1) : Saved I d right f wallet (renew wallet d y x)

theorem save_runs (init : Stored D dir l r A B I loc s.heap)
    (tab : Table s.heap I loc f) (arg : s.reg 0=.ptr (loc p)) (cut : I.visible=left++p::right)
    (path : Saved I d right f wallet new_) :
    ∃t,(save d).Runs (enter s loc wallet) (enter t loc new_) 40 s.size ∧
      t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 := by
  obtain ⟨b,ev,eq,keep,pkt,root,high,test⟩ := inspectRight_exec d init arg cut
  have start := Routine.bank_runs _ (book loc wallet) (((inspectRight d).sound 0 ev).1)
  have flag : (Comparison.equal 2 3).target (enter b loc wallet) = some (decide (¬Same I d right)) := test
  have fee : (inspectRight d).cost≤28 := by cases d <;> decide
  have size : (enter b loc wallet).size=s.size := by change b.size=s.size;simp [Store.size,eq]
  cases path with
  | end_ other =>
    rw [decide_eq_true other] at flag
    have act := Routine.branch_runs (Q:=(record d).code 0) flag (wipe.sound 0 (wipe_exec b loc wallet)).1
    have unit : wipe.cost=8 := by decide
    exact ⟨b,(Routine.seq_runs 0 start act).mono (by omega) (by simp [size]),eq,keep,pkt,root⟩
  | @next y x pos own hit le =>
    rw [decide_eq_false (not_not.mpr (show Same I d right from ⟨_,pos,own⟩))] at flag
    rw [show right.head?=some y from pos] at high
    have written := record_exec b d wallet (eq ▸ tab) (advance_guard cut pos).1 high hit
    have act := Routine.branch_runs (P:=wipe.code 0) flag ((record d).sound 0 written).1
    have unit : (record d).cost=3 := by cases d <;> decide
    exact ⟨b,(Routine.seq_runs 0 start act).mono (by omega) (by simp [size]),eq,keep,pkt,root⟩

end Zig.Relay

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
