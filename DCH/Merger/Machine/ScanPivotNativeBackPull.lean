module

public import DCH.Merger.Machine.ScanPivotNativeBackPack
import Mathlib.Tactic

/-! Walk backward and save the resulting contact in the same four-register bank. All predecessor tests, including termination, are charged. -/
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

namespace Zig.Back
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet mid_ new_ : Wallet}

def undo (d : Bool) : Wide := ops [
  .assignment (.copy 1 7),.assignment (.copy (key d) 0),.assignment (.copy (value d) 1),
  .assignment (.copy 7 (key d)),.assignment (.copy 4 (value d))]

def back (s t : Local) : Local := ((t.put 7 (t.reg 1)).put 0 (s.reg 0)).put 1 (s.reg 1)

theorem undo_exec (d : Bool) (s : Local) (wallet : Wallet)
    (cur : t.reg 1=.ptr (loc y)) (at_ : t.reg 4=.ptr (loc x)) :
    (undo d).exec (t.extend (reserve s loc wallet d))=
      some (Relay.enter (back s t) loc (renew wallet d y x)) := by
  simp only [undo,ops,Script.exec,Atom.exec,Assignment.eval,Option.bind_some,Option.some.injEq]
  refine same_store ?_ rfl
  intro i
  cases d <;> fin_cases i <;> first |rfl|exact cur|exact at_

theorem tag_exec (args : Zig.Args t loc [] R y) :
    ∃b,Memo.tag.exec t=some b ∧ b.heap=t.heap ∧ b.reg 9=t.reg 9 ∧
      b.reg 1=.ptr (loc y) ∧ b.reg 4=.ptr (loc (target R y)) := by
  cases eq : R.getLast? with
  | none =>
    have check : (Comparison.equal 4 0).target t=some true := by
      simp [Comparison.target,args.cand,eq,args.zero,Publish.encode]
    refine ⟨t.put 4 (t.reg 1),by rw [Memo.tag,Script.exec,check];rfl,rfl,rfl,args.cur,?_⟩
    simp [Store.put,args.cur,target,eq]
  | some x =>
    have check : (Comparison.equal 4 0).target t=some false := by
      simp [Comparison.target,args.cand,eq,args.zero,Publish.encode]
    exact ⟨t,by rw [Memo.tag,Script.exec,check];rfl,rfl,rfl,args.cur,
      by simp [args.cand,target,eq,Publish.encode]⟩

def pull (d : Bool) : Routine 14 9 :=
  .seq 0 ((pack d).code 0)
    (.seq 0 ((Routine.seq 0 Memo.seek (Memo.tag.code 0)).bank 4) ((undo d).code 0))

theorem pull_runs (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (tab : Table s.heap I loc f) (vu : u∈I.visible)
    (hit : wallet d=some (u,target P u)) (head_ : Head I (!d) u P)
    (path : Retreat I arc right (!d) Q y P R skipped) (next_ : s.reg 4=.ptr (loc y)) :
    ∃t,(pull d).Runs (Relay.enter s loc wallet)
        (Relay.enter t loc (renew wallet d y (target R y))) (214+180*skipped.length) s.size ∧
      t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 := by
  let a := staged s (Publish.encode loc P.getLast?)
  have start := ((pack d).sound 0 (pack_exec d s tab vu hit head_)).1
  have args : Zig.Args a loc [] P y := ⟨rfl,next_,rfl,rfl⟩
  obtain ⟨b,run,eq,held,done_⟩ := seek_runs (s:=a) path st heap args rfl
  obtain ⟨c,ev,same,saved,cur,at_⟩ := tag_exec done_
  have last := ((undo d).sound 0 (undo_exec d s wallet cur at_)).1
  have body := Routine.seq_runs 0 run (Memo.tag.sound 0 ev).1
  have act := Routine.seq_runs 0 start (Routine.seq_runs 0 (Routine.bank_runs _ (reserve s loc wallet d) body) last)
  have fee : (pack d).cost+1+(180+1+Memo.tag.cost+1+(undo d).cost)≤214 := by
    cases d <;> decide +kernel
  refine ⟨_,act.mono (by omega) ?_,same.trans eq,rfl,rfl,saved.trans held.far_⟩
  change max s.size (max (max s.size b.size) c.size)≤s.size
  have sb : b.size=s.size := congrArg Finset.card (congrArg Finmap.keys eq)
  have sc : c.size=b.size := by simp [Store.size,same]
  simp [sb,sc]

end Zig.Back

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
