module

public import DCH.Merger.Machine.ScanPivotNativeStrideMove
import Mathlib.Tactic

/-! Run the interior jump test only for a same-source successor. Both branches read actual rows and leave the reciprocal table installed. -/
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

namespace Zig.Stride
open March Memo Trim Glide Region Anchor Relay
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point} {wallet new_ : Wallet}

def decideJump (d : Bool) : Routine 14 9 :=
  .seq 0 ((loadKey d).code 0) ((test.code 0).bank 4)
def attempt (d : Bool) : Routine 14 9 :=
  .seq 0 (decideJump d)
    (.branch (.equal 3 0) (leap d) ((Anchor.prepass d).bank 4))
def prepass (d : Bool) : Routine 14 9 :=
  .seq 0 (((inspectRight d).code 0).bank 4)
    (.branch (.equal 2 3) ((Anchor.prepass d).bank 4) (attempt d))

theorem decide_runs (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (valid : Relay.Valid I wallet) (vis : p∈I.visible)
    (arg : s.reg 0=.ptr (loc p))
    (incoming : FingerTree.Code.read s.heap (loc p) 5=some (Publish.encode loc (mixed I left.getLast? p))) :
    ∃t,(decideJump d).Runs (Relay.enter s loc wallet) (Relay.enter t loc wallet) 40 s.size ∧
      t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 4=s.reg 4 ∧ t.reg 9=s.reg 9 ∧
      (Comparison.equal 3 0).target (Relay.enter t loc wallet)=some (decide (Jump I d left p wallet)) := by
  let b := s.put 5 (Publish.encode loc ((wallet d).map Prod.fst))
  have head := ((loadKey d).sound 0 (loadKey_exec s loc wallet d)).1
  obtain ⟨t,ev,eq,a,b',c,_,e,flag⟩ := test_exec (s:=b) (d:=d) st heap valid vis arg rfl incoming
  have go := Routine.seq_runs 0 head (Routine.bank_runs _ (book loc wallet) (test.sound 0 ev).1)
  have bound : (loadKey d).cost+1+test.cost≤40 := by cases d <;> decide
  refine ⟨t,go.mono bound (by change max s.size s.size≤s.size;simp),eq,a,b',c,e,?_⟩
  have same : (Comparison.equal 3 0).target (Relay.enter t loc wallet)=(Comparison.equal 3 0).target t := rfl
  rw [same,flag]
  congr 1
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq]; rfl)

theorem Move.runs (mv : Move I d p left right f wallet F j) (valid : Relay.Valid I wallet)
    (init : Stored D dir l r A B I loc s.heap) (law : Law I f) (tab : Table s.heap I loc f)
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir)
    (hp : p∈I.side d) (dis : exclusive I) (cut : I.visible=left++p::right) :
    ∃t,(prepass d).Runs (Relay.enter s loc wallet) (Relay.enter t loc wallet) (422+150*j) s.size ∧
      Installed s t I loc F := by
  obtain ⟨b,ev,eq,keep,pkt,dir_,next_,flag⟩ := inspectRight_exec d init arg cut
  have age : b.size=s.size := by simp [Store.size,eq]
  have fee : (inspectRight d).cost≤28 := by cases d <;> decide
  have go := Routine.bank_runs _ (book loc wallet) ((inspectRight d).sound 0 ev).1
  have test : (Comparison.equal 2 3).target (Relay.enter b loc wallet)=some (decide (¬Same I d right)) := flag
  have sz : (Relay.enter b loc wallet).size=b.size := rfl
  have sb : (b.extend (book loc wallet)).size=b.size := rfl
  by_cases h : Same I d right
  · rw [decide_eq_false (not_not.mpr h)] at test
    obtain ⟨reg,v⟩ := init.1.index
    have st : Staged ⟨reg,s.heap⟩ I dir l r A B loc I.visible :=
      ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
        v.privateHeaders,v.refs,fun _ _ => id⟩
    have vp : p∈I.visible := by simp [cut]
    have link : FingerTree.Code.read b.heap (loc p) 5=some (Publish.encode loc (mixed I left.getLast? p)) :=
      eq ▸ (incoming_iff.mp init.1.bridges _ _ _ cut)
    obtain ⟨c,first,eq',keep',pkt',high,dir',choose_⟩ :=
      decide_runs (s:=b) (d:=d) st eq valid vp (keep.trans arg) link
    have sc : c.size=s.size := by simp [Store.size,eq',eq]
    have size : (Relay.enter c loc wallet).size=c.size := rfl
    have heap := eq'.trans eq
    have ha := keep'.trans keep
    have hd := dir'.trans dir_
    have hpkt := pkt'.trans pkt
    cases mv with
    | regular no path =>
      rw [decide_eq_false (no h)] at choose_
      obtain ⟨t,body,res⟩ := path.runs (s:=c) (heap ▸ init) law (heap ▸ tab)
        (ha.trans arg) (hd.trans root) hp dis cut
      have act := Routine.branch_runs (P:=Stride.leap d) choose_ (Routine.bank_runs _ (book loc wallet) body)
      have run := Routine.seq_runs 0 go (Routine.branch_runs (P:=(Anchor.prepass d).bank 4) test
        (Routine.seq_runs 0 first act))
      exact ⟨t,run.mono (by omega) (by simp [size,sb,age,sc]),
        res.pivot_.trans ha,res.packet.trans hpkt,res.root.trans hd,heap ▸ res.frame,res.table⟩
    | @leap u x y R j at_ side nil_ hit lt path =>
      have true_ : Jump I d left p wallet := ⟨nil_,_,_,hit,lt⟩
      rw [decide_eq_true true_] at choose_
      obtain ⟨vy,step⟩ := advance_guard cut at_
      obtain ⟨hu,vu⟩ := (valid _ _ _ hit).1
      have cursor_ := initial_cursor dis law hu side vu vy (lt.trans step)
      have next : c.reg 4=.ptr (loc y) := by rw [high,next_,show right.head?=some y from at_];rfl
      obtain ⟨t,body,res⟩ := leap_runs st heap law (heap ▸ tab) (ha.trans arg) (hd.trans root)
        next hit vu vy cursor_ path
      have act := Routine.branch_runs (Q:=(Anchor.prepass d).bank 4) choose_ body
      have run := Routine.seq_runs 0 go (Routine.branch_runs (P:=(Anchor.prepass d).bank 4) test
        (Routine.seq_runs 0 first act))
      exact ⟨t,run.mono (by omega) (by simp [size,sb,age,sc]),
        res.pivot_.trans ha,res.packet.trans hpkt,res.root.trans hd,heap ▸ res.frame,res.table⟩
  · rw [decide_eq_true h] at test
    cases mv with
    | leap at_ side => exact False.elim (h ⟨_,at_,side⟩)
    | regular _ path =>
      obtain ⟨t,body,res⟩ := path.runs (s:=b) (eq ▸ init) law (eq ▸ tab)
        (keep.trans arg) (dir_.trans root) hp dis cut
      have act := Routine.branch_runs (Q:=attempt d) test (Routine.bank_runs _ (book loc wallet) body)
      exact ⟨t,(Routine.seq_runs 0 go act).mono (by omega) (by simp [sz,age]),
        res.pivot_.trans keep,res.packet.trans pkt,res.root.trans dir_,eq ▸ res.frame,res.table⟩

end Zig.Stride

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
