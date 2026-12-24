module

public import DCH.Merger.Machine.ScanPivotNativeShieldAcross
import Mathlib.Tactic

/-! A physical constant-time guard test, driven by the request locator and the active input flag. -/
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

def gather : Small := .seq (load 0 1 5) (assign (.clear 6))
def disabled : Small := ops [.assignment (.clear 6),.assignment (.copy 0 8)]
def enabled (d : Bool) : Routine 14 9 :=
  .seq 0 (gather.code 0 |>.bank 4) (.seq 0 ((grab d).code 0) ((probe d).code 0 |>.bank 4))
def gate (d : Bool) : Routine 14 9 :=
  .seq 0 ((inspectRight d).code 0 |>.bank 4)
    (.branch (.equal 2 3) (disabled.code 0 |>.bank 4) (enabled d))

theorem enabled_runs (initial : Stored D dir l r A B I loc s.heap)
    (law : Law I f) (tab : Table s.heap I loc f) (valid : Relay.Valid I wallet)
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir)
    (cut : I.visible=left++p::y::right) (side : y∈I.side d) (high : s.reg 4=.ptr (loc y)) :
    ∃t,(enabled d).Runs (Relay.enter s loc wallet) (Relay.enter t loc wallet) 210 s.size ∧
      t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 ∧
      (Comparison.equal 6 8).target (Relay.enter t loc wallet)=some (decide (Enable I d left (y::right) f wallet)) := by
  obtain ⟨reg,v⟩ := initial.1.index
  let w : Memory := ⟨reg,s.heap⟩
  have st : Staged w I dir l r A B loc I.visible :=
    ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
      v.privateHeaders,v.refs,fun _ _ => id⟩
  have links := initial.1.neighbors
  rw [cut,List.map_append,List.map_cons] at links
  have read : FingerTree.Code.read s.heap (loc p) 1=some (Publish.encode loc left.getLast?) := by
    simpa [name,Publish.encode,Option.map_map,Function.comp_def] using links.guards.1
  let b := s.put 5 (Publish.encode loc left.getLast?)
  let c := b.put 6 .nil
  have first : (load 0 1 5).exec s=some b := load_exec arg read
  have front : gather.exec s=some c := by rw [gather,Script.exec,first];rfl
  let z := loaded c loc wallet d
  have args : Site z loc left y w (loc p) dir := ⟨rfl,arg,high,rfl,rfl,root⟩
  obtain ⟨t,body,frame,test⟩ := probe_exec st cut side args valid law tab rfl rfl
  have run := Routine.seq_runs 0 (Routine.bank_runs _ (book loc wallet) (gather.sound 0 front).1)
    (Routine.seq_runs 0 ((grab d).sound 0 (grab_exec c loc wallet d)).1
      (Routine.bank_runs _ (book loc wallet) ((probe d).sound 0 body).1))
  have cap : gather.cost+1+((grab d).cost+1+(probe d).cost)≤210 := by cases d <;> decide +kernel
  refine ⟨t,run.mono cap (by change max s.size (max s.size s.size)≤s.size;simp),
    frame.heap,frame.arg,frame.pkt,frame.root,?_⟩
  change (Comparison.equal 6 8).target t=_
  simp [Comparison.target,frame.zero,args.zero,←test,eq_comm]

theorem gate_runs (initial : Stored D dir l r A B I loc s.heap)
    (law : Law I f) (tab : Table s.heap I loc f) (valid : Relay.Valid I wallet)
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir)
    (cut : I.visible=left++p::right) (d : Bool) :
    ∃t,(gate d).Runs (Relay.enter s loc wallet) (Relay.enter t loc wallet) 220 s.size ∧
      t.heap=s.heap ∧ t.reg 0=s.reg 0 ∧ t.reg 1=s.reg 1 ∧ t.reg 9=s.reg 9 ∧
      (Comparison.equal 6 8).target (Relay.enter t loc wallet)=some (decide (Test I d p f wallet)) := by
  obtain ⟨b,ev,eq,keep,pkt,dir_,next_,flag⟩ := inspectRight_exec d initial arg cut
  have first := Routine.bank_runs _ (book loc wallet) ((inspectRight d).sound 0 ev).1
  have fee : (inspectRight d).cost+1+(1+210)≤220 := by cases d <;> decide +kernel
  have size : b.size=s.size := by simp [Store.size,eq]
  have test : (Comparison.equal 2 3).target (Relay.enter b loc wallet)=some (decide (¬Same I d right)) := flag
  have iff_ : Test I d p f wallet ↔ Enable I d left right f wallet := by
    constructor
    · rintro ⟨_,_,other,out⟩
      obtain ⟨rfl,rfl⟩ := same_position cut other
      exact out
    · exact fun h => ⟨_,_,cut,h⟩
  by_cases on : Same I d right
  · rw [decide_eq_false (not_not.mpr on)] at test
    obtain ⟨y,pos,side⟩ := on
    obtain ⟨right,rfl⟩ := List.head?_eq_some_iff.mp pos
    obtain ⟨t,body,h,a,b',c,result⟩ := enabled_runs (s:=b) (eq ▸ initial) law (eq ▸ tab)
      valid (keep.trans arg) (dir_.trans root) cut side next_
    have act := Routine.branch_runs (P:=disabled.code 0 |>.bank 4) test body
    refine ⟨t,(Routine.seq_runs 0 first act).mono (by omega)
      (by change max s.size (max b.size b.size)≤s.size;omega),h.trans eq,a.trans keep,
      b'.trans pkt,c.trans dir_,?_⟩
    simpa only [iff_] using result
  · rw [decide_eq_true on] at test
    have miss : ¬Test I d p f wallet := by
      rw [iff_];rintro ⟨_,pos,high,_⟩;exact on ⟨_,pos,high⟩
    let t := (b.put 6 .nil).put 8 (b.reg 0)
    have run := Routine.bank_runs _ (book loc wallet) (disabled.sound 0 (s:=b) (t:=t) rfl).1
    have act := Routine.branch_runs (Q:=enabled d) test run
    refine ⟨t,(Routine.seq_runs 0 first act).mono (by rw [show disabled.cost=4 by decide];omega)
      (by change max s.size (max b.size b.size)≤s.size;omega),eq,keep,pkt,dir_,?_⟩
    change (Comparison.equal 6 8).target t=_
    simp [Comparison.target,t,Store.put,keep,arg,miss]

end Zig.Shield

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
