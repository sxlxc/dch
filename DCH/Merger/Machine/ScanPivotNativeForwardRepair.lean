module

public import DCH.Merger.Machine.ScanPivotNativeForwardBoot
import Mathlib.Tactic

/-! Execute both scans and install the bridge on the same heap. Restore the guard and directory from the retained predecessor handle. -/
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

namespace Zig.Forward
open March Trim
open Glide (follow follow_start)
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

variable {Z C : List Point}

def finish_ : Small := .seq settle (.seq (assign (.copy 9 4)) (load 4 8 9))

theorem finish_exec (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (dis : exclusive J) (cut : J.visible=left++(W++Z)++right)
    (prior : left.getLast?=some b) (own : b∈J.side (!d)) (same : ∀q∈W,q∈J.side (!d))
    (other : ∀q∈Z,q∈J.side d) (blank : Blank w.heap loc (W++Z))
    (nil_ : s.reg 0=.nil) (cur : s.reg 1=Publish.encode loc Z.head?)
    (pick : Z≠[] → s.reg 4=Publish.encode loc (b::W).getLast?) (hold : s.reg 9=.ptr (loc b)) :
    ∃t,finish_.exec s=some t ∧ Zig.Wired w.heap t.heap J loc (W++Z) ∧
      t.reg 0=.nil ∧ t.reg 4=.ptr (loc b) ∧ t.reg 5=s.reg 5 ∧ t.reg 9=.ptr dir := by
  obtain ⟨h,ev,wire⟩ := settle_exec st heap dis cut prior own same other blank nil_ cur pick
  let m := ({s with heap:=h} : Local).put 4 (s.reg 9)
  have vis : b∈J.visible := cut ▸ List.mem_append_left _
    (List.mem_append_left _ (List.mem_of_getLast? prior))
  have field := (wire.frame (loc b) 8 (.inl (by decide))).trans (st.refs _ (st.mem_visible vis)).2.2.1
  have last : (load 4 8 9).exec m=some (m.put 9 (.ptr dir)) := load_exec hold field
  refine ⟨m.put 9 (.ptr dir),?_,wire,nil_,hold,rfl,rfl⟩
  have copy : (assign (.copy 9 4)).exec {s with heap:=h}=some m := rfl
  simp only [finish_,Script.exec,ev,Option.bind_some,copy,last]

def repair (d : Bool) : Routine 10 9 := .seq 0 ((begin_ d).code 0)
  (.seq 0 (search d) (finish_.code 0))

theorem repair_runs (up : Updated D d a w I dir l r A B es p L pre old post xs loc)
    (snap : Snapshot D h w dir l r first_ second_ I d p L left right loc)
    (ok : I.Legal) (legal : LegalReplace I d p L) (away : p∉I.side (!d))
    (missing : p∉(target_).points) (dis : exclusive target_)
    (view : Tie.Cut I d p L U V) (before : pre.map Cell.point=U)
    (gate : Gate I d left right)
    (order : Split.Ordered target_ (!d) (editedEnds I target_ right)) :
    ∃n : Memory,(repair d).Runs ⟨w.regs,w.heap⟩ ⟨n.regs,n.heap⟩
      (960+304*(L.length+(fresh_).length)) w.heap.keys.card ∧ Repaired w n target_ loc := by
  obtain ⟨b,W,Z,C,R,prior,part,site,candidates,low,high⟩ :=
    arrange ok legal dis snap.old view snap.now gate order
  have blank : Blank w.heap loc (W++Z) := part ▸ blank_after snap legal (Glide.was_exclusive away dis) gate.2
  have cut : (target_).visible=left++(W++Z)++right.tail :=
    by simp only [←part,editedEnds,snap.now,List.append_assoc,split_first]
  have arg : w.regs 4=.ptr (loc b) := by rw [snap.lo,prior];rfl
  obtain ⟨s,begin,at_,eq,keep,orig⟩ := begin_exec up view before arg
  rw [candidates] at at_
  obtain ⟨t,go,f,cur,pick⟩ := search_runs snap.staged eq dis site at_
  obtain ⟨v,done_,wire,zero,lo,hi,root⟩ := finish_exec snap.staged (f.heap.trans eq) dis cut prior
    site.old site.initial site.later blank (f.nil_.trans at_.nil_) cur pick (f.first.trans orig)
  have act := Routine.seq_runs 0 ((begin_ d).sound 0 begin).1
    (Routine.seq_runs 0 go (finish_.sound 0 done_).1)
  rw [f.size,show s.size=w.heap.keys.card by simp [Store.size,eq]] at act
  have fee : (begin_ d).cost+finish_.cost≤46 := by cases d <;> decide +kernel
  refine ⟨⟨v.reg,v.heap⟩,act.mono (by omega) (by simp [Store.size]),
    Mark.final_wiring snap legal missing dis wire.keys ?_ ?_ ?_⟩
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact zero.trans up.empty.symm
    · exact lo.trans arg.symm
    · exact (hi.trans f.base).trans keep
    · exact root.trans up.historical.roots.current.symm
  · rw [part];exact wire.frame
  · rw [part];exact wire.hit

end Zig.Forward

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
