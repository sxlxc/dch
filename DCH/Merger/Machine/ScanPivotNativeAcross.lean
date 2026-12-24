module

public import DCH.Merger.Machine.ScanPivotNativeThrough
import Mathlib.Tactic

/-! At an unbounded right endpoint the unused right guard register saves the old left guard. Resolve the extreme column on the actual sources, run the same tangent search and restore both guards. -/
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

namespace Crossing
variable {g : Bool}

def moveOut : Small := .seq (assign (.copy 4 5)) (assign (.copy 8 4))
def moveBack : Small := .seq (assign (.copy 5 4)) (assign (.clear 5))
def unbounded : Routine 10 9 := .seq 0 (moveOut.code 0)
    (.seq 0 Tangent.rim (moveBack.code 0))

theorem unbounded_runs (st : Staged w J dir l r A B loc L) (dis : exclusive J)
    (cut : J.visible=left++arc) (one : ∀q∈arc,q∈J.side g)
    (nil_ : w.regs 0=.nil) (base : w.regs 8=Publish.encode loc left.getLast?) (stop_ : w.regs 5=.nil) :
    ∃t,unbounded.Runs ⟨w.regs,w.heap⟩ ⟨t.regs,t.heap⟩ (141+76*arc.length) w.heap.keys.card ∧
      Mark.Linked w t J loc left arc [] := by
  let s : Local := ⟨w.regs,w.heap⟩
  let a := (s.put 5 (s.reg 4)).put 4 (s.reg 8)
  let v : Memory := ⟨a.reg,a.heap⟩
  have initial := (moveOut.sound 0 (s:=s) (t:=a) rfl).1
  have staged : Staged v J dir l r A B loc L := retarget st rfl (fun _ _ _ => rfl)
  obtain ⟨t,run,linked⟩ := Tangent.rim_runs staged dis cut one nil_ base
  let u : Local := ⟨t.regs,t.heap⟩
  let b := (u.put 4 (u.reg 5)).put 5 .nil
  have last := (moveBack.sound 0 (s:=u) (t:=b) rfl).1
  have paid := (Tangent.bounds arc.length).1
  refine ⟨⟨b.reg,b.heap⟩,(Routine.seq_runs 0 initial (Routine.seq_runs 0 run last)).mono ?_ ?_,
    linked.size,?_,linked.frame,linked.first,linked.last⟩
  · rw [show moveOut.cost=3 by decide,show moveBack.cost=3 by decide]
    omega
  · change max s.size (max s.size u.size)≤s.size
    have size : u.size=s.size := congrArg Finset.card linked.size
    simp [size]
  · intro j hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact linked.guards 0 (by decide)
    · exact (show b.reg 4=t.regs 5 by simp [b,u,Store.put]).trans (linked.guards 5 (by decide))
    · exact (show b.reg 5=.nil by simp [b,Store.put]).trans stop_.symm
    · exact linked.guards 9 (by decide)

def across : Routine 10 9 := .branch (.equal 5 0) unbounded through

theorem across_runs (st : Staged w J dir l r A B loc L) (dis : exclusive J)
    (cut : J.visible=left++arc++right) (one : ∀q∈arc++right.head?.toList,q∈J.side g)
    (nil_ : w.regs 0=.nil) (base : w.regs 8=Publish.encode loc left.getLast?) (ne : left≠[])
    (stop_ : w.regs 5=Publish.encode loc right.head?) :
    ∃t,across.Runs ⟨w.regs,w.heap⟩ ⟨t.regs,t.heap⟩ (142+76*arc.length) w.heap.keys.card ∧
      Mark.Linked w t J loc left arc right := by
  let s : Local := ⟨w.regs,w.heap⟩
  have body q (hq : q∈arc) := one q (List.mem_append_left _ hq)
  cases right with
  | nil =>
    obtain ⟨t,run,linked⟩ := unbounded_runs (arc:=arc) (left:=left) st dis
      (by simpa using cut) body nil_ base stop_
    have check : (Comparison.equal 5 0).target s=some true := by
      simp [Comparison.target,s,stop_,nil_,Publish.encode]
    have go := Routine.branch_runs (P:=unbounded) (Q:=through) check run
    exact ⟨t,go.mono (by omega) (max_self _).le,linked⟩
  | cons q qs =>
    obtain ⟨t,run,linked⟩ := through_runs st dis cut (one q (by simp)) body nil_ base ne stop_
    have check : (Comparison.equal 5 0).target s=some false := by
      simp [Comparison.target,s,stop_,nil_,Publish.encode]
    have go := Routine.branch_runs (P:=unbounded) (Q:=through) check run
    exact ⟨t,go.mono (by omega) (max_self _).le,linked⟩

end Crossing

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
