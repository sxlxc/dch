module

public import DCH.Merger.Machine.ScanPivotNativeZigPlan
import Mathlib.Tactic

/-! Discover the endpoint on either a bounded interval or a right-open interval. Reinstall every edited incoming bridge, including the old right guard when present. -/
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

namespace Zig
open March
variable {x y z q : Point} {edge prior : Option Point} {P Q seen skipped : List Point} {t : Local}

def findEnd : Small := .branch (.equal 5 0) openEnd (assign (.copy 5 1))
def repair : Routine 10 9 := .seq 0 (findEnd.code 0) (.branch (.equal 1 4) Tangent.halt run)

theorem findEnd_exec (st : Staged w J dir l r A B loc seen)
    (nil_ : w.regs 0=.nil) (top : w.regs 5=Publish.encode loc right.head?) :
    let s : Local := ⟨w.regs,w.heap⟩
    ∃t,findEnd.exec s=some t ∧ Tangent.Frame s t ∧ t.reg 1=Publish.encode loc (far J right) := by
  let s : Local := ⟨w.regs,w.heap⟩
  have zero : s.reg 0=.nil := nil_
  have guard_ : s.reg 5=Publish.encode loc right.head? := top
  cases right with
  | nil =>
    obtain ⟨u,ev,end_,kept⟩ := open_exec (s:=s) st rfl st.roots.current nil_
    refine ⟨u,?_,⟨kept.heap,?_⟩,end_⟩
    · change findEnd.exec s=some u
      simp [findEnd,Script.exec,Comparison.target,zero,guard_,Publish.encode,ev]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl
      · exact kept.blank
      · exact kept.lo
      · exact kept.hi
      · obtain ⟨_,_,trace⟩ := (openEnd.sound 0 ev).1
        exact trace_reg (M:=(openEnd.code 0).machine) 9 trace (by decide +kernel)
  | cons y ys =>
    refine ⟨s.put 1 (s.reg 5),?_,⟨rfl,?_⟩,guard_⟩
    · change findEnd.exec s=some _
      simp [findEnd,Script.exec,Comparison.target,zero,guard_,Publish.encode,assign,Atom.exec,Assignment.eval]
    · intro j hj
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
      rcases hj with rfl|rfl|rfl|rfl <;> rfl

theorem install {R : List Point} (p : Plan J left R right skipped)
    (st : Staged w J dir l r A B loc seen) (cut : J.visible=left++R++right)
    (blank : Blank w.heap loc R) (nil_ : w.regs 0=.nil)
    (base : w.regs 4=Publish.encode loc left.getLast?) (top : w.regs 5=Publish.encode loc right.head?) :
    let s : Local := ⟨w.regs,w.heap⟩
    ∃t,repair.Runs s t (300+300*(R.length+skipped.length)) s.size ∧
      Done s t w.heap J loc (R++right.head?.toList) := by
  let s : Local := ⟨w.regs,w.heap⟩
  obtain ⟨u,ev,f,edge⟩ := findEnd_exec st nil_ top
  have first := (findEnd.sound 0 ev).1
  have cap : findEnd.cost≤55 := by decide +kernel
  have low := (f.preserved 4 (by decide)).trans base
  cases p with
  | empty none_ end_ =>
    subst right R
    have eq : u.reg 1=u.reg 4 := by simp [edge,low,far,cut]
    have check : (Comparison.equal 1 4).target u=some true := by simp [Comparison.target,eq]
    have tiny : Tangent.halt.Runs u u 0 u.size := ((.skip : Small).sound 0 (s:=u) (t:=u) rfl).1
    have branch := Routine.branch_runs (P:=Tangent.halt) (Q:=run) check tiny
    rw [f.size] at branch
    refine ⟨u,(Routine.seq_runs 0 first branch).mono (by omega) (by simp),?_,f.preserved⟩
    have heap : u.heap=w.heap := f.heap
    rw [heap]
    exact Wired.empty w.heap
  | @search arc rest d Q y bad far_ part sub walk =>
    have cur : u.reg 1=.ptr (loc y) := by rw [edge,far_];rfl
    have ne : u.reg 1≠u.reg 4 := by
      rw [cur,low]
      cases eq : left.getLast? with
      | none => simp [Publish.encode]
      | some z =>
        have pos : J.visible=[]++left++(arc++y::rest) := by simpa using walk.site.cut
        exact fun same => Crossing.apart st pos (List.mem_of_getLast? eq)
          (List.mem_append_right _ List.mem_cons_self) (Word.ptr.inj same.symm)
    obtain ⟨t,go,res⟩ := run_search walk st f.heap (fun _ h => blank _ (sub h))
      ((f.preserved 0 (by decide)).trans nil_) cur low ((f.preserved 9 (by decide)).trans st.roots.current)
    have test : (Comparison.equal 1 4).target u=some false := by simp [Comparison.target,ne]
    have branch := Routine.branch_runs (P:=Tangent.halt) (Q:=run) test go
    rw [f.size] at branch
    refine ⟨t,(Routine.seq_runs 0 first branch).mono ?_ (by simp),by rw [part];exact res.wired,
      fun j hj => (res.guards j hj).trans (f.preserved j hj)⟩
    have len := congrArg List.length part
    have card : right.head?.toList.length≤1 := by cases right <;> simp
    simp only [List.length_append,List.length_singleton] at len
    omega

theorem repair_runs (snap : Snapshot D h w dir l r A B I d p L left right loc)
    (legal : LegalReplace I d p L) (missing : p∉(target_).points) (dis : exclusive target_)
    (path : Plan target_ left fresh_ right skipped) :
    ∃n : Memory,repair.Runs ⟨w.regs,w.heap⟩ ⟨n.regs,n.heap⟩
      (300+300*((fresh_).length+skipped.length)) w.heap.keys.card ∧ Repaired w n target_ loc := by
  have blank : Blank w.heap loc fresh_ := by
    intro x hx
    obtain ⟨vis,hidden⟩ := List.mem_filter.mp hx
    exact snap.blank _ (upperVertices_subset _ (mem_upperChain.mp vis)) (of_decide_eq_true hidden)
  obtain ⟨t,go,res⟩ := install path snap.staged snap.now blank snap.nil_ snap.lo snap.hi
  exact ⟨⟨t.reg,t.heap⟩,go,Mark.final_wiring snap legal missing dis res.wired.keys res.guards
    res.wired.frame res.wired.hit⟩

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
