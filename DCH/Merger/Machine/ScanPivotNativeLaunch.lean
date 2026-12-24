module

public import DCH.Merger.Machine.ScanPivotNativeStart
import Mathlib.Tactic

/-! Recover the first reverse cursor from a surviving right guard or an unbounded endpoint, then run the compressed report path with no extra heap. -/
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
variable {loc : Point → ℕ} {left arc right : List Point}

def fromGuard : Routine 10 9 :=
  .seq 0 ((assign (.copy 5 1)).code 0)
    (.seq 0 (narrow report (backward.code 5)) ((assign (.copy 7 1)).code 0))

def beginScan : Routine 10 9 := .branch (.equal 5 0) (openEnd.code 0) fromGuard
def scanBound := max openEnd.cost (backward.cost+4)+1

theorem prepare (state : Staged m I dir l r A B loc L) (cut : I.visible=left++right)
    (heap : s.heap=m.heap) (root : s.reg 9=.ptr dir)
    (installed : Incoming s.heap I loc) (nil_ : s.reg 0=.nil)
    (hi : s.reg 5=Publish.encode loc right.head?) :
    ∃ t,beginScan.Runs s t scanBound s.size ∧ t.reg 1=Publish.encode loc left.getLast? ∧ Kept s t := by
  cases right with
  | nil =>
    obtain ⟨t,ev,out,kept⟩ := open_exec state heap root nil_
    have test : (Comparison.equal 5 0).target s=some true := by
      simp [Comparison.target,hi,Publish.encode,nil_]
    have run := Routine.branch_runs (P:=openEnd.code 0) (Q:=fromGuard) test (openEnd.sound 0 ev).1
    exact ⟨t,run.mono (by unfold scanBound;omega) (max_self _).le,by simpa [cut] using out,kept⟩
  | cons q qs =>
    have guard : s.reg 5=.ptr (loc q) := hi
    have test : (Comparison.equal 5 0).target s=some false := by
      simp [Comparison.target,guard,nil_]
    let b := s.put 1 (s.reg 5)
    let prev := Publish.encode loc left.getLast?
    let v := (widen b).put 32 prev
    let t := select report v
    have live := cut ▸ List.mem_append_right left (List.mem_cons_self (a:=q) (l:=qs))
    obtain ⟨src⟩ := PaperReplace.staged_source state live
    have step := backward_exec (s:=widen b)
      (show SourcePred (widen b).heap I loc q from heap ▸ src) installed live guard nil_
      (Publish.previous_of_cut cut)
    have walk : (narrow report (backward.code 5)).Runs b t backward.cost s.size := by
      have walk := runs report _ backward_fits (backward.sound 5 step).1
      rw [select_widen] at walk
      exact walk
    have first : ((assign (.copy 5 1)).code 0).Runs s b 1 s.size :=
      ((assign (.copy 5 1)).sound 0 (s:=s) (t:=b) rfl).1
    have last : ((assign (.copy 7 1)).code 0).Runs t (t.put 1 (t.reg 7)) 1 s.size :=
      ((assign (.copy 7 1)).sound 0 (s:=t) (t:=t.put 1 (t.reg 7)) rfl).1
    have path := Routine.seq_runs 0 first (Routine.seq_runs 0 walk last)
    have run := Routine.branch_runs (P:=openEnd.code 0) (Q:=fromGuard) test path
    exact ⟨t.put 1 (t.reg 7),run.mono (by unfold scanBound;omega) (by simp),rfl,rfl,rfl,rfl,rfl⟩

def seed : Small := .seq (assign (.clear 2)) (assign (.constant 0 3))
def launch : Routine 10 9 := .seq 0 beginScan (.seq 0 (seed.code 0) publish)
def launchCost (n : ℕ) := scanBound+1+(seed.cost+1+publishCost n)

theorem launch_runs (state : Staged m I dir l r A B loc L) (cut : I.visible=left++arc++right)
    (heap : s.heap=m.heap) (root : s.reg 9=.ptr dir) (installed : Incoming s.heap I loc)
    (nil_ : s.reg 0=.nil) (lo : s.reg 4=Publish.encode loc left.getLast?)
    (hi : s.reg 5=Publish.encode loc right.head?) :
    ∃ t ids,launch.Runs s t (launchCost arc.length) (s.size+arc.length) ∧
      Allocated (stitched s.heap loc left arc right) t.heap ids ∧
      Nodes SharedHandle.Creation.program t.heap (t.reg 2) ids (arc.map loc) := by
  obtain ⟨u,first,current,kept⟩ := prepare state cut heap root installed nil_ hi
  let v := (u.put 2 .nil).put 3 (.scalar 0)
  have h : v.heap=s.heap := kept.heap
  have size : v.size=s.size := congrArg (fun a => a.keys.card) h
  have mid := (seed.sound 0 (s:=u) (t:=v) rfl).1
  obtain ⟨t,ids,scan,owned,ns⟩ := publish_runs state cut (h.trans heap) (h ▸ installed) current
    (kept.lo.trans lo) (kept.hi.trans hi) rfl (kept.blank.trans nil_) rfl
  refine ⟨t,ids,(Routine.seq_runs 0 first (Routine.seq_runs 0 mid scan)).mono le_rfl ?_,
    h ▸ owned,ns⟩
  rw [size]
  have := first.output_size
  omega

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
