module

public import DCH.Merger.Machine.ScanPivotNativeZigClose
import Mathlib.Tactic

/-! Run the alternating bridge search on the physical staged heap. The cost counts every report point plus each discarded candidate, and the whole routine runs in place. -/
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

def work (arc skipped : List Point) := 200+300*(arc.length+skipped.length)

def Result (s : Local) (h : Storage) (loc : Point → ℕ) (J : Inputs) (arc : List Point)
    (y : Point) (skipped : List Point) : Prop :=
  ∃t,sweep.Runs s t (work arc skipped) s.size ∧ Wired h t.heap J loc (arc++[y]) ∧
    Stayed s t ∧ t.reg 1=Publish.encode loc (arc++[y]).head?

theorem terminal_runs (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right d P Q y) (closed : ¬openLeft left.getLast? P)
    (blank : Blank w.heap loc arc) (arg : Args s loc left P y) (start_ : s.reg 2=.nil) :
    Result s w.heap loc J arc y [] := by
  obtain ⟨u,ev,f,flag⟩ := gate_exec site st heap arg
  have test : (Comparison.equal 2 0).target u=some false := by
    simp [Comparison.target,(arg.keep f).zero,flag,closed]
  obtain ⟨t,go,wire,g,cur,halt⟩ := close_runs st (f.heap.trans heap) site closed blank (arg.keep f)
  have act := Routine.branch_runs (P:=round.code 0) (Q:=close) test go
  have keep := (stayed f.toFrame).trans g
  have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,arg.zero]
  have end_ : (Comparison.equal 2 0).target t=some false := by
    simp [Comparison.target,keep.nil_,arg.zero,halt]
  have size : t.size=s.size := congrArg Finset.card (wire.keys.trans (congrArg _ heap.symm))
  have run := Routine.while_step (reg:=0) enter (Routine.seq_runs 0 (gate.sound 0 ev).1 act)
    (Routine.while_done end_)
  rw [f.size,size] at run
  refine ⟨t,run.mono ?_ (by simp),wire,keep,cur⟩
  have bound : gate.cost≤40 := by decide
  simp only [work,List.length_nil]
  omega

theorem Result.after (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (cut : J.visible=left++(arc++[x])++y::right) (wire : Wired w.heap t.heap J loc [y])
    (start_ : s.reg 2=.nil) (zero : s.reg 0=.nil)
    (go : body.Runs s t 298 s.size) (keep : Stayed s t)
    (tail : Result t t.heap loc J arc x skipped) : Result s w.heap loc J (arc++[x]) y skipped := by
  obtain ⟨v,run,linked,f,cur⟩ := tail
  have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,zero]
  have act := Routine.while_step (reg:=0) enter go run
  have size : t.size=s.size := congrArg Finset.card (wire.keys.trans (congrArg _ heap.symm))
  rw [size] at act
  refine ⟨v,act.mono ?_ (by simp),Wired.append st cut wire linked,keep.trans f,?_⟩
  · simp only [work,List.length_append,List.length_singleton]
    omega
  · cases arc <;> exact cur

theorem Wired.blank (wire : Wired h k J loc [y]) (st : Staged w J dir l r A B loc seen)
    (cut : J.visible=left++arc++y::right) (blank : Blank h loc arc) :
    Blank k loc arc := by
  intro q hq
  have ne := Crossing.apart st cut hq (x:=y) List.mem_cons_self
  exact (wire.frame _ _ (.inr (by simp [ne]))).trans (blank q hq)

theorem sweep_runs (walk : Trail J left arc right d P Q y skipped)
    (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (blank : Blank w.heap loc arc) (arg : Args s loc left P y) (start_ : s.reg 2=.nil) :
    Result s w.heap loc J arc y skipped := by
  induction walk generalizing w s with
  | stop site closed => exact terminal_runs st heap site closed blank arg start_
  | skip site live reject next ih =>
    obtain ⟨b,f,atB,body_⟩ := active site live st heap arg
    obtain ⟨u,go,g,eq,cand,flag⟩ := discard_exec site reject st (f.heap.trans heap) atB
    obtain ⟨v,run,wired,h,cur⟩ := ih st (eq.trans (f.heap.trans heap)) blank cand flag
    have enter : (Comparison.equal 2 0).target s=some true := by simp [Comparison.target,start_,arg.zero]
    have act := Routine.while_step (reg:=0) enter (body_ u go) run
    have size : u.size=s.size := congrArg (fun k => k.keys.card) (eq.trans f.heap)
    rw [size] at act
    refine ⟨v,act.mono ?_ (by simp),wired,((stayed f).trans g).trans h,cur⟩
    simp only [work,List.length_cons]
    omega
  | exchange site live pass stable next ih =>
    obtain ⟨b,f,atB,body_⟩ := active site live st heap arg
    obtain ⟨u,go,g,wire,cand,flag⟩ := exchange_exec site pass stable st (f.heap.trans heap) atB
    have empty := wire.blank st site.cut blank
    exact Result.after st heap site.cut wire start_ arg.zero (body_ u go) ((stayed f).trans g)
      (ih (wire.staged st) rfl (fun _ hx => empty _ (List.mem_append_left _ hx)) cand flag)
  | advance site live pass wins next ih =>
    obtain ⟨b,f,atB,body_⟩ := active site live st heap arg
    obtain ⟨u,go,g,wire,cand,flag⟩ := advance_exec site pass wins st (f.heap.trans heap) atB
    have empty := wire.blank st site.cut blank
    exact Result.after st heap site.cut wire start_ arg.zero (body_ u go) ((stayed f).trans g)
      (ih (wire.staged st) rfl (fun _ hx => empty _ (List.mem_append_left _ hx)) cand flag)

end Zig

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
