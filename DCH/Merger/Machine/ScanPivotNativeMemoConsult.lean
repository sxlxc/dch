module

public import DCH.Merger.Machine.ScanPivotNativeMemoLookup
import Mathlib.Tactic

/-! The exact native lookup runs in bounded time plus the recorded miss traversal, and preserves all data needed by the main bridge scan. -/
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

namespace Zig.Memo
open March Trim
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool}

variable {f F : Mate}

theorem consult_runs (plan : Lookup J f (left++arc) right g Q y P skipped F)
    (old : Law J f) (tab : Table s.heap J loc f)
    (site : Slice J left arc right g (J.side g) Q y) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (arg : Zig.Args s loc left (J.side g) y) :
    ∃t,consult.Runs s t (300+180*skipped.length) s.size ∧ Opened s t J loc left P y F := by
  have fee : probePair.cost+remember.cost+190≤300 := by decide +kernel
  cases plan with
  | hit h =>
    obtain ⟨b,go,eq,keep,at_,on⟩ := got tab site st heap arg h
    have test : (Comparison.equal 2 0).target b=some false := by simp [Comparison.target,on,at_.zero,at_.cur]
    have tiny : Tangent.halt.Runs b b 0 b.size := ((.skip : Small).sound 0 (s:=b) (t:=b) rfl).1
    have run := Routine.branch_runs (P:=fetchMiss) test tiny
    have size : b.size=s.size := by simp [Store.size,eq]
    rw [size] at run
    exact ⟨b,(Routine.seq_runs 0 (probePair.sound 0 go).1 run).mono (by omega) (by simp),
      keep,at_,eq ▸ Writes.refl _,eq ▸ tab⟩
  | miss absent walk =>
    obtain ⟨b,go,eq,hold,start_,off⟩ := missed old tab site st heap arg absent
    have test : (Comparison.equal 2 0).target b=some true := by simp [Comparison.target,off,start_.zero]
    obtain ⟨u,path,same,stay,end_⟩ := seek_runs walk st (eq.trans heap) start_ off
    have cap := walk.complete site.visible
    obtain ⟨t,store,keep,at_,frame,done_⟩ :=
      remember_exec old (show Table u.heap J loc f by rw [same,eq];exact tab) cap site.visible end_
    have rest := Routine.seq_runs 0 path (remember.sound 0 store).1
    have run := Routine.branch_runs (P:=fetchMiss) (Q:=Tangent.halt) test rest
    have size : b.size=s.size := by simp [Store.size,eq]
    have later : u.size=s.size := by simp [Store.size,same,eq]
    have act := Routine.seq_runs 0 (probePair.sound 0 go).1 run
    rw [size,later] at act
    exact ⟨t,act.mono (by omega) (by simp),(hold.trans stay).trans keep,at_,by
      rw [same,eq] at frame;exact frame,done_⟩

def boundedLookup : Routine 10 9 := .seq 0 consult (clipOff.code 0)

theorem bounded_runs (plan : Lookup J f (left++arc) right g Q y P skipped F)
    (old : Law J f) (tab : Table s.heap J loc f)
    (site : Slice J left arc right g (J.side g) Q y) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (arg : Zig.Args s loc left (J.side g) y) :
    ∃t,boundedLookup.Runs s t (440+180*skipped.length) s.size ∧
      Opened s t J loc left (reduced left.getLast? y P) y F := by
  obtain ⟨b,go,op⟩ := consult_runs plan old tab site st heap arg
  have same : Writes w.heap b.heap J loc := heap ▸ op.body
  have stage := PaperReplace.SourceFrame.staged st (k:=b.heap) same.source
  obtain ⟨t,ev,eq,keep,at_⟩ := clip_exec site stage rfl op.args (plan.head site.visible)
  have fee : clipOff.cost≤138 := by decide +kernel
  have act := Routine.seq_runs 0 go (clipOff.sound 0 ev).1
  have size : b.size=s.size := congrArg Finset.card op.body.size
  rw [size] at act
  exact ⟨t,act.mono (by omega) (by simp),op.kept.trans keep,at_,eq ▸ op.body,eq ▸ op.table⟩

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
