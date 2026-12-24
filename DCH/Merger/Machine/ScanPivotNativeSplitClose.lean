module

public import DCH.Merger.Machine.ScanPivotNativeSplitGate
import Mathlib.Tactic

/-! Once the edited side wins, the remaining report is a single run and the predecessor walk wires it in report order. -/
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

namespace Zig.Split
open March Trim
variable {lo hi : Point}
variable {k : ℕ}
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {j : ℕ} {b : Point} {T W cold_ : List Point} {u v : Point}

theorem early (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right g P Q y) (other : d≠g)
    (order : Ordered J d (arc++[y])) (blank : Blank w.heap loc arc)
    (arg : Zig.Args s loc left P y) (start_ : s.reg 2=.nil) :
    Answer d s w.heap loc J arc y skipped := by
  have side : d=(!g) := by cases d <;> cases g <;> first |rfl|contradiction
  subst d
  have short : Slice J left arc right g [] Q y := by
    refine ⟨site.ok,site.dis,site.cut,site.own,⟨_,rfl⟩,?_⟩
    intro q hq own
    have opp := (List.pairwise_append.mp order).2.2 q hq y List.mem_cons_self site.own_y
    exact False.elim (distinct site.dis own opp rfl)
  obtain ⟨a,ev,same,keep,args,test⟩ := probe_runs (!g) st heap site arg
  rw [decide_eq_false other] at test
  let b := a.put 4 .nil
  have setup := ((assign (.clear 4)).sound 0 (s:=a) (t:=b) rfl).1
  obtain ⟨t,go,wire,f,cur,stop⟩ := close_runs (s:=b) st (same.trans heap) short
    (by simp [openLeft]) blank ⟨args.zero,args.cur,rfl,args.base⟩
  have act := Routine.branch_runs (P:=Trim.inspect) (Q:=Trim.endNow) test (Routine.seq_runs 0 setup go)
  have size : b.size=a.size := rfl
  have first := ((probe (!g)).sound 0 ev)
  have fee : (probe (!g)).cost≤4 := by cases g <;> decide
  rw [size,first.2] at act
  exact halt heap arg start_ ((Routine.seq_runs 0 first.1 act).mono (by
    rw [show (assign (.clear 4) : Small).cost=1 by decide];omega) (by simp))
    wire (keep.trans ⟨f.nil_,f.base,f.far_⟩) cur stop

theorem finish (st : Staged w J dir l r A B loc seen) (heap : s.heap=w.heap)
    (site : Slice J left arc right d P Q y)
    (closed : P.getLast?=barrier ∨ ¬openLeft left.getLast? P)
    (blank : Blank w.heap loc arc) (arg : Zig.Args s loc left P y) (start_ : s.reg 2=.nil)
    (guard_ : Stop J arc P Q barrier) (m : Marker w.heap dir loc barrier) :
    Answer d s w.heap loc J arc y skipped := by
  obtain ⟨u,same,keep,args,round_⟩ := ordinary site st heap arg
  obtain ⟨t,go,wire,f,cur,stop⟩ :=
    Rebound.terminal st (same.trans heap) site closed blank args guard_ m
  exact halt heap arg start_ ((round_ t _ go).mono (by omega) le_rfl) wire (keep.trans f) cur stop

theorem active (site : Slice J left arc right d (P++[x]) Q y)
    (live : Live left.getLast? x) (st : Staged w J dir l r A B loc seen)
    (heap : s.heap=w.heap) (arg : Zig.Args s loc left (P++[x]) y)
    (guard_ : Stop J arc (P++[x]) Q barrier) (m : Marker w.heap dir loc barrier)
    (ne : barrier≠some x) :
    ∃u,u.heap=s.heap ∧ Stayed s u ∧ Zig.Args u loc left (P++[x]) y ∧
      ∀t,Zig.round.exec u=some t → (round d).Runs s t 324 s.size := by
  obtain ⟨u,same,keep,args,round_⟩ := ordinary site st heap arg
  obtain ⟨v,eq,kept,at_,body⟩ := Trim.active site live st (same.trans heap) args guard_ m ne
  exact ⟨v,eq.trans same,keep.trans kept,at_,fun t ev => round_ t _ (body t ev)⟩

end Zig.Split

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
