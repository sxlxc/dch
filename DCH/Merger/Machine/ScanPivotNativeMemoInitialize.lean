module

public import DCH.Merger.Machine.ScanPivotNativeMemoBlank
import Mathlib.Tactic

/-! The costed initializer reads both physical source headers through the public directory. It needs no extra rows and leaves each registered handle unpaired. -/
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

def firstStep (d : Bool) : Small := .seq (load 9 (SharedHandle.side d) 2)
  (.seq (load 2 1 2) (ops [.assignment (.clear 3),.assignment (.clear 5)]))

def wipe (d : Bool) : Routine 10 9 := .seq 0 ((firstStep d).code 0) clearList
def prepare : Routine 10 9 := .seq 0 (wipe false) (wipe true)

def bare : Mate := fun _ => none

theorem empty_law : Law I bare := by constructor <;> simp [bare]

theorem wipe_runs (d : Bool) (initial : Stored D dir l r A B I loc s.heap)
    (root : s.reg 9=.ptr dir) :
    ∃t,(wipe d).Runs s t (20+10*(cells d A B).length) s.size ∧
      Washed s.heap t.heap I loc (cells d A B) ∧ t.reg 0=s.reg 0 ∧ t.reg 9=s.reg 9 := by
  obtain ⟨reg,v⟩ := initial.1.index
  have st : Staged ⟨reg,s.heap⟩ I dir l r A B loc I.visible :=
    ⟨v.legal,v.roots,v.directory,v.left,v.right,v.unique,v.reserved,v.uniqueHandle,v.separate,
      v.privateHeaders,v.refs,fun _ _ => id⟩
  have thread : Thread s.heap (headers l r d) (cells d A B) := by
    cases d <;> first | exact st.roots.leftSource | exact st.roots.rightSource
  let b := s.put 2 (.ptr (headers l r d))
  let c := b.put 2 (head (cells d A B))
  let u := (c.put 3 .nil).put 5 .nil
  have start : (load 9 (SharedHandle.side d) 2).exec s=some b :=
    load_exec root (st.directory.header d)
  have front : FingerTree.Code.read s.heap (headers l r d) 1=some (head (cells d A B)) := by
    rw [thread.forward.1];cases cells d A B <;> rfl
  have step : (load 2 1 2).exec b=some c := load_exec (s:=b) (i:=headers l r d) rfl front
  have enter : (firstStep d).exec s=some u := by
    simp only [firstStep,Script.exec,start,step,Option.bind_some]
    rfl
  have val (q : Cell) (hq : q∈cells d A B) : q.point∈I.points := by
    apply Tangent.side_subset I d
    have pts : (cells d A B).map Cell.point=I.side d := by cases d <;> first | exact st.left | exact st.right
    rw [←pts];exact List.mem_toFinset.mpr (List.mem_map_of_mem hq)
  have live (q : Cell) (hq : q∈cells d A B) : loc q.point∈s.heap.keys :=
    Retained.read_live (st.refs _ (stage_in st (val q hq))).2.2.1
  obtain ⟨t,go,done_,saved,held⟩ := clear_runs (s:=u) val (fun q hq =>
    (st.stable.rows _ (List.mem_map_of_mem (Retained.side_in hq))).1)
    live thread.forward.2 rfl rfl rfl root
  have fee : (firstStep d).cost≤9 := by cases d <;> decide
  have size : u.size=s.size := rfl
  exact ⟨t,(Routine.seq_runs 0 ((firstStep d).sound 0 enter).1 go).mono (by omega) (by simp [size]),
    done_,saved,held⟩

theorem initialize_runs (initial : Stored D dir l r A B I loc s.heap) (root : s.reg 9=.ptr dir) :
    ∃t,prepare.Runs s t (41+10*(A.length+B.length)) s.size ∧
      Writes s.heap t.heap I loc ∧ Table t.heap I loc bare ∧ t.reg 0=s.reg 0 ∧ t.reg 9=s.reg 9 := by
  obtain ⟨u,a,lw,head_,save⟩ := wipe_runs false initial root
  obtain ⟨t,b,rw',extra_,hold⟩ := wipe_runs true (s:=u) (lw.writes.stored initial) (save.trans root)
  have size : u.size=s.size := congrArg Finset.card lw.writes.size
  have run := Routine.seq_runs 0 a b
  rw [size] at run
  obtain ⟨reg,es,ready,names⟩ := initial.1.expose
  refine ⟨t,run.mono ?_ (by simp),lw.writes.trans rw'.writes,⟨?_,?_⟩,
    extra_.trans head_,hold.trans save⟩
  · simp [cells];omega
  · intro x hx y hy eq
    have h₁ := points_of_ready ready hx
    have h₂ := points_of_ready ready hy
    exact ready.indexed.uniqueHandle _ h₁ _ h₂ ((names _ h₁).trans (eq.trans (names _ h₂).symm))
  · intro x hx
    obtain ⟨q,m,rfl⟩ := List.mem_map.mp (points_of_ready ready hx)
    rcases List.mem_append.mp m with left|right
    · exact rw'.kept _ (lw.cleared _ left)
    · exact rw'.cleared _ right

end Zig.Memo

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
