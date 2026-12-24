module

public import DCH.Merger.Machine.ScanPivotNativeGlideSeed
import Mathlib.Tactic

/-! Move the certificate, install both reciprocal references, and restore the caller registers. -/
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

namespace Zig.Glide
open March Memo
variable {x y z q : Point} {edge barrier : Option Point} {P Q R seen skipped U V : List Point} {t : Local} {g : Bool} {f F : Mate} {j : ℕ}

def restore : Small := .seq (ops [.assignment (.copy 5 0),.assignment (.copy 9 1)]) (load 0 8 9)
def commit (g : Bool) : Routine 10 9 :=
  .seq 0 ((seed g).code 0) (.seq 0 (ahead g) (.seq 0 (remember.code 0) (restore.code 0)))

structure Installed (s t : Local) (I : Inputs) (loc : Point → ℕ) (F : Mate) : Prop where
  pivot_ : t.reg 0=s.reg 0
  packet : t.reg 1=s.reg 1
  root : t.reg 9=s.reg 9
  frame : Writes s.heap t.heap I loc
  table : Table t.heap I loc F

theorem commit_runs (st : Staged w I dir l r A B loc seen) (heap : s.heap=w.heap)
    (law : Law I f) (tab : Table s.heap I loc f)
    (arg : s.reg 0=.ptr (loc p)) (root : s.reg 9=.ptr dir) (next_ : s.reg 4=.ptr (loc y))
    (hp : p∈I.visible) (hy : y∈I.visible) (init : Start (I.side g) f p y)
    (path : Route I g y (cursor f p y (I.side g)) R j) :
    ∃t,(commit g).Runs s t (320+150*j) s.size ∧ Installed s t I loc (enroll f (target R y) y) := by
  obtain ⟨b,ev,eq,saved,at_⟩ := seed_exec g st heap law tab
    (upperVertices_subset _ (mem_upperChain.mp hp)) (upperVertices_subset _ (mem_upperChain.mp hy))
    arg root next_
  obtain ⟨c,body,same,stay,hit⟩ := path.runs st (eq.trans heap) hy at_ init.members
  have cap := (path.support hy st.legal init rfl).1
  obtain ⟨out,put,keep,pos,frame,book⟩ :=
    remember_exec law (by rw [same,eq];exact tab : Table c.heap I loc f) cap hy hit
  rw [same,eq] at frame
  have current : out.reg 5=.ptr (loc p) := pos.base
  have old := keep.far_.trans (stay.far_.trans saved)
  have dir_ : FingerTree.Code.read out.heap (loc p) 8=some (.ptr dir) :=
    (frame.frame _ _ (by decide)).trans (heap ▸ (st.refs _ (st.mem_visible hp)).2.2.1)
  let e := (out.put 0 (out.reg 5)).put 1 (out.reg 9)
  let t := e.put 9 (.ptr dir)
  have last : (load 0 8 9).exec e=some t := load_exec (i:=loc p) current dir_
  have start_ : (ops [.assignment (.copy 5 0),.assignment (.copy 9 1)]).exec out=some e := rfl
  have end_ : restore.exec out=some t := by simp only [restore,Script.exec,start_,Option.bind_some,last]
  have fee : (seed g).cost+remember.cost+restore.cost+178≤320 := by cases g <;> decide +kernel
  have run := Routine.seq_runs 0 ((seed g).sound 0 ev).1
    (Routine.seq_runs 0 body (Routine.seq_runs 0 (remember.sound 0 put).1 (restore.sound 0 end_).1))
  have sb : b.size=s.size := by simp [Store.size,eq]
  have sc : c.size=s.size := by simp [Store.size,same,eq]
  have so : out.size=s.size := congrArg Finset.card frame.size
  exact ⟨t,run.mono (by omega) (by simp [sb,sc,so]),current.trans arg.symm,old,root.symm,frame,book⟩

end Zig.Glide

end Compact

end DCH.JoinDelete.Physical.ForkPath.Borrowed
