module

public import DCH.Hull.ChartBucketCarryControl
import Mathlib.Tactic

/-! Schedule the native workers inside the finite loop body.
Temporary registers are saved by instructions on the same call path,
and the cost includes branching and the return from the worker. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
open PointerMachine HeapFrame IntervalTree Parametric Kinetic
open Sentinels.Symbolic.RecordKeys
open Sentinels.Symbolic (Leaf)
open PageEditMachine (Ref Kept)
open NavigationBuildMachine (Bounds)
open NavigationChildren (Cell Spine)
open NavigationSpliceRepack (externalHeap)
open NavigationRepairFocus (prior following)
open NavigationPublishSplit (available Published)
open BucketMemory.Native.Historical (Preserves)
open scoped Classical

def fee (n : ℕ) := work n+50
abbrev src (s : State) := s.base (R:=63) (K:=2)
abbrev ext (s : State) := s.extra (R:=63) (K:=2)
def worker (continued : Bool) := if continued then Split.Log.overflow else fit
def exit (continued : Bool) := if continued then resume else finish

theorem decision_ok (s : Split.Log.Mem) (w z) :
    decision.target (pack s w z)=check.target s := by
  have a : (pack s w z).reg 41=s.reg 41 := low _ _ _ 41
  have b : (pack s w z).reg 40=s.reg 40 := low _ _ _ 40
  simp only [decision,check,Comparison.target,a,b]

theorem branch_runs {t : State} {x y : Split.Log.Mem} {tail : Word} {n g : ℕ} (continued : Bool)
    (full : check.target x=some continued)
    (exec : (worker continued).Runs x y (work n) (x.size+space n))
    (last : ((exit continued).code 62).Runs (pack y tail (.scalar (g:ℝ))) t 12 y.size) :
    branch.Runs (pack x tail (.scalar (g:ℝ))) t (work n+1+12+1)
      (max x.size (max (x.size+space n) y.size)) := by
  have c := (worker continued).bank_runs (high tail (.scalar (g:ℝ))) exec
  have test_ : decision.target (pack x tail (.scalar (g:ℝ)))=some continued :=
    (decision_ok _ _ _).trans full
  have together := Routine.seq_runs 62 c last
  have picked : (if continued then more else halt).Runs (pack x tail (.scalar (g:ℝ))) t
      (work n+1+12) (max (x.size+space n) y.size) := by
    have eq : (if continued then more else halt)=Routine.seq 62 ((worker continued).bank 2) ((exit continued).code 62) := by
      unfold more halt worker exit
      split <;> rfl
    rw [eq]
    exact together
  exact Routine.branch_runs (P:=more) (Q:=halt) test_ picked

theorem call {s t : State} {x y : Split.Log.Mem} {tail : Word} {n g : ℕ} (continued : Bool)
    (first : (adjust.code 62).Runs (src s) x 16 s.size)
    (path : x.reg 28=tail) (degree_ : x.reg 26=.scalar (g:ℝ))
    (full : check.target x=some continued)
    (exec : (worker continued).Runs x y (work n) (x.size+space n))
    (last : ((exit continued).code 62).Runs (pack y tail (.scalar (g:ℝ))) t 12 y.size) :
    body.Runs s t (fee n) (s.size+space n) := by
  have a := (adjust.code 62).bank_runs (ext s) first
  unfold ext src at a
  rw [Store.extend_base] at a
  have b := (save.sound 62 (save_exec x (ext s))).1
  rw [path,degree_] at b
  have branch_ := branch_runs (n:=n) continued full exec last
  have all_ := Routine.seq_runs 62 a (Routine.seq_runs 62 b branch_)
  have xlim := first.output_size
  have ylim := exec.output_size
  refine all_.mono ?_ ?_
  · change 16+1+(4+1+(work n+1+12+1))≤fee n
    unfold fee;omega
  · change max s.size (max x.size (max x.size (max (x.size+space n) y.size)))≤_
    omega

structure Input (c : Config) (fb : Row) (s : State) (h f : Rows 6) (r d e : ℕ) (st : Block) (p : Focus)
    (a : Layout) (left : List Cell) (at_ : Cell) (right : List Cell) (l b : Element) (tail : Word) : Prop where
  sep : Anchor.Together h f s.heap
  head : Header s.heap (s.reg 28) r st.arity tail
  table : Shelf c fb f r d st.arity p a left at_ right
  degree : s.reg 26=.scalar ((Kinetic.degree c.exponent:ℕ):ℝ)
  one : s.reg 1=.ptr d
  two : s.reg 2=.ptr e
  low : Tip fb c.tag (Arena.project h) d l
  high : Tip fb c.tag (Arena.project h) e b

variable {c : Config} {fb : Row} {f h : Rows 6} {r d e : ℕ} {st : Block} {p : Focus} {a : Layout}
    {left right : List Cell} {at_ : Cell} {l b : Element} {s : State} {tail : Word}

theorem Input.prepare (old : Input c fb s h f r d e st p a left at_ right l b tail) :
    ∃u,(adjust.code 62).Runs (src s) u 16 s.size ∧ u.reg 28=tail ∧ u.reg 57=s.reg 57 ∧
      Stage c fb u r d e st p a left at_ right l b h := by
  have initial : Pointers (src s) (Kinetic.degree c.exponent) (s.reg 28) d e :=
    ⟨old.one,old.two,old.degree,rfl⟩
  obtain ⟨u,run,args,same,path,log⟩ := adjust_runs (src s) initial old.head
  have sep : Anchor.Together h f u.heap := same ▸ old.sep
  exact ⟨u,run,path,log,stage old.table sep old.low old.high args⟩

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
