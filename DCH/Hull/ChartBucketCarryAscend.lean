module

public import DCH.Hull.ChartBucketCarryBottom
import Mathlib.Tactic

/-! From the bottom operands, run the entire structural part of a
miss. Both the first event and every later event are produced by
native page publication during this very call. -/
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

variable {c post : Config} {epoch : Epoch} {fb : Row} {j : ℕ} {x : Leaf} {z : Parent} {o : Ordering}
    {a : Layout} {r : Splice} {u : Split.Log.Mem}

def ascend := Routine.seq 62 branch loop
def total (c : Config) (x : Leaf) (base height) (t : Tier height) :=
  60000*cost c x base base height t+2
def extra (c : Config) (x : Leaf) (base height) (t : Tier height) :=
  64*cost c x base base height t

variable {journal : Rows 6} {height anchor : ℕ} {t : Tier height} {tail : Word} {f h : Rows 6}

theorem singleton_cost (first : Prepared c post epoch fb x z o a r u)
    (dec : order c x 1 z=o) (miss : o≠.eq) (j : ℕ) :
    z.2.arity+1≤cost c x epoch.tree.fresh j 1 z := by
  have use := bottom_le (c:=c) (epoch:=epoch) (k:=0) (t:=z) o j (epoch.tree.fresh+1) (degree c.exponent)
    (dec ▸ miss)
  exact first.length ▸ use

def initial (c : Config) (u : Split.Log.Mem) (tail : Word) := pack u tail (.scalar ((degree c.exponent:ℕ):ℝ))

theorem ascend_runs (first : Prepared c post epoch fb x z o a r u)
    (top : Registers c u z)
    (positive : 0<degree c.exponent) (tag : post.tag=c.tag) (cached : Cached epoch.tree.extents 1 z)
    (earlier : z.1<epoch.tree.fresh) (zero : u.reg 57=.nil)
    (dec : order c x 1 z=o) (miss : o≠.eq)
    (path : Trail c fb journal x epoch.tree.fresh anchor 1 z j a.descriptor tail f height t)
    (stored : Kept (Arena.project journal) (Arena.project (a.kept (c.page z.1) u.heap)))
    (sep : Anchor.Together u.heap f h) (live : Anchor.Held anchor u.heap)
    (safe : Anchor.Free anchor (initial c u tail).reg) :
    ∃dst,ascend.Runs ⟨(initial c u tail).reg,h⟩ dst (total c x epoch.tree.fresh height t)
      (h.keys.card+extra c x epoch.tree.fresh height t) ∧ Stopped c fb x epoch.tree.fresh anchor dst height t := by
  obtain ⟨v,call,reply,keep⟩ := bottom_call first top positive tag cached earlier zero dec miss path.bound tail
  obtain ⟨heap,exec,after,regs,held_⟩ := Anchor.runs call path.high safe live sep
  have retained : Kept (Arena.project journal) (Arena.project v.heap) :=
    fun i row hit => keep _ _ (stored i row hit)
  let s : State := ⟨v.reg,heap⟩
  have step : branch.Runs ⟨(initial c u tail).reg,h⟩ s (fee z.2.arity) (h.keys.card+space z.2.arity) := by
    rw [sep.card,show u.heap.keys.card+f.keys.card+space z.2.arity=u.size+space z.2.arity+f.keys.card
      by unfold PointerMachine.Store.size;omega]
    exact exec
  have size := step.output_size
  have room := path.le
  have charge := singleton_cost first dec miss j
  unfold total extra
  rcases reply with ⟨done,one⟩|⟨done,pair⟩
  · have stop : test.target s=some false := done.guard_
    have stopped : Stopped c fb x epoch.tree.fresh anchor s height t := by
      refine ⟨stop,Or.inl ⟨1,z,j,a.descriptor,v.heap,f,journal,?_,after,retained,held_,regs,one⟩⟩
      rw [show s.reg 28=tail from done.next];exact path
    have both := Routine.seq_runs 62 step (Routine.while_done (reg:=62) (body:=body) stop)
    refine ⟨s,both.mono ?_ ?_,stopped⟩
    · unfold fee work;omega
    · unfold space at *;omega
  · obtain ⟨dst,last,out⟩ := loop_runs (s:=s) path after retained pair held_ regs positive done.degree done.next done.guard_
    have both := Routine.seq_runs 62 step last
    refine ⟨dst,both.mono ?_ ?_,out⟩
    · unfold fee work;omega
    · unfold space at *;omega

end DCH.Primal.Physical.ChartIndex.Buckets.Seek.Up.Carry
