module

public import DCH.Hull.ChartBucketSplitPacket
import Mathlib.Tactic

/-! Follow the split-event chain bottom up. Each call leaves a clean
archive for its parent and restores the resident frame. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys hiding Event
open Sentinels.Symbolic (powers)
open Batch (Mem pin upper Ready)
open scoped Classical

def applyAll (c : Config) (epoch : Epoch) (xs : List Event) := xs.foldl (result c) epoch

def afterSplits (c : Config) (epoch : Epoch) (xs : List Event) : Epoch :=
  {epoch with db := (Sentinels.Symbolic.splits baseHeap.toVerticalHeap c.point (powers c.tag)
    epoch.bounds epoch.db xs).ret.data}

theorem apply_reverse (c : Config) (epoch : Epoch) (xs : List Event) :
    applyAll c epoch xs.reverse=afterSplits c epoch xs := by
  induction xs with
  | nil => rfl
  | cons ev xs ih =>
    rw [applyAll] at ih
    rw [List.reverse_cons,applyAll,List.foldl_append,ih]
    rfl

theorem tree (c : Config) (epoch : Epoch) (xs : List Event) :
    (applyAll c epoch xs).tree=epoch.tree := by
  induction xs generalizing epoch with
  | nil => rfl
  | cons ev xs ih => exact ih (result c epoch ev)

def Limits (c : Config) (epoch : Epoch) :=
  Bounded c epoch ∧ ∀u,epoch.db.links.canonical.count u≤c.exponent^4

def Safe (c : Config) (epoch : Epoch) (xs : List Event) :=
  ∀ys zs,xs=ys++zs → Limits c (applyAll c epoch ys)

def work (N : ℕ) (c : Config) (epoch : Epoch) : List Event → ℕ
  | [] => 1
  | ev::xs => price N c (epoch.db.links.canonical.count ev.old)+10+work N c (result c epoch ev) xs

structure Done (N : ℕ) (c : Config) (epoch : Epoch) (q : Rows 6) (fb : Row) (xs : List Event)
    (s t : Mem) (m b : Fleet) (k setup : ℕ) : Prop where
  archive : Archive c t.heap b (applyAll c epoch xs) q fb
  step : c.step s.heap t.heap m b (applyAll c epoch xs).db
  end_ : Ready t .nil
  space : c.space t.heap b≤c.space s.heap m
  paid : k+c.potential b (applyAll c epoch xs)≤c.potential m epoch+work N c epoch xs+setup

variable {c : Config} {fb : Row} {epoch : Epoch} {q : Rows 6} {m : Fleet} {s : Mem} {N : ℕ}

theorem loop_runs (limit : NavigationCompare.clock=N) (old : Archive c s.heap m epoch q fb)
    (xs : List Event) (w : Word) (cursor : Ready s w) (events : Events c s.heap m fb w xs)
    (safe : Safe c epoch xs) :
    ∃t b k,loop.Runs s t k (c.space s.heap m+spare c) ∧ Done N c epoch q fb xs s t m b k 0 := by
  induction xs generalizing s epoch w m with
  | nil =>
    obtain ⟨_,_,empty⟩ := events
    change w=.nil at empty
    subst w
    have stop := Routine.while_done (reg:=upper 2) (body:=body) (Batch.test_nil cursor)
    have sz : s.size≤c.space s.heap m := old.index.space
    refine ⟨s,m,1,stop.mono le_rfl (by omega),old,
      BucketMemory.Native.Transition.id old.index.joint old.index.aligned,cursor,le_rfl,?_⟩
    change 1+c.potential m epoch≤c.potential m epoch+1+0
    omega
  | cons ev xs ih =>
    obtain ⟨d,kept,i,row,rfl,rd,stored,tail⟩ := events
    let u := (loaded s row).base (K:=8)
    have ptr : u.reg (NavigationRoute.port 20)=.ptr i := by
      change (loaded s row).reg (pin 20)=_
      simp [loaded,pin,Store.put,cursor.1]
    have input : Stored c u.heap fb ev i := stored.mono (kept.saved old.index)
    have n : epoch.db.links.canonical.count ev.old≤c.exponent^4 := (safe [] (ev::xs) rfl).2 _
    have cap : Bounded c (result c epoch ev) := (safe [ev] xs rfl).1
    obtain ⟨v,f,k,first,step,updated,grow,bill⟩ := program_runs limit u old input ptr n cap
    obtain ⟨z,body_,same,next⟩ := body_runs cursor (kept.keep _ _ rd) first
    have moved : c.step s.heap z.heap m f (result c epoch ev).db := by rw [same];exact step
    have state : Archive c z.heap f (result c epoch ev) q fb := by rw [same];exact updated
    have rest : Safe c (result c epoch ev) xs := by
      intro ys zs eq
      exact safe (ev::ys) zs (by simp [eq])
    obtain ⟨t,b,l,last,done⟩ := ih state (row 4) next ⟨d,kept.after moved,tail⟩ rest
    have all_ := Routine.while_step (Batch.test_cons cursor) body_ last
    have sz : s.size≤c.space s.heap m := old.index.space
    have now : z.size≤c.space z.heap f := state.index.space
    have bound : c.space z.heap f≤c.space s.heap m := by rw [same];exact grow
    refine ⟨t,b,k+8+2+l,all_.mono le_rfl (by rw [show u.heap=s.heap from rfl];omega),done.archive,moved.trans done.step,
      done.end_,done.space.trans bound,?_⟩
    · change k+8+2+l+c.potential b (applyAll c (result c epoch ev) xs)≤_
      rw [work]
      have := done.paid
      omega

theorem cascade_runs (limit : NavigationCompare.clock=N) (s : Mem)
    (old : Archive c s.heap m epoch q fb) (xs : List Event)
    (events : Events c s.heap m fb (s.reg (upper 0)) xs)
    (safe : Safe c epoch xs) :
    ∃t b k,cascade.Runs s t k (c.space s.heap m+spare c) ∧ Done N c epoch q fb xs s t m b k 5 := by
  obtain ⟨a,init_,same,ready⟩ := Batch.init_runs s
  have start : Archive c a.heap m epoch q fb := by rw [same];exact old
  obtain ⟨t,b,k,run,done⟩ := loop_runs limit start xs _ ready (by rw [same];exact events) safe
  have both := Routine.seq_runs (upper 2) init_ run
  rw [same] at both
  have sz : s.size≤c.space s.heap m := old.index.space
  refine ⟨t,b,k+5,both.mono (by omega) (by omega),done.archive,?_,done.end_,?_,?_⟩
  · rw [←same];exact done.step
  · rw [←same];exact done.space
  · have := done.paid;omega

end DCH.Primal.Physical.ChartIndex.Buckets.Split
