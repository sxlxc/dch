module

public import DCH.Parametric.TicketTreeIsolate
public import DCH.Parametric.TicketTreeGrowth
import Mathlib.Tactic

/-! Attach the directory to the chart's six-field allocation list. The
suffix of caller-owned rows is represented by its exact address set. -/
@[expose] public section
noncomputable section
namespace DCH.Parametric.Outer.Catalog.TicketTree
open PointerMachine Columns.TreeMachine Merger.Physical.BridgeCode Kinetic
open Cslib.Algorithms.Lean RBTree
open scoped Classical


def issue : Ops := .seq 0 begin_ (Arena.program intern)

structure Attached (D : Finset ℕ) (s : Full) (d : Directory) (b : TicketBook) : Prop where
  directory : At (low s).heap d b
  count : Numbers s b.next
  root_ : s.reg 0=root d.tree
  active : D ⊆ s.heap.keys
  isolated : Disjoint D d.area

variable {D : Finset ℕ} {s t : Full} {d : Directory} {p : Point} {b : TicketBook}

structure Issued (D : Finset ℕ) (s t : Full) (d y : Directory) (b : TicketBook) (p : Point) : Prop where
  ready : Attached D t y (b.intern p).ret
  answer : Ready (low t) y (b.intern p).ret p
  change : Change (low s).heap (low t).heap d y
  kept : ∀ i∈s.heap.keys,i∉d.area → t.heap.lookup i=s.heap.lookup i
  live : s.heap.keys⊆t.heap.keys
  meta_ : ∀ i∈s.heap.keys, Arena.metadata (F:=4) t.heap i=Arena.metadata s.heap i
  fresh : ∃xs,Arena.Managed (F:=4) t.heap xs ∧ xs.toFinset=t.heap.keys \ s.heap.keys ∧
      t.reg 19=Arena.front xs .nil

theorem issue_runs (a : Attached D s d b) (x : s.reg 6=.scalar p.1) (y : s.reg 13=.scalar p.2)
    (start : s.reg 19=.nil) :
    ∃ t e,issue.Runs s t (41+18*cost d) (s.size+2) ∧ Issued D s t d e b p := by
  have arg : Argument s d p := ⟨a.root_,x,y⟩
  obtain ⟨u,e,go,post,change⟩ :=
    intern_runs (low (loaded s b.next)) a.directory (input_loaded arg b)
  obtain ⟨t,ys,run,view,m,part,hd,_,same⟩ :=
    IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationArena.track_runs intern grows
      (loaded s b.next) ((loaded_head ..).1.trans start) (loaded_head ..).2 go
  change low t=u at view
  subst u
  have kept (i) (hi : i∈s.heap.keys) (miss : i∉d.area) : t.heap.lookup i=s.heap.lookup i := by
    have live : i∈(low s).heap.keys := by simpa [low] using hi
    have ext := (change.outside live miss).1
    change (Arena.project t.heap).lookup i=(Arena.project (F:=4) s.heap).lookup i at ext
    change ∀ i∈s.heap.keys,Arena.metadata (F:=4) t.heap i=Arena.metadata s.heap i at same
    rw [←Arena.heap_project (F:=4) t.heap,RecordFields.lookup,same i hi,ext,
      ←RecordFields.lookup,Arena.heap_project]
  have live : s.heap.keys⊆t.heap.keys := by
    obtain ⟨_,_,walk⟩ := go
    have mono {v w : intern.machine.State} {time peak} (path : FingerTree.Code.Flow.Trace intern.machine v w time peak) :
        v.heap.keys⊆w.heap.keys := by
      induction path with
      | refl => exact Finset.Subset.refl _
      | @step v w _ _ _ st _ ih =>
        have sub : v.heap.keys⊆w.heap.keys := AllocationPhase.segment st (grows v.pc)
        exact sub.trans ih
      | weaken _ _ _ ih => exact ih
    have inc : (low s).heap.keys⊆(low t).heap.keys := mono walk
    simpa [low] using inc
  have full := Routine.seq_runs 0 (begin_runs s a.count) run
  have size : (low (loaded s b.next)).size=s.size := by simp [low,Store.size,loaded,Store.put,ClearRegisters.clean]
  obtain ⟨_,_,count,_⟩ := post.located
  have outside : Disjoint D e.area := by
    apply Finset.disjoint_left.mpr
    intro i hi
    have prior : i∈(low s).heap.keys := by simpa [low] using a.active hi
    exact (change.outside prior (Finset.disjoint_left.mp a.isolated hi)).2
  refine ⟨t,e,full.mono le_rfl ?_,
    ⟨post.valid,.inr ⟨count.1,count.2.1⟩,post.rt,a.active.trans live,outside⟩,
    post,change,kept,live,same,ys,m,part,hd⟩
  rw [size];omega

end DCH.Parametric.Outer.Catalog.TicketTree
