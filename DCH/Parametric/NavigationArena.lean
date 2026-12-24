module

public import DCH.Parametric.NavigationFrame
public import DCH.Machine.ArenaCall
public import DCH.Machine.ArenaProjection
import Mathlib.Tactic

/-! Apply the allocation-list transformation to a growing navigation
program even when it reads the previously live rows. All new records,
including temporary traversal stacks, belong to a single reclaimable
arena. -/

@[expose] public section
noncomputable section
namespace DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationArena
open PointerMachine HeapFrame RecordFields Arena FingerTree.Code.Flow
open scoped Classical

private theorem initial_size {M : PointerMachine} {a b : M.State} {k p} (walk : Trace M a b k p) :
    a.heap.keys.card≤p := by
  induction walk with
  | refl => exact le_rfl
  | step => exact le_max_left ..
  | weaken _ _ cap ih => exact ih.trans cap

private theorem trace (P : Routine R F) (growth : ∀pc,AllocationPhase.allowed true (P.code pc)) {a b : P.machine.State}
    {k p D s e xs} (walk : Trace P.machine a b k p) (old : View D (Protection.data a) s e xs) (live : D⊆a.heap.keys) :
    ∃ t g ys,View D (Protection.data b) t g ys ∧ (∀i∈D,g i=e i) ∧
      Trace (Arena.program P).machine ((Arena.program P).state (Arena.entry P a.pc) s) ((Arena.program P).state (Arena.entry P b.pc) t)
        (18*k) p := by
  induction walk generalizing s e xs with
  | refl a =>
    refine ⟨s,e,xs,old,fun _ _ => rfl,?_⟩
    have h : s.heap.keys.card=a.heap.keys.card := by simp [old.heap,Protection.data]
    exact (Trace.refl _).weaken (by simp) h.le
  | @step a b z k p st tail ih =>
    have seg : Segment P D a b s e := by
      by_cases plain : Plain (P.code a.pc)
      · obtain ⟨t,view,walk⟩ := ordinary_run P old plain st
        exact ⟨t,e,xs,view,fun _ _ => rfl,walk.weaken (by decide) le_rfl⟩
      · have ok := growth a.pc
        cases op : P.code a.pc <;> simp [Plain,op,AllocationPhase.allowed] at plain ok
        exact alloc_segment_live P old live op st
    obtain ⟨t,g,ys,view,kept,first⟩ := seg
    have mono : a.heap.keys⊆b.heap.keys := AllocationPhase.segment st (growth a.pc)
    obtain ⟨u,f,zs,final,same,rest⟩ := ih view (live.trans mono)
    have cap := initial_size tail
    refine ⟨u,f,zs,final,fun i hi => (same i hi).trans (kept i hi),?_⟩
    exact (first.then_ rest).weaken (by omega) (by omega)
  | weaken _ time peak ih =>
    obtain ⟨u,g,ys,view,kept,run⟩ := ih old live
    exact ⟨u,g,ys,view,kept,run.weaken (Nat.mul_le_mul_left _ time) peak⟩

theorem growth_runs (P : Routine R F) (growth : ∀pc,AllocationPhase.allowed true (P.code pc)) {a b : PointerMachine.Store R F}
    {k p D s e xs} (run : P.Runs a b k p) (old : View D a s e xs) (live : D⊆a.heap.keys) :
    ∃ t g ys,View D b t g ys ∧ (∀i∈D,g i=e i) ∧ (Arena.program P).Runs s t (18*k) p := by
  obtain ⟨j,halt,walk⟩ := run
  obtain ⟨t,g,ys,view,kept,actual⟩ := trace P growth walk old live
  refine ⟨t,g,ys,view,kept,Arena.entry P j,?_,actual⟩
  simp [Arena.entry,Arena.body,Arena.dispatch,Arena.ordinary,RecordFields.routine,Routine.bank,halt,RecordFields.fields,Instruction.registers,FingerTree.Code.Link.rename];rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem refresh_grows : ∀pc,AllocationPhase.allowed true (NavigationRefresh.program.code pc) := by decide

def viewState (s : Arena.Mem R F) : PointerMachine.Store R F :=
  ⟨fun r => s.reg (port r),Arena.project s.heap⟩

private theorem tracked {s : Arena.Mem R F} (first : s.reg (head R)=.nil) (zero : s.reg (null R)=.nil) :
    View s.heap.keys (viewState s) s (Arena.metadata s.heap) [] := by
  have managed : Managed s.heap [] := ⟨by simp,by simp,by trivial⟩
  exact managed.view (by simp) first zero

/-- The new arena consists exactly of the rows added by the actual
program. Every originally live row retains its two physical metadata
fields, even when the logical program reads that row. -/
theorem track_runs (P : Routine R F) (growth : ∀pc,AllocationPhase.allowed true (P.code pc))
    (s : Arena.Mem R F) {b : PointerMachine.Store R F} {k p}
    (old : s.reg (head R)=.nil) (zero : s.reg (null R)=.nil) (run : P.Runs (viewState s) b k p) :
    ∃ t ys,(Arena.program P).Runs s t (18*k) p ∧ viewState t=b ∧
      Managed t.heap ys ∧ ys.toFinset=t.heap.keys\s.heap.keys ∧ t.reg (head R)=front ys .nil ∧ t.reg (null R)=.nil ∧
      (∀ i∈s.heap.keys,Arena.metadata t.heap i=Arena.metadata s.heap i) := by
  have live : s.heap.keys⊆(viewState s).heap.keys := by simp [viewState]
  obtain ⟨t,g,ys,view,same,physical⟩ := growth_runs P growth run (tracked old zero) live
  have eq : viewState t=b := by
    cases b with | mk reg heap =>
      change PointerMachine.Store.mk _ _=PointerMachine.Store.mk reg heap
      congr 1
      · funext i;exact view.ports i
      · simp [view.heap]
  have keys : ys.toFinset=t.heap.keys\s.heap.keys := by rw [view.heap];simpa only [RecordFields.keys] using view.region.keys
  refine ⟨t,ys,physical,eq,view.managed,keys,view.first,view.zero,?_⟩
  intro i hi
  have actual : i∈b.heap.keys := by
    -- Every step preserves pre-existing addresses in a growing phase.
    obtain ⟨_,_,walk⟩ := run
    have monotone {u v : P.machine.State} {time peak} (w : Trace P.machine u v time peak) : u.heap.keys⊆v.heap.keys := by
      induction w with
      | refl => exact Finset.Subset.refl _
      | @step a _ _ _ _ st _ ih =>
        have step : a.heap.keys⊆_ := AllocationPhase.segment st (growth a.pc)
        exact step.trans ih
      | weaken _ _ _ ih => exact ih
    exact monotone walk (live hi)
  rw [view.heap,Arena.metadata_heap actual,same _ hi]

end DCH.IntervalTree.Sentinels.Symbolic.RecordKeys.NavigationArena
