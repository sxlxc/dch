module

public import DCH.Hull.ChartBucketRoom
import Mathlib.Tactic

/-! Costed symbolic line editor. The executable arguments contain the
line descriptor, the chosen page, its proposed activity interval and
the chunk endpoints. Old owners and containment decisions are read or
computed by the program. The postcondition supplies the archive for the
next editor call and all split witnesses for occupied canonical lists. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Write
open PointerMachine HeapFrame IntervalTree Parametric
open IntervalTree.Sentinels.Symbolic.RecordKeys
open BucketMemory.Native (UniqueAt)
open scoped Classical

variable {c : Config} {q : Rows 6} {m : Fleet} {epoch : Epoch} {fb : Row}
variable {s : Mem} {i : ℕ} {d : Request}

theorem inputs (a : Archive c s.heap m epoch q fb) (handles : Handles c q fb s d)
    (unique : UniqueAt c.point epoch.db i) (bound : Bounded c (written c epoch i d)) :
    Inputs c epoch i (main s) (packet c d) := by
  cases d with
  | none => exact handles.1
  | some v =>
    obtain ⟨active,target,pair,_⟩ := handles
    refine ⟨target,active,?_⟩
    cases own : epoch.db.links.actual.owner i with
    | none => exact ⟨unique,a.insertion_room unique own bound⟩
    | some u =>
      have alive := a.index.joint.registry.room .actual i u own
      exact ⟨a.extent u alive _ _ _ pair,fun fail => a.transfer_room own fail bound⟩

theorem registered_unique (a : Archive c s.heap m epoch q fb) (line : c.line i)
    (injective : Set.InjOn c.point {j | c.line j}) : UniqueAt c.point epoch.db i := by
  intro j used eq
  have live : c.line j := by
    by_contra miss
    exact used (Registry.Native.unused_owner (k:=.actual) a.index.joint.registry miss)
  exact injective live line eq

abbrev result (c : Config) (epoch : Epoch) (i : ℕ) (d : Request) : Epoch :=
  (IntervalTree.Sentinels.Symbolic.write baseHeap.toVerticalHeap c.point
    (IntervalTree.Sentinels.Symbolic.powers c.tag) epoch i d).ret.data

theorem editor_runs (s : Mem) (a : Archive c s.heap m epoch q fb) (line : c.line i)
    (ptr : s.reg (arg 0)=.ptr (c.registry.nodes.address (.line i))) (d : Request)
    (handles : Handles c q fb s d) (unique : UniqueAt c.point epoch.db i)
    (bound : Bounded c (result c epoch i d)) :
    ∃t b k,Completed NavigationCompare.clock c s t m b epoch (result c epoch i d) i d k ∧
      Archive (nextConfig c s i) t.heap b (result c epoch i d) q fb := by
  unfold result at *
  rw [←written_eq] at bound ⊢
  obtain ⟨t,b,k,done⟩ := runs le_rfl s a.index line ptr d (inputs a handles unique bound) bound
  exact ⟨t,b,k,done,done.archived a handles⟩

/-- At an epoch boundary, the geometric shadow already proves the bound
on history. No numerical capacity assumption is needed there. -/
theorem bounded_of_witness {S : Finset Point} {η : ℝ} (large : 256≤c.exponent)
    (w : IntervalTree.Sentinels.Symbolic.Witness c.exponent baseHeap.toVerticalHeap S c.tag epoch η) :
    Bounded c epoch := by
  have db : epoch.db=Relabel.buckets w.order.toOrderEmbedding w.shadow.db :=
    congrArg (fun a => a.db) w.state
  obtain ⟨parts,origin⟩ := w.rep.packed
  intro u
  rw [db]
  exact Maintenance.secondary_history large _ _ w.rep.tree w.rep.bounded w.rep.home _ w.rep.store
    w.rep.inj _ w.count parts origin u (w.rep.dense u)

theorem editor_of_witness {S : Finset Point} {η : ℝ}
    (s : Mem) (a : Archive c s.heap m epoch q fb) (line : c.line i)
    (ptr : s.reg (arg 0)=.ptr (c.registry.nodes.address (.line i))) (d : Request)
    (handles : Handles c q fb s d) (injective : Set.InjOn c.point {j | c.line j})
    (large : 256≤c.exponent)
    (w : IntervalTree.Sentinels.Symbolic.Witness c.exponent baseHeap.toVerticalHeap S c.tag
      (result c epoch i d) η) :
    ∃t b k,Completed NavigationCompare.clock c s t m b epoch (result c epoch i d) i d k ∧
      Archive (nextConfig c s i) t.heap b (result c epoch i d) q fb :=
  editor_runs s a line ptr d handles (registered_unique a line injective) (bounded_of_witness large w)

end DCH.Primal.Physical.ChartIndex.Buckets.Write
