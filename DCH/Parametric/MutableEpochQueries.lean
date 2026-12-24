module

public import DCH.Parametric.EpochQueryFields
public import DCH.Parametric.BaseQuerySnapshot
import Mathlib.Tactic

/-! Queries on the same six-field heap as native edits. A resident may
rebuild to any balanced tree representing its lines. Its concrete search
path and replies then define the reference for the adaptive contact query. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.SecondaryEpoch
open PointerMachine Parametric Incremental
open Parametric.SecondaryHeader
open Incremental.ResidentBase (Image)
open IntervalTree IntervalTree.Sentinels IntervalTree.Sentinels.Symbolic
open IntervalTree.BTree.Addressed.DirectoryMachine (Ratio)
open scoped Classical

def Residents (h : HeapFrame.Rows 6) (epoch : Mutable Base) (address : ℕ→ℕ) (image : ℕ→Image) :=
  ∀i∈epoch.tree.root.nodes,∃ a n,At h (address i) a (image (address i)) n ∧
    (image (address i)).points=BucketMemory.contents epoch.db i

def current (s : Mutable Base) (store : ℕ→Image) : Mutable Base :=
  {s with db:={s.db with heaps:=fun i => {s.db.heaps i with heap:=model (store i)}}}

private theorem layout_rep (l : Layout ℕ) (inputs : ℕ→Finset Point) (m : ℕ→Base) (cap : ℕ)
    (rep : ∀i∈l.names,∃ n≤cap,baseHeap.rep (m i) (inputs i) n) :
    Resident.Rep baseHeap.toVerticalHeap cap (l.resident m) (l.materialize inputs) := by
  induction l with
  | stop => exact .stop
  | slot u t ih =>
    obtain ⟨n,bound,local_⟩ := rep u List.mem_cons_self
    exact .slot local_ bound (ih (fun i hi => rep i (.tail _ hi)))
  | cut k l r il ir =>
    exact .cut k (il (fun i hi => rep i (List.mem_append_left _ hi))) (ir (fun i hi => rep i (List.mem_append_right _ hi)))

theorem current_rep {h j S tag epoch addr image} (geom : QueryRep j baseHeap.toVerticalHeap S tag epoch)
    (res : Residents h epoch addr image) : QueryRep j baseHeap.toVerticalHeap S tag (current epoch (image ∘ addr)) := by
  refine ⟨geom.geometry,?_,geom.budget⟩
  apply layout_rep
  intro i hi
  have active : i∈epoch.tree.root.nodes := by
    simpa only [current,decoded_names,BaseQuerySnapshot.layout_names,Root.nodes_real] using hi
  obtain ⟨a,n,old,points⟩ := res i active
  obtain ⟨k,cap,valid⟩ := BaseQuerySnapshot.resident_rep geom i active
  refine ⟨k,cap,?_⟩
  change baseHeap.rep (model (image (addr i))) (BucketMemory.contents epoch.db i) k
  rw [←points]
  exact ⟨rfl,rfl,old.state.input.distinct,points ▸ valid.2.2.2.1,old.state.geometry,rfl⟩

theorem vertical6_runs {j S tag epoch} (geom : QueryRep j baseHeap.toVerticalHeap S tag epoch)
    (q : Ratio) (s : Store 28 6) (address : ℕ→ℕ) (image : ℕ→Image)
    (rep : VerticalQueryMachine.RootAt address ((project s).base (K:=13)) (RecordKeys.Root.named tag epoch.tree.root))
    (num : s.reg 1=.scalar q.num) (den : s.reg 2=.scalar q.den) (res : Residents s.heap epoch address image) :
    let T := 40*((36*baseHeap.factor+13)*j)
    ∃ u ans,vertical6.Runs s u (35+(verticalRate+79)*T) (s.size+T) ∧
      PointReply (K:=19) u ans ∧ DirectionalAnswer S q.value ans ∧ u.heap=s.heap := by
  obtain ⟨t,ans,phases,out,correct,mem⟩ := vertical_phases geom q (project s) address image rep num den (by
    intro i hi
    have active := BaseQuerySnapshot.path_nodes _ _ i hi
    rw [BaseQuerySnapshot.root_names] at active
    obtain ⟨a,n,old,pop⟩ := res i active
    exact ⟨⟨a,old.readable⟩,pop ▸ BaseQuerySnapshot.resident_rep geom i active⟩)
  let u := RecordFields.store (Arena.metadata s.heap) t
  have go := phases.widen 0 _ (supported s) (collector_grows.bank 13) fold_stable
  rw [restore] at go
  refine ⟨u,ans,go.mono le_rfl (by simp [project,Store.size]),?_,correct,?_⟩
  · cases ans <;> exact out
  · change RecordFields.heap (Arena.metadata (F:=4) s.heap) t.heap=s.heap
    rw [mem];exact Arena.heap_project _

theorem contact6_runs {j S tag epoch} (geom : QueryRep j baseHeap.toVerticalHeap S tag epoch)
    (q : Point) (s : Store 29 6) (address : ℕ→ℕ) (image : ℕ→Image)
    (rep : RecordKeys.VerticalPathMachine.RootRep address (ContactQueryMachine.low ((project s).base (K:=13)))
      (RecordKeys.Root.named tag epoch.tree.root))
    (point : s.reg 1=.scalar q.1 ∧ s.reg 2=.scalar q.2) (res : Residents s.heap epoch address image) :
    let T := 40*((36*baseHeap.factor+13)*j)
    ∃ u ans,contact6.Runs s u (20+(contactRate+68)*T) s.size ∧ u.heap=s.heap ∧
      PointReply (K:=20) u ans ∧ ((Envelope.activity S q).Nonempty → BoundAnswer S q ans) := by
  have geom' := current_rep geom res
  obtain ⟨t,ans,run,mem,out,correct⟩ := contact_epoch geom' q (project s) address rep point (by
    dsimp only
    intro i hi
    have active := BaseQuerySnapshot.visit_nodes _ _ _ i hi
    rw [BaseQuerySnapshot.root_names] at active
    obtain ⟨a,n,old,_⟩ := res i active
    exact ⟨a,_,old.readable,rfl⟩)
  let u := RecordFields.store (Arena.metadata s.heap) t
  have go := contact_stable.runs (Arena.metadata s.heap) run
  rw [restore] at go
  refine ⟨u,ans,go.mono le_rfl (by simp [project,Store.size]),?_,?_,correct⟩
  · change RecordFields.heap (Arena.metadata (F:=4) s.heap) t.heap=s.heap;rw [mem];exact Arena.heap_project _
  · cases ans <;> exact out

end DCH.Primal.Physical.SecondaryEpoch
