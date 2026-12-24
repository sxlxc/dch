module

public import DCH.Hull.ChartBucketSplitHomes
import Mathlib.Tactic

/-! A split changes canonical owners and evacuates one resident.
The real split projection proves validity, density and monotonicity
of the exceptional-line potential for the same symbolic execution. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets.Split
open PointerMachine HeapFrame IntervalTree Parametric Perturb Filter
open Sentinels.Symbolic.RecordKeys (Row)
open Sentinels.Symbolic (powers realBounds)
open BucketMemory (Valid Distinct)
open scoped Classical

def result (c : Config) (epoch : Epoch) (ev : Event) : Epoch :=
  {epoch with db := (Sentinels.Symbolic.split baseHeap.toVerticalHeap c.point (powers c.tag)
    epoch.bounds epoch.db ev).ret.data}

variable {c : Config} {h k : Rows 6} {m b : Fleet} {epoch : Epoch} {ev : Event} {q : Rows 6} {fb : Row}

theorem classified_valid (old : At c h m epoch) (event : Event) :
    Valid baseHeap.toVerticalHeap c.point (classified c epoch event).db ∧
    Distinct c.point (classified c epoch event).db ∧
    (classified c epoch event).db.links.actual=epoch.db.links.actual := by
  obtain ⟨η,eq⟩ := (Sentinels.Symbolic.splitHomes_real c.tag epoch.bounds event epoch.db.links).2.exists
  have same : (Registry.splitHomes epoch.db.links (event.real c.tag η) (realBounds c.tag η epoch.bounds)).ret=
      (classified c epoch event).db.links := congrArg Cslib.Algorithms.Lean.TimeM.ret eq
  obtain ⟨valid,actual,_,_⟩ := Registry.splitHomes_ok epoch.db.links old.valid.1
    (event.real c.tag η) (realBounds c.tag η epoch.bounds)
  rw [same] at valid actual
  refine ⟨⟨valid,old.valid.2.1,?_⟩,?_,actual⟩
  · intro p u
    rw [actual];exact old.valid.2.2 p u
  · unfold Distinct;rw [actual];exact old.distinct

structure Facts (c : Config) (epoch next : Epoch) : Prop where
  valid : Valid baseHeap.toVerticalHeap c.point next.db
  live : ∀i,next.db.links.actual.owner i≠none → epoch.db.links.actual.owner i≠none
  canonical : ∀i,next.db.links.canonical.owner i≠none → epoch.db.links.canonical.owner i≠none
  dense : ∀u,¬epoch.db.links.dirty u → ¬next.db.links.dirty u
  bad : BucketMemory.bad c.heads next.db.links ≤ BucketMemory.bad c.heads epoch.db.links

theorem facts (old : At c h m epoch) (event : Event) : Facts c epoch (result c epoch event) := by
  obtain ⟨η,eq⟩ := (Sentinels.Symbolic.split_real baseHeap.toVerticalHeap c.point c.tag
    epoch.bounds epoch.db event).2.exists
  let z := (BucketMemory.split baseHeap.toVerticalHeap c.point (realBounds c.tag η epoch.bounds)
    epoch.db (event.real c.tag η)).ret
  have same := congrArg Cslib.Algorithms.Lean.TimeM.ret eq
  change z=(result c epoch event).db at same
  obtain ⟨valid,home,actual,_⟩ := BucketMemory.split_ok _ _ (realBounds c.tag η epoch.bounds)
    _ old.valid (event.real c.tag η)
  constructor
  · rw [←same];exact valid
  · intro i owned free
    rw [←same] at owned
    have at_ : z.links.actual.owner i=_ := actual i
    rw [at_,free] at owned
    simp at owned
  · intro i owned free
    rw [←same,show z.links.canonical.owner=_ from home] at owned
    simp [BucketMemory.moveHome,free] at owned
  · intro u dense
    rw [←same];exact BucketMemory.split_density _ _ _ _ old.valid _ _ dense
  · rw [←same]
    exact Finset.sum_le_sum fun j _ => Finset.card_le_card (BucketMemory.split_extras _ _ _ _ old.valid _ j)

theorem restore (old : Archive c h m epoch q fb) (bound : Bounded c (result c epoch ev))
    (step : c.step h k m b (result c epoch ev).db) :
    Archive c k b (result c epoch ev) q fb ∧ c.space k b≤c.space h m := by
  have ok := facts old.index ev
  have distinct : Distinct c.point (result c epoch ev).db :=
    fun i j hi hj eq => old.index.distinct i j (ok.live _ hi) (ok.live _ hj) eq
  have done : At c k b (result c epoch ev) := old.index.after step ok.valid distinct (fun i _ => bound i)
  have out (i) (hi : i∈q.keys) := Finset.disjoint_left.mp old.apart hi
  have live := Payload.kept old.reads
  refine ⟨⟨done,fun i => ok.dense _ (old.dense _),old.fallback,?_,?_,
    fun i hi => old.endpoints i (ok.canonical i hi),?_⟩,old.index.space_nonincreasing done step ok.live⟩
  · intro i row rd
    have hi := Finmap.mem_of_lookup_eq_some rd
    exact (step.frame.rows i (live hi) (out i hi)).trans (old.reads _ _ rd)
  · exact Finset.disjoint_left.mpr fun i hi => step.frame.free (live hi) (out i hi)
  · intro j hj
    obtain ⟨row,s,aux,l,r,rd,to_,rk,lo,hi,x,y⟩ := old.limits j hj
    have used := old.index.joint.allocated j hj
    obtain ⟨new,read_,_⟩ := (step.joint.fleet.slots (c.page j) used).header
    have same := step.extents (c.page j) used
    rw [step.headers] at read_
    rw [read_,rd] at same
    have port := congrArg Prod.fst (Option.some.inj same)
    refine ⟨new,s,aux,l,r,?_,port.trans to_,rk,lo,hi,x,y⟩
    rw [step.headers]
    exact read_

theorem stable {w} {out : Epoch} (old : Stream.Stable c h m epoch fb w)
    (step : c.step h k m b out.db) (eq : out.tree=epoch.tree) :
    Stream.Stable c k b out fb w := by
  obtain ⟨d,a,keep,free⟩ := old.footprint
  have live := Payload.kept keep
  refine ⟨d,⟨?_,?_⟩,?_,?_⟩
  · rw [eq];exact a.hierarchy
  · rw [eq];exact a.links
  · intro i row rd
    have hi := Finmap.mem_of_lookup_eq_some rd
    have same : k.lookup i=h.lookup i := (free i hi).elim (step.pages i) (step.frame.rows i (live hi))
    exact same.trans (keep _ _ rd)
  · exact fun i hi => (free i hi).imp_right (step.frame.free (live hi))

end DCH.Primal.Physical.ChartIndex.Buckets.Split
