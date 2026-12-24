module

public import DCH.Hull.ChartBucketSplitOutcome
import Mathlib.Tactic

/-! An external erase detaches an optional retained line. No canonical entry changes and the number of extra residents can only fall. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Buckets
open PointerMachine HeapFrame IntervalTree Parametric
open Sentinels.Symbolic.RecordKeys (Row)
open BucketMemory (Valid Distinct)
open scoped Classical

variable {c : Config} {h k : Rows 6} {m b : Fleet} {epoch : Epoch} {q : Rows 6} {fb : Row} {i : ℕ}

def discard (c : Config) (epoch : Epoch) (i : ℕ) : Epoch :=
  {epoch with db:=(BucketMemory.erase baseHeap.toVerticalHeap c.point epoch.db i).ret}

theorem discard_history (c : Config) (epoch : Epoch) (i u : ℕ) :
    ((discard c epoch i).db.heaps u).epoch.history≤(epoch.db.heaps u).epoch.history := by
  unfold discard BucketMemory.erase
  cases hit : epoch.db.links.actual.owner i with
  | none => exact le_rfl
  | some j =>
    by_cases same : u=j
    · subst j
      simp only [Function.update_self,BucketMemory.Native.erase_epoch]
      have sub := (epoch.db.heaps u).epoch.subset
      simp only [Rebuild.Epoch.delete]
      split <;> dsimp only <;> omega
    · simp [Function.update_of_ne same]

theorem discard_facts (old : At c h m epoch) (reason : epoch.db.links.canonical.owner i=none ∨
      ∀u,¬(Buckets.discard c epoch i).db.links.dirty u) :
    Split.Facts c epoch (discard c epoch i) := by
  let out := discard c epoch i
  obtain ⟨valid,_,home,actual,_⟩ :=
    BucketMemory.erase_ok _ _ _ old.valid old.distinct i
  change out.db.links.canonical=epoch.db.links.canonical at home
  change out.db.links.actual.owner=Function.update epoch.db.links.actual.owner i none at actual
  have previous (j u) (member : out.db.links.actual.owner j=some u) :
      epoch.db.links.actual.owner j=some u := by
    rw [actual] at member
    by_cases eq : j=i
    · subst j; simp at member
    · exact (Function.update_of_ne eq ..).symm.trans member
  have fewer (u) : Registry.extra out.db.links u⊆Registry.extra epoch.db.links u := by
    intro j hj
    obtain ⟨live,miss⟩ := ((Registry.populations valid.1 u).2.2.1 j).mp hj
    change out.db.links.canonical.owner j≠some u at miss
    rw [home] at miss
    exact ((Registry.populations old.valid.1 u).2.2.1 j).mpr ⟨previous j u live,miss⟩
  refine ⟨valid,?_,?_,?_,Finset.sum_le_sum fun u _ => Finset.card_le_card (fewer u)⟩
  · intro j used
    obtain ⟨u,own⟩ := Option.ne_none_iff_exists'.mp used
    exact Option.ne_none_iff_exists'.mpr ⟨u,previous j u own⟩
  · change ∀j,out.db.links.canonical.owner j≠none → _
    rw [home]
    exact fun _ z => z
  · intro u dense
    rcases reason with gone|after
    case inr => exact after u
    have remains : Registry.fixed epoch.db.links u⊆Registry.fixed out.db.links u := by
      intro j hj
      obtain ⟨mem,canon⟩ := ((Registry.populations old.valid.1 u).2.2.2.1 j).mp hj
      have ne : j≠i := by intro e;subst j;rw [gone] at canon;contradiction
      apply ((Registry.populations valid.1 u).2.2.2.1 j).mpr
      change out.db.links.actual.owner j=some u ∧ out.db.links.canonical.owner j=some u
      rw [home,actual,Function.update_of_ne ne];exact ⟨mem,canon⟩
    exact (Registry.dense_iff valid.1 u).mpr ((Finset.card_le_card (fewer u)).trans
      (((Registry.dense_iff old.valid.1 u).mp dense).trans (Finset.card_le_card remains)))


theorem Archive.discard (old : Archive c h m epoch q fb)
    (reason : epoch.db.links.canonical.owner i=none ∨
      ∀u,¬(Buckets.discard c epoch i).db.links.dirty u)
    (step : c.step h k m b (Buckets.discard c epoch i).db) :
    Archive c k b (Buckets.discard c epoch i) q fb ∧ c.space k b≤c.space h m ∧
      BucketMemory.bad c.heads (Buckets.discard c epoch i).db.links ≤
        BucketMemory.bad c.heads epoch.db.links := by
  have ok := discard_facts old.index reason
  have distinct : Distinct c.point (Buckets.discard c epoch i).db :=
    fun l j hl hj eq => old.index.distinct l j (ok.live _ hl) (ok.live _ hj) eq
  have done : At c k b (Buckets.discard c epoch i) := old.index.after step ok.valid distinct
    (fun u hu => (discard_history c epoch i u).trans (old.index.bound u hu))
  have out (i) (hi : i∈q.keys) := Finset.disjoint_left.mp old.apart hi
  have live := Payload.kept old.reads
  refine ⟨⟨done,fun i => ok.dense _ (old.dense _),old.fallback,?_,?_,
    fun i hi => old.endpoints i (ok.canonical i hi),?_⟩,old.index.space_nonincreasing done step ok.live,ok.bad⟩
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

end DCH.Primal.Physical.ChartIndex.Buckets
