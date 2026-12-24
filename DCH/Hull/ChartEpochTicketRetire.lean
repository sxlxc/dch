module

public import DCH.Hull.ChartEpochTicketReplay
import Mathlib.Tactic

/-! Transport the restricted query index across a publication that retires lines without inserting new endpoints. -/
@[expose] public section
noncomputable section
namespace DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
open PointerMachine HeapFrame Parametric Kinetic IntervalTree Outer.Catalog
open scoped Classical

variable {σ : Type} {ops : Merger.Operations σ}
  {rep : σ → Merger.Inputs → Merger.LocatorTable → Prop} {φ : σ → ℕ} {C : ℕ}
  {hs : Merger.Spec ops rep φ C} {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {j K : ℕ} {X : Index hp} {mono : Monotone D} {P : Controller hs hp K}


open Buckets (Config Fleet Archive)
open Buckets.Renew
open Buckets.Renew.JournalAdapter (operand localStore Work Preserved duration multiplier)
open Buckets.Batch (atExtra)
open Slot.Primary.Lift
open Sentinels.Symbolic (Report)
open Sentinels.Symbolic.RecordKeys
open BucketMemory.Native.Historical (Preserves)
namespace Terminal

variable {a : State hs baseHeap j} {s t : Work 105} {h frame : Rows 6} {c : Config}
  {f : Fleet} {idx : Buckets.Epoch} {cs : List SCall} {cmd : SCall}
  {ids : List ℕ} {rs : List Sentinels.Symbolic.Report}

open BucketMemory.Native (roomPeak roomCost)
variable {l : ℕ}

variable {A : ArchiveRows} {k : Rows 6} {g : Fleet} {p : Point}
  {fb : Sentinels.Symbolic.RecordKeys.Row} {side : Word}

open Maintenance Perturb Filter
variable {η : ℝ}
variable {out : Buckets.Epoch} {e : Buckets.Batch.Extras} {q w : Rows 6}


/-- Restrict a publication to a smaller archive of historical keys.
Neither the input stack nor the current journal is required on this archive. -/
theorem restrict_archive (old : Archive c h f idx q fb)
    (step : (atExtra c e).step h k f g out.db)
    (new : Archive (atExtra c e) frame g out w fb)
    (keys : Buckets.Support.Catalog (atExtra c e) q out fb)
    (tree : out.tree=idx.tree) :
    Archive (atExtra c e) k g out q fb := by
  have prior : Buckets.Routing (atExtra c e) h f idx :=
    ⟨old.index.routing.rows,old.index.routing.active⟩
  have next : Buckets.Routing (atExtra c e) k g out := by
    have near := prior.after step
    refine ⟨?_,?_⟩
    · rw [tree];exact near.rows
    · rw [tree];exact near.active
  have off (i) (hi : i∈q.keys) := Finset.disjoint_left.mp old.apart hi
  have live := Buckets.Payload.kept old.reads
  refine ⟨⟨next,step.joint,step.aligned,new.index.valid,new.index.distinct,new.index.bound⟩,
    new.dense,old.fallback,?_,?_,keys,?_⟩
  · intro i row rd
    have hi := Finmap.mem_of_lookup_eq_some rd
    exact (step.frame.rows i (live hi) (off i hi)).trans (old.reads _ _ rd)
  · exact Finset.disjoint_left.mpr fun i hi => step.frame.free (live hi) (off i hi)
  · intro j hj
    rw [tree]
    obtain ⟨row,u,aux,l,r,rd,to_,rk,lo,hi,x,y⟩ := old.limits j hj
    have used := old.index.joint.allocated j hj
    obtain ⟨head,read_,_⟩ := (step.joint.fleet.slots (c.page j) used).header
    have same := step.extents (c.page j) used
    rw [step.headers] at read_
    rw [read_,rd] at same
    have port := congrArg Prod.fst (Option.some.inj same)
    refine ⟨head,u,aux,l,r,?_,port.trans to_,rk,lo,hi,x,y⟩
    rw [step.headers]
    exact read_

theorem LocalIndex.retire {roots : BlockImage j → Prop} (old : LocalIndex c h f idx side A)
    (step : (atExtra c e).step h k f g out.db)
    (new : Prepared a out cs t k (atExtra c e) g A roots)
    (keys : ∀src row, A.fallback=some row → Buckets.Support.Catalog c src idx row →
        Buckets.Support.Catalog (atExtra c e) src out row)
    (tree : out.tree=idx.tree) :
    LocalIndex (atExtra c e) k g out side A := by
  obtain ⟨base,q,fb,archive,stable,read,small,cut⟩ := old.data
  obtain ⟨w,row,cut',large,_⟩ := new.data
  cases Option.some.inj (cut.symm.trans cut')
  obtain ⟨extra,heap,dis⟩ := Buckets.First.extract read
  have eq := heap.trans (Finmap.union_comm_of_disjoint dis)
  have apart : base.Disjoint extra := fun i hi he => dis i he hi
  have keep : Preserves extra k := by
    intro i v rd
    exact (step.foreign archive.index.joint.live eq apart i (Finmap.mem_of_lookup_eq_some rd)).1.trans rd
  obtain ⟨after_,split_,free⟩ := Buckets.First.extract keep
  have local_ := step.restrict archive.index.joint.live eq apart split_ free
  have updated := restrict_archive archive local_ large (keys _ _ cut archive.endpoints) tree
  refine ⟨after_,q,fb,updated,Buckets.Split.stable (stable.relabel e) local_ tree,?_,?_,cut⟩
  · rw [split_];exact Buckets.First.retain _ _
  · exact local_.frame.keys ▸ small

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
