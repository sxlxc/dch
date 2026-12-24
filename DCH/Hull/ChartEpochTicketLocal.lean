module

public import DCH.Hull.ChartEpochTicketDiscard
public import DCH.Hull.ChartEpochTicketRenew
import Mathlib.Tactic

/-! A restricted read footprint supports repeated queryable updates. It follows the resident image when a deletion triggers a rebuild. -/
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

/-- The read-only part of the query structure is carried by protected
rows. The remaining records are exactly the mutable resident area. -/
structure LocalIndex (c : Config) (h : Rows 6) (f : Fleet) (idx : Buckets.Epoch)
    (side : Word) (A : ArchiveRows) : Prop where
  data : ∃base q fb,Archive c base f idx q fb ∧ Buckets.Stream.Stable c base f idx fb side ∧
    Preserves base h ∧ base.keys \ c.area f ⊆ A.rows.keys ∧ A.fallback=some fb

theorem LocalIndex.expand (old : LocalIndex c h f idx side A) :
    ∃q fb,Archive c h f idx q fb ∧ Buckets.Stream.Stable c h f idx fb side ∧
      A.fallback=some fb := by
  obtain ⟨base,q,fb,archive,⟨d,tree,read,off⟩,kept,_,cut⟩ := old.data
  exact ⟨q,fb,Buckets.LeafPage.lift_archive archive kept,
    ⟨d,tree,fun i r rd => kept _ _ (read i r rd),off⟩,cut⟩

theorem LocalIndex.move (old : LocalIndex c h f idx side A)
    (before : Preserves A.rows h) (after_ : Preserves A.rows k)
    (kept : ∀i∈c.area f,k.lookup i=h.lookup i) : LocalIndex c k f idx side A := by
  obtain ⟨base,q,fb,archive,stable,read,small,cut⟩ := old.data
  refine ⟨base,q,fb,archive,stable,?_,small,cut⟩
  intro i r rd
  by_cases mem : i∈c.area f
  · exact (kept i mem).trans (read _ _ rd)
  obtain ⟨v,hit⟩ := Finmap.mem_iff.mp (small (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd,mem⟩))
  exact (after_ i v hit).trans ((before i v hit).symm.trans (read _ _ rd))

theorem LocalIndex.erase (old : LocalIndex c h f idx side A)
    (step : c.step h k f g (Buckets.discard c idx l).db)
    (done : ∀u,¬(Buckets.discard c idx l).db.links.dirty u) :
    LocalIndex c k g (Buckets.discard c idx l) side A := by
  obtain ⟨base,q,fb,archive,stable,read,small,cut⟩ := old.data
  obtain ⟨extra,heap,dis⟩ := Buckets.First.extract read
  have eq := heap.trans (Finmap.union_comm_of_disjoint dis)
  have apart : base.Disjoint extra := fun i hi he => dis i he hi
  have keep : Preserves extra k := by
    intro i v rd
    exact (step.foreign archive.index.joint.live eq apart i (Finmap.mem_of_lookup_eq_some rd)).1.trans rd
  obtain ⟨after_,split_,free⟩ := Buckets.First.extract keep
  have local_ := step.restrict archive.index.joint.live eq apart split_ free
  obtain ⟨updated,_⟩ := archive.discard (Or.inr done) local_
  refine ⟨after_,q,fb,updated,Buckets.Split.stable stable local_ rfl,?_,?_,cut⟩
  · rw [split_];exact Buckets.First.retain _ _
  · exact local_.frame.keys ▸ small

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
