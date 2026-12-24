module

public import DCH.Hull.ChartEpochTicketReindex
import Mathlib.Tactic

/-! Recover the private query footprint after insertion using the registry records already present in the combined heap. -/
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

variable {d : Config} {base next q : Rows 6}

open Buckets (Routing)
open BucketMemory.Native.Historical (SideAt)
theorem LocalIndex.admitLine (old : LocalIndex c h f idx side A)
    (read : Preserves A.rows h) (keys : SameKeys c d idx) (update : Admission c d f h k)
    (reg_ : Registered bank a idx cs ⟨s.extra,k⟩ d f A) :
    LocalIndex d k f idx side A := by
  obtain ⟨base,q,fb,archive,stable,keep,small,cut⟩ := old.data
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,fixed,_⟩ := reg_.queue
  let drop := k.keys \ (d.area f ∪ A.rows.keys)
  let next := Buckets.PairPage.mask k drop
  have same (i) (hi : i∈d.area f ∪ A.rows.keys) : next.lookup i=k.lookup i := by
    unfold next
    rw [Buckets.PairPage.mask_lookup,ite_eq_right (show i∉drop from
      fun hd => (Finset.mem_sdiff.mp hd).2 hi)]
  have region (i) (hi : i∈ResidentFleet.region c.pages f) : next.lookup i=base.lookup i := by
    have here : i∈c.area f := Finset.mem_union_left _ hi
    have after_ : i∈d.area f := Finset.mem_union_left _ (by rw [update.pages];exact hi)
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp (archive.index.joint.live here)
    exact (same _ (Finset.mem_union_left _ after_)).trans
      ((update.rows _ here).trans ((keep _ _ rd).trans rd.symm))
  have transfer : RetainedRows c d f base next := by
    constructor
    · intro i hi why
      rcases why with page|off
      · exact region _ (Finset.mem_biUnion.mpr ⟨i,page,Finset.mem_insert_self ..⟩)
      · have saved := small (Finset.mem_sdiff.mpr ⟨hi,off⟩)
        obtain ⟨v,rd⟩ := Finmap.mem_iff.mp saved
        obtain ⟨row,lb⟩ := Finmap.mem_iff.mp hi
        rw [same i (Finset.mem_union_right _ saved),fixed.read _ _ rd,←read _ _ rd,keep _ _ lb,lb]
    · intro i hi off
      exact (fixed.fixed i (small (Finset.mem_sdiff.mpr ⟨hi,off⟩))).1
    · intro i hi
      exact region _ (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_insert_of_mem (Finset.mem_insert_self ..)⟩)
  exact ⟨next,q,fb,transfer.archive keys update archive reg_ (fun i hi => same i
    (Finset.mem_union_left _ hi)) cut,transfer.stable keys update archive.index.routing stable,
    Buckets.PairPage.mask_keep _ _,by
      simp only [next,Buckets.PairPage.mask_keys,drop,Finset.subset_iff,Finset.mem_sdiff,Finset.mem_union]
      tauto,cut⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
