module

public import DCH.Hull.ChartEpochTicketRekey
import Mathlib.Tactic

/-! Reuse both the current page limits and the historical line records when a new line is registered. -/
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
theorem RetainedRows.archive (transfer : RetainedRows c d f base next)
    (keys : SameKeys c d idx) (update : Admission c d f h k) (old : Archive c base f idx q fb)
    (reg_ : Registered bank a idx cs ⟨s.extra,k⟩ d f A)
    (same : ∀i∈d.area f,next.lookup i=k.lookup i) (cut : A.fallback=some fb) :
    Archive d next f idx q fb := by
  have live := Buckets.Payload.kept old.reads
  have away (i) (hi : i∈q.keys) := Finset.disjoint_left.mp old.apart hi
  have valid : fb.Valid d.tag := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,lay,_,_,_,fixed,_⟩ := reg_.queue
    exact (lay.names.saved _ (fixed.cut _ cut)).2
  refine ⟨⟨transfer.routing keys update old.index.routing,reg_.joint.mono same,reg_.align,
    reg_.valid,reg_.distinct,?_⟩,old.dense,valid,?_,?_,?_,?_⟩
  · intro u hu
    rw [update.exponent]
    exact old.index.bound u ((update.active u).mp hu)
  · intro i row rd
    have hi := Finmap.mem_of_lookup_eq_some rd
    exact (transfer.kept i (live hi) (.inr (away i hi))).trans (old.reads _ _ rd)
  · exact Finset.disjoint_left.mpr fun i hi => transfer.off i (live hi) (away i hi)
  · intro i hi
    have line : c.line i := by
      by_contra miss
      exact hi (Registry.Native.unused_owner (k:=.canonical) old.index.joint.registry miss)
    obtain ⟨l,r,lo,hi,low,high⟩ := (old.endpoints i hi).keys
    rw [keys.bound] at low high
    rw [←update.line i line] at lo hi
    exact ⟨l,r,lo,hi,⟨low.1,Key.named_valid d.tag _⟩,⟨high.1,Key.named_valid d.tag _⟩⟩
  · intro i hi
    have active := (update.active i).mp hi
    obtain ⟨row,u,v,l,r,rd,to_,rk,lo,hi,x,y⟩ := old.limits i active
    rw [keys.site] at x y
    rw [update.page,transfer.header _ (old.index.joint.allocated _ active)]
    exact ⟨row,u,v,l,r,rd,to_,rk,lo,hi,⟨x.1,Key.named_valid d.tag _⟩,⟨y.1,Key.named_valid d.tag _⟩⟩

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
