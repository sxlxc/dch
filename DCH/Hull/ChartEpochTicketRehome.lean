module

public import DCH.Hull.ChartEpochTicketPublish
public import DCH.Hull.ChartEpochTicketSeed
public import DCH.Hull.ChartBucketFitBootstrap
import Mathlib.Tactic

/-! Transfer the primary bank and the unread journal across a framed endpoint publication. -/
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

open Buckets.Seek.Up.Flat
open Buckets.PairPage (mask mask_lookup mask_keys)
variable {src dst : Buckets.Renew.Mem} {out : Buckets.Epoch}
  {e : Buckets.Batch.Extras} {M n fee : ℕ}
  {post : Config} {rep₀ : Sentinels.Symbolic.Report}

theorem restore (reg : Registered bank a idx cs ⟨s.extra,h⟩ c f A)
    (root : s.extra (operand 105 1)=c.root)
    (cut : A.fallback=some fb) (arc : Archive c h f idx (frozen c f h) fb)
    (stable : Buckets.Stream.Stable c h f idx fb (s.extra (operand 105 2))) :
    Prepared a idx cs s h c f A := by
  obtain ⟨_,_,_,_,_,_,_,w,_,_,row,_,_,_,lay,_,_,off,fixed,_,queue⟩ := reg.queue
  have eq : row=fb := Option.some.inj (fixed.cut fb cut)
  subst row
  have keep : Preserves w (frozen c f h) := by
    intro i v rd
    rw [frozen,mask_lookup,ite_eq_right (off i (.inl (Finmap.mem_of_lookup_eq_some rd)))]
    exact lay.read _ _ rd
  exact ⟨reg,root,_,_,cut,arc,stable,queue.more keep⟩

theorem rehome (arc : Archive c h f idx q fb) (after_ : Buckets.At (atExtra post e) k g out)
    (resume : Buckets.Continuation c post (frozen c f h) (frozen c f h) fb)
    (source : Preserves (frozen c f h) (frozen (atExtra post e) g k))
    (before : src.heap=h ∪ frame)
    (after : dst.heap=k ∪ frame)
    (kept : Retained c src.heap dst.heap) :
    Publication c (atExtra post e) f g h k := by
  have remote (i) (hi : i∈h.keys) (off : i∉c.area f) :
      k.lookup i=h.lookup i ∧ i∉(atExtra post e).area g := by
    obtain ⟨v,rd⟩ := Finmap.mem_iff.mp hi
    have read := source i v (by rw [frozen,mask_lookup,ite_eq_right off];exact rd)
    have live := Finmap.mem_of_lookup_eq_some read
    change i∈(frozen (atExtra post e) g k).keys at live
    rw [frozen,mask_keys] at live
    have away := (Finset.mem_sdiff.mp live).2
    rw [frozen,mask_lookup,ite_eq_right away] at read
    exact ⟨read.trans rd.symm,away⟩
  refine ⟨resume.point,resume.tag,resume.exponent,resume.line,resume.labels,?_,
    fun i hi off => (remote i hi off).1,fun i hi off => (remote i hi off).2⟩
  intro i hi
  have live := line_live after_ ((resume.line i).mpr hi)
  change post.registry.nodes.address (.line i)∈k.keys at live
  rw [resume.labels i hi] at live
  have read := kept i hi
  rw [before,after,Finmap.lookup_union_left live,
    Finmap.lookup_union_left (line_live arc.index hi)] at read
  exact read

end Terminal

end DCH.Primal.Physical.ChartIndex.Growth.Epoch.Journal.Controller
