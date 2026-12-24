module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationBases
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationHits
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PinPrepared
import Mathlib.Tactic

/-! The replayed hit table, hull splice, and normalized splitters certify a mounted graph. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreFront DisjointCoreWindow PerturbCmp Filter
open SpineCore SpineBack MergerBands
open DCH.JoinDelete.Physical (Directory)
open TieBookWrapper (Heap Name Split volume values delivered)
open scoped Classical
open Start.Launch (StageWidth Report Register Refreshed)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Start.Memory} {mid : Start.CursorMem}
  {job : Start.Work root I J K G u b flip p xs h f src out}
open Start
open Start.Refinement (First RunMem Slots arena active)
open TwoPhaseEngine
open DisjointCoreTwoPhase (R_tp port saved)
open GuardWindowBridge.Schedule (Event)
variable {a : Start.Enclosed job mid} {target : RunMem} {elapsed : ℕ} {τ : Params}
  {N : ℕ} {events : List Event} {div : Heap}

open DisjointCoreTwoPhase
open GuardWindowBridge Schedule
open CertRefine.Seed (Contains)
variable {s y : DisjointCoreTwoPhase.State} {work : ℕ} {initial final : Refine.Scratch}
  {archive : Heap}

variable {first : First a target elapsed τ}

namespace Block
open Retiring
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)


open DisjointCoreCreate.Relabel (Links)
variable {ids : List ℕ} {tags : Links} {x : Data} {tab : IncidentTable}
  {base : Heap} {D : Directory} {P : Invariant}

open Indexing hiding Routed
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)




variable {placed : Heap} {u' : Name} {w : SpineBack.Window} {k : ℕ}

structure Image (D : Directory) (x : Data) (tags : Links) (u' : Name) (w : SpineBack.Window)
    (base placed : Heap) (tab : IncidentTable) where
  graph : Graph x c.plan.hull.root base
  book : Catalog c.plan x J G u'
  owner : ∀ s ∈ x.both, ∀ o ∈ s.owner, DisjointCoreCreate.Bridge.OwnerAt x s o
  span : ∀ d, ∀ z ∈ ctx.bg.stock d, z.owner = none →
    DisjointCoreCreate.Log.Slice x d (DisjointCoreCreate.Incident.site tags z)
  marks : DisjointCoreBack.Marks x
  slots : a'.Slots x tags tab
  origins : Origins.Exact x tab
  contacts : ∀ v ∈ x.all, OwnerSlots x v (tab v)
  placedRows : Placement base placed x.all.toFinset tab
  incoming : Repair.Prepared x tab w J G root placed
    (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core)

theorem vacant (layout : Placement base placed x.all.toFinset tab)
    (ready : Restored x placed
      (c.plan.hull.heap (values D J G u') (delivered I J p) a'.core)) (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (free : job.x.Unanchored) (old : SpineFront.HistoricalTips job.x I K b)
    (_search : Bridge.Searches job events div) (fc : Predict q c a'.ids x tags) :
    x.Unanchored := by
  obtain ⟨lo,hi,lane,pair,w,e,wl,er,dis,win,read⟩ := c
  have l : lo = _ := a'.left
  have r : hi = _ := a'.right
  subst lo hi
  have batch := ctx.batch
  have ch := q.selected.choice
  have image := a'.image
  obtain ⟨_,sp,_⟩ := a'.tape
  exact batch.publish_free actual edit wl er a'.prepared ch.west_ ch.east_ image
    free (old_index job).2 old ch.lo ch.hi a'.run a'.cover a'.alloc fc a'.transition
    sp layout ready

variable {a'} (img : a'.Image D x tags u' w base placed tab)
include img

theorem Image.mounted (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (free : job.x.Unanchored) (old : SpineFront.HistoricalTips job.x I K b) (search : Bridge.Searches job events div)
    (prior : AtView D root I K u k h job.x p)
    (packet : ∀ v ∈ job.vs, ∀ i ∈ v.base, i = D.base v.point.pt)
    (fc : Predict q c a'.ids x tags)
    (rim : IndexedHull.Updated job.x x c.win D I J K G p u u') :
    Mounted D I J K G p u u' c.plan x base ∧ x.Unanchored := by
  have nil := a'.vacant img.placedRows img.incoming.restored actual edit free old search fc
  obtain ⟨_,names,_,trace,arcs⟩ := rim
  refine ⟨⟨img.graph,names,arcs,img.book,Predict.base_rows fc prior img.graph packet,
    trace,?_,img.owner,fc.index ctx.sound (old_index job).1 img.span,
    Or.inr nil,img.marks⟩,nil⟩
  obtain ⟨left,right,eq⟩ := trace
  rw [eq]
  let is := c.win.pre :: (Hull.ids (values D J G u') (delivered I J p) ++ [c.win.post])
  have sub : is.Sublist (left ++ (is ++ right)) :=
    (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
  simpa only [is,List.cons_append,List.append_assoc,List.nil_append] using! sub

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
