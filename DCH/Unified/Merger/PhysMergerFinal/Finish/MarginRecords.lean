module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationBody
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RecordValues
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutPayloadReady
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutInputs
import Mathlib.Tactic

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



open ArchivePath (Walk)
open Indexing (PlainImage)
open BackPrep (FreshSites)
open CrossingWire (sideSites)
variable (ctx : Context q) (image : PlainImage ctx.archive (sta q) ctx.rows)
  (leftPath : Walk ctx.archive 1 ((sta q).map SiteData.addr))
  (rightPath : Walk ctx.archive 1 (ctx.rows.map SiteData.addr))

theorem Context.single (d : Bool) (nd : ((plainSide b d (sta q) ctx.rows).map SiteData.addr).Nodup)
    (walk : Walk ctx.archive 1 ((plainSide b d (sta q) ctx.rows).map SiteData.addr)) :
    ∃ sites : FreshSites (ctx.side q d),
      Fresh ctx.archive ctx.items b d (sta q) ctx.rows ctx.wire sites := by
  have path : Walk (wireFrame ctx.archive ctx.base f) 1
      ((plainSide b d (sta q) ctx.rows).map SiteData.addr) :=
    walk.move fun _ _ _ rd => ⟨_,TieBookWrapper.leftRead rd,rfl⟩
  obtain ⟨sites,eq,cross,ready,_⟩ := WireToBack.freshSites_of_crossingWire
    (z:=ctx.side q d) ctx.batch.after_ d _ (by simp [Context.side,Basis.segment]) nd path
  exact ⟨_,eq,cross,by rw [eq];exact fun _ m => walk.member m,ready⟩

include image leftPath rightPath
theorem Context.sides :
    ∃ west : FreshSites (ctx.side q false), ∃ east : FreshSites (ctx.side q true),
        Fresh ctx.archive ctx.items b false (sta q) ctx.rows ctx.wire west ∧
        Fresh ctx.archive ctx.items b true (sta q) ctx.rows ctx.wire east ∧
        List.Disjoint west.plain east.plain := by
  let sta := sta q
  let change := ctx.rows
  have all : (sta.map SiteData.addr ++ change.map SiteData.addr).Nodup := by
    rw [←List.map_append]
    exact (address_list _).nodup image.simple
  obtain ⟨n,m,dis⟩ := List.nodup_append.mp all
  have each (d : Bool) : ((plainSide b d sta change).map SiteData.addr).Nodup ∧
      Walk ctx.archive 1 ((plainSide b d sta change).map SiteData.addr) := by
    unfold plainSide
    split
    · exact ⟨m,rightPath⟩
    exact ⟨n,leftPath⟩
  obtain ⟨w,hw⟩ := ctx.single q false (each false).1 (each false).2
  obtain ⟨e,he⟩ := ctx.single q true (each true).1 (each true).2
  refine ⟨w,e,hw,he,?_⟩
  rw [hw.plain,he.plain]
  have different : List.Disjoint (sta.map SiteData.addr) (change.map SiteData.addr) :=
    fun {_} a b => dis _ a _ b rfl
  by_cases q : b = false
  · simpa [plainSide,q] using different.symm
  simpa [plainSide,q,show b = true by cases b <;> simp_all] using different


theorem Context.blank (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip) :
    ∃ c : Records q ctx, c.left = q.selected.low.blank ∧ c.right = q.selected.high.blank := by
  have empty (d : Bool) : Retiring.toRetire b d q.selected.ls q.selected.rs = [] := by
    simp [Retiring.toRetire,Tip.picked,q.selected.choice.lo.nil,q.selected.choice.hi.nil]
  have left := q.selected.choice.west_.idle (empty false)
  have right := q.selected.choice.east_.idle (empty true)
  obtain ⟨pair⟩ := pair_blank (m:=⟨fun _ => .nil,ctx.wire.heap⟩)
    actual edit ctx.batch.stored (by simp [Retiring.Exposed,left,right,Retiring.Choice.idle])
  obtain ⟨w,e,wl,er,dis⟩ := ctx.sides q image leftPath rightPath
  obtain ⟨win,read⟩ := hull_window job edit
  exact ⟨⟨_,_,_,pair,w,e,wl,er,dis,win,read⟩,rfl,rfl⟩

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
