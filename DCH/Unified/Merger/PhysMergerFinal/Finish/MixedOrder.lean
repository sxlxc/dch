module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IncidentColumn
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossPartners
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecLabels
import Mathlib.Tactic

/-! The updated owner list consists of the retained bridges and one bridge per new job. -/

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



open DisjointCoreCreate Relabel
open ArchiveNames
namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)
  {z : SiteData} {o : OwnerRec} {d : Bool} {k : Heap} {j : Job}


open SpineCore.Init SpineCore.Init.Cross
open Reverse (EventAt)
open Contact (firstNode lastNode)
open Ticket (Trace Stamped Mark)
open Set
variable {item : Event} {pt : Mark job τ} {ms : List (Mark job τ)}
  {east : Bool} {e : EventAt job τ}

open Overlay
open Codec.Source (Label)
variable {A B : Inputs} {u₁ v₁ a₁ : Point} {i n : ℕ}
abbrev edgesAt (τ : Params) (js : List Job) := js.map fun j => (j.l.eval τ,j.r.eval τ)

open CrossingWire (Item sideSites)
open Indexing (allocated)

theorem items_distinct {ps : List Item} (simple : (ps.flatMap Item.addrs).Nodup) :
    (ps.map Item.site).Nodup := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨_,n,off⟩ := List.nodup_append.mp simple
    refine List.nodup_cons.mpr ⟨?_,ih n⟩
    rintro m
    obtain ⟨r,mr,eq⟩ := List.mem_map.mp m
    have site (x : Item) : x.site.addr ∈ x.addrs := by
      simp [Item.site,Item.addrs,CrossingWire.Edges.site,CrossingWire.Edges.rows]
    exact off _ (site p) _ (List.mem_flatMap.mpr ⟨r,mr,site r⟩) (congrArg SiteData.addr eq.symm)

def rowEdges (τ : Params) (xs : List SiteData) := (xs.filterMap SiteData.owner).map (OwnerRec.edge τ)

theorem row_append (τ : Params) (xs ys : List SiteData) :
    rowEdges τ (xs ++ ys) = rowEdges τ xs ++ rowEdges τ ys := by
  simp [rowEdges]

theorem row_refresh (τ : Params) (a : Links) (xs : List SiteData) :
    rowEdges τ (Indexing.refresh a xs) = rowEdges τ xs := by
  induction xs with
  | nil => rfl
  | cons z zs ih =>
    change rowEdges τ ([Incident.site a z] ++ Indexing.refresh a zs) = rowEdges τ ([z] ++ zs)
    rw [row_append,row_append,ih]
    have eq : rowEdges τ [Incident.site a z] = rowEdges τ [z] := by
      cases e : z.owner <;> simp [rowEdges,Incident.site,e]
      rfl
    rw [eq]

theorem row_plain (ctx : Context q) (τ : Params) (d : Bool) : rowEdges τ (freshAt q ctx d) = [] := by
  have free := fresh_freeAt q ctx d
  generalize freshAt q ctx d = zs at *
  induction zs with
  | nil => rfl
  | cons z zs ih =>
    change rowEdges τ ([z] ++ zs) = []
    rw [row_append,ih (fun _ n => free _ (.tail _ n))]
    simp [rowEdges,free _ List.mem_cons_self]

theorem row_jobs (alloc : Alloc q c k ids) (τ : Params) :
    rowEdges τ ((ctx.items.map Item.site).map (allocated c.plan.jobs ids)) =
      edgesAt τ c.plan.jobs := by
  have eq : c.plan.jobs.map Job.site = ctx.items.map Item.site :=
    Indexing.job_sites ctx.batch.order _
  have nd := items_distinct ctx.batch.after_.inventory.unique
  rw [←eq] at nd ⊢
  have one (j : Job) (m : j ∈ c.plan.jobs) :
      rowEdges τ [allocated c.plan.jobs ids j.site] = [(j.l.eval τ,j.r.eval τ)] := by
    obtain ⟨z,mz,n,_,site,_,a⟩ := alloc.assignment ⟨_,m,rfl⟩
    have same := List.inj_on_of_nodup_map nd mz m site
    subst z
    rw [a];rfl
  suffices ∀ js : List Job, js ⊆ c.plan.jobs →
      rowEdges τ ((js.map Job.site).map (allocated c.plan.jobs ids)) = edgesAt τ js from
    this _ (List.Subset.refl _)
  intro js
  induction js with
  | nil => exact fun _ => rfl
  | cons j js ih =>
    intro sub
    change rowEdges τ ([allocated c.plan.jobs ids j.site] ++ _) = _
    rw [row_append,one _ (sub List.mem_cons_self),ih (fun _ m => sub (.tail _ m))]
    rfl

theorem row_archive (τ : Params) (d : Bool) :
    rowEdges τ (archiveRows q c ids d) =
    rowEdges τ ((sideSites ctx.items d).map (allocated c.plan.jobs ids)) ++
      rowEdges τ (job.data.archive d) := by
  rw [archiveRows,row_append,Indexing.prefixRows,row_refresh,row_refresh,
    Indexing.assignedSide,row_append,←show freshAt q ctx d = plainSide b d (sta q) ctx.rows from rfl,row_plain]
  unfold rowEdges
  rw [ctx.owners]
  rfl

theorem mixed_order (alloc : Alloc q c k ids) (τ : Params) :
    ((owners (result q c ids g pre post rim)).map (OwnerRec.edge τ)).Perm
      (edgesAt τ c.plan.jobs ++ (owners job.data).map (OwnerRec.edge τ)) := by
  change (rowEdges τ (archiveRows q c ids false ++ archiveRows q c ids true)).Perm
    (_ ++ rowEdges τ (job.data.archive false ++ job.data.archive true))
  rw [row_append,row_archive,row_archive,row_append τ (job.data.archive false)]
  have perm := (Indexing.side_perm ctx.items).map (allocated c.plan.jobs ids)
  rw [List.map_append] at perm
  have edges_ := (perm.filterMap SiteData.owner).map (OwnerRec.edge τ)
  rw [←row_jobs q c ids alloc τ]
  unfold rowEdges
  rw [List.filterMap_append,List.map_append] at edges_
  apply List.Perm.trans _ (edges_.append_right _)
  exact Indexing.interleave ..

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
