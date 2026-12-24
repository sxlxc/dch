module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Cost.Kept
import Mathlib.Tactic

/-! A query for a newly assigned owner cannot terminate on an undamaged old bridge. -/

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
variable {q : Block.Routed r y events div initial final s a elapsed work} {c : Block.Records q}
namespace Body
variable (a' : Body q c)





variable {A : Inputs}

def edgesOf (τ : Params) (zs : List SiteData) :=
  (zs.filterMap SiteData.owner).map (OwnerRec.edge τ)

private theorem disjoint_edges {pre old : Bool → List SiteData}
    (arc : ∀ d, x.archive d = pre d ++ old d)
    (nd : (edgesOf τ x.both).Nodup) (d e : Bool) :
    ∀ a ∈ edgesOf τ (pre d), ∀ b ∈ edgesOf τ (old e), a ≠ b := by
  simp only [edgesOf,Data.both,arc,List.filterMap_append,List.map_append,List.nodup_append] at nd
  cases d <;> cases e
  · exact nd.1.2.2
  · exact fun _ a _ b eq => nd.2.2 _ (List.mem_append_left _ a) _ (List.mem_append_right _ b) eq
  · exact fun _ a _ b eq => nd.2.2 _ (List.mem_append_right _ b) _ (List.mem_append_left _ a) eq.symm
  exact nd.2.1.2.2

def endpoint (τ : Params) (j : Job) := (j.owner 0).edge τ

include a'
theorem distinct (fc : Predict q c a'.ids x tags)
    (legal : A.Legal) (cert : BareCertificate τ A x) :
    (c.plan.jobs.map (endpoint τ)).Nodup ∧
    ∀ j ∈ c.plan.jobs, Cost.ChargedEdge job.x job.lo job.a.pivot job.hi τ (endpoint τ j) := by
  have nd : (edgesOf τ x.both).Nodup :=
    cert.bridges.nodup_iff.mpr (List.Nodup.of_map _ (bridge_contacts legal false))
  let pref (d) := prefixRows c.plan a'.ids q.selected.items (sta q) (revised q) b tags d
  let prior (d) := refresh tags (job.data.archive d)
  have arc : ∀ d, x.archive d = pref d ++ prior d := fc.archive
  have member (j) (m : j ∈ c.plan.jobs) :
      ∃ i, j.Written a'.run.base i ∧
        DisjointCoreCreate.Incident.owner tags (j.owner i) ∈ DisjointCoreFront.owners x ∧
        endpoint τ j ∈ edgesOf τ (pref j.site.polarity) := by
    obtain ⟨i,_,wr,mem⟩ := a'.prefixed fc m
    have mx : DisjointCoreCreate.Incident.site tags (j.site.assign (j.owner i)) ∈ x.archive j.site.polarity :=
      (arc _).symm ▸ List.mem_append_left _ mem
    exact ⟨i,wr,List.mem_filterMap.mpr ⟨_,both_mem mx,rfl⟩,
      List.mem_map.mpr ⟨_,List.mem_filterMap.mpr ⟨_,mem,rfl⟩,rfl⟩⟩
  constructor
  · have inj : Set.InjOn (OwnerRec.edge τ) (↑(DisjointCoreFront.owners x).toFinset : Set OwnerRec) := by
      intro u m v n eq
      exact List.inj_on_of_nodup_map nd (List.mem_toFinset.mp m) (List.mem_toFinset.mp n) eq
    have simple : (c.plan.jobs.map (fun j => j.site.addr)).Nodup := a'.prepared.wire.unique
    apply simple.of_map.map_on
    intro j m k n eq
    obtain ⟨i,jw,jo,_⟩ := member j m
    obtain ⟨u,kw,ko,_⟩ := member k n
    have same := inj (List.mem_toFinset.mpr jo) (List.mem_toFinset.mpr ko) eq
    have eqi : i = u := congrArg OwnerRec.addr same
    subst u
    have sites : j.site.addr = k.site.addr :=
      Word.ptr.inj (congrFun (Option.some.inj (jw.1.symm.trans kw.1)) 5)
    exact List.inj_on_of_nodup_map simple m n sites
  intro j m o mo eq
  by_contra off
  obtain ⟨z,n,own⟩ := List.mem_filterMap.mp (kept mo off)
  obtain ⟨d,mz⟩ : ∃ d, z ∈ job.data.archive d :=
    (List.mem_append.mp n).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩)
  have old : o.edge τ ∈ edgesOf τ (prior d) := by
    refine List.mem_map.mpr ⟨DisjointCoreCreate.Incident.owner tags o,List.mem_filterMap.mpr
      ⟨_,List.mem_map_of_mem mz,?_⟩,rfl⟩
    simp [DisjointCoreCreate.Incident.site,own]
  obtain ⟨_,_,_,hit⟩ := member j m
  exact (disjoint_edges arc nd _ _) _ hit _ old eq.symm

end Body
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
