module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MixedListing
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OwnerPairs
import Mathlib.Tactic

/-! Recover the actual owner permutation from update records and the old survivors. -/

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

variable {bs : List (SiteBand (Launch.oldInner job τ) (Launch.edited job τ) (Launch.family job τ))}
  {x₁ x₂ : ℝ} {m : Mark job τ} {it : Event} {ii : CrossingWire.Item}
open Launch (oldInner edited oldOuter family)

open DisjointCoreCreate.Bridge (Consecutive)
variable {cols : Columns}

theorem geometric_edges (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip)
    (search : Start.Bridge.Searches job events div) :
    ∀ᶠ τ in levels,
      ((owners (result q c ids g pre post rim)).map (OwnerRec.edge τ)).Perm
        (initialBridges (painted τ J G).left (painted τ J G).right).1 := by
  obtain ⟨_,_,slab⟩ := job.post.slab
  filter_upwards [q.selected.passages,realized q c edit search,survivor (job:=job) edit,
    SpineBack.models slab.logical,Fixed.side_triples I J K G b,Seek.nested edit.pivot.2.2.2 G,
    TieBookWrapper.padded edit.pivot.2.2.2 G,edit.geometry]
    with τ data real prior model triples small pad step
  obtain ⟨first,pass,_⟩ := data
  have loc (v : Loc) (mv : v ∈ job.data.all) :
      v.eval τ ∈ ((painted τ J G).side v.side).toFinset := by
    have in_ : v ∈ job.data.lane v.side := by
      rcases List.mem_append.mp mv with n|n
      · rwa [(Ticket.lane_side (job.post.lanes false) n).1]
      rwa [(Ticket.lane_side (job.post.lanes true) n).1]
    rw [←(first.pass.ctx.chains v.side).full,List.mem_toFinset]
    exact List.mem_map_of_mem in_
  have old_simple := model.cert.bridges.nodup_iff.mpr
    (List.Nodup.of_map _ (bridge_contacts model.pad.legal false))
  have sub : job.data.both.Sublist job.x.both := by
    rw [Data.both,job.post.archive]
    exact List.filter_sublist.append List.filter_sublist
  have nd := old_simple.sublist ((sub.filterMap SiteData.owner).map (OwnerRec.edge τ))
  apply (mixed_order q c ids g pre post rim alloc τ).trans
  apply bridges pad step.1.after small _ _ nd (events_complete q c pass triples pad).1
    (fun _ mj _ mo => job_apart q c pass model triples pad mj mo)
    (fun _ w => has_source q c pass model triples pad w)
  · intro j mj
    obtain ⟨hit,edge⟩ := real _ mj
    obtain ⟨l,r,_⟩ := (new_crossing q c mj 0).owners (j.owner 0) rfl
    exact Codec.OnHull.label (o:=j.owner 0) ⟨(hit 0).2,edge⟩ pad.legal (loc _ l) (loc _ r)
  intro o mo
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mo
  obtain ⟨d,md⟩ : ∃ d, z ∈ job.data.archive d :=
    (List.mem_append.mp mz).elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)
  obtain ⟨l,r,_⟩ := (old_crossing old md own).owners _ own
  exact (prior _ _ md _ own).label pad.legal (loc _ l) (loc _ r)

theorem edges (alloc : Alloc q c k ids) (old : Boundaries job.x)
    (edit : PerturbedEdit I K b p xs J G flip)
    (search : Start.Bridge.Searches job events div)
    (sub : rim ⊆ (result q c ids g pre post rim).all)
    (visible : ∀ᶠ τ in levels, rim.map (Loc.eval τ) = (painted τ J G).visible) :
    (DisjointCoreCreate.Archive.ownerPairs (result q c ids g pre post rim)).Perm (mixed rim) := by
  let x := result q c ids g pre post rim
  have layout (d) : x.lane d = (job.data.lane d).map (loc (relabel q)) := rfl
  obtain ⟨τ,edge,vis,pad,model⟩ :=
    ((geometric_edges q c ids g pre post rim alloc old edit search).and
      (visible.and ((TieBookWrapper.padded edit.pivot.2.2.2 G).and job.post.model.exact))).exists
  have side {v : Loc} {d} (m : v ∈ x.lane d) : v.side = d := by
    rw [layout] at m
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp m
    exact Indexing.loc_side job (v:=u) mu
  apply owner_pairs_of_eval (x:=x) pad _ _ sub vis _ edge
  · intro d
    rw [layout,List.map_map]
    exact (model d).2.1
  · intro v m
    rcases List.mem_append.mp m with n|n
    · rwa [side (d:=false) n]
    rwa [side (d:=true) n]
  intro o mo
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mo
  obtain ⟨d,md⟩ : ∃ d, z ∈ x.archive d :=
    (List.mem_append.mp mz).elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)
  obtain ⟨left,right,_⟩ := (crossing q c ids g pre post rim alloc old md
    (by rw [own];simp)).owners o own
  exact ⟨left,right⟩

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
