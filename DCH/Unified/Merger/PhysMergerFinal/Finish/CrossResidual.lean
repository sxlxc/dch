module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossSides
import Mathlib.Tactic

/-! Unchanged owner sources and both neighboring locators survive the splice. -/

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


open DisjointCoreCreate (Boundaries)
open DisjointCoreCreate.Bridge (Consecutive)
open SpineFront ArchivePath CutList Extract
namespace ArchiveNames
variable {z : SiteData} {o : OwnerRec} {d : Bool} {l r : Line}

theorem safe_owner (m : z ∈ job.data.archive d) (own : z.owner = some o) :
    z ∈ job.x.archive d ∧ o ∈ DisjointCoreFront.owners job.x ∧
    o ∉ damageOwners job.x job.lo job.a.pivot job.hi := by
  rw [job.post.archive] at m
  obtain ⟨mz,keep⟩ := List.mem_filter.mp m
  exact ⟨mz,List.mem_filterMap.mpr ⟨_,both_mem mz,own⟩,fun bad =>
    of_decide_eq_true keep (.inl (ownerSites_iff.mpr ⟨_,both_mem mz,_,own,bad,rfl⟩))⟩

theorem old_support (m : z ∈ job.x.archive d) (own : z.owner = some o) :
    ∃ l r, Supports job.x z o l r := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨base,_,_,_,live,_⟩ := job.post.indices
  obtain ⟨τ,pad,cert,_⟩ := post.logical.geometry.exists
  obtain ⟨_,_,src⟩ := owner_access live.graph (both_mem m) own
  have hit := (cert.directions d).crossings z m o own
  rw [←(cert.directions d).polarity z m] at hit
  refine supports (fun d => (cert.directions d).source.trans (pad.legal.side_canonical d))
    (eval_simple pad cert) hit ?_ (src false) (src true)
  intro e me l ml
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp m
  obtain ⟨_,lo,hi',_⟩ := (live.graph.resident d).rows i hi
  have st : e.stored job.x base := by
    rcases List.mem_cons.mp me with rfl|me
    · exact lo
    rw [List.mem_singleton.mp me];exact hi'
  exact ⟨(st.2.2 l ml).1,(st.2.2 l ml).2.1⟩

theorem retain_pairs (m : o ∈ DisjointCoreFront.owners job.x)
    (safe : o ∉ damageOwners job.x job.lo job.a.pivot job.hi)
    {a c : Loc} (pairs : Codec.Quartet job.x o a c) : Codec.Quartet job.data o a c := by
  have off : (o.leftSrc ≠ job.lo ∧ o.leftSrc ≠ job.a.pivot) ∧
      (o.rightSrc ≠ job.a.pivot ∧ o.rightSrc ≠ job.hi) := by
    have avoid : o ∉ crossingOwners job.x job.lo job.a.pivot job.hi := fun n =>
      safe (Finset.mem_union_right _ n)
    simpa [crossingOwners,bySource,m,OwnerRec.src,←and_assoc] using avoid
  obtain ⟨pre,tail,before,after⟩ := job.post.model.span
  have change {d v z} (pair : Consecutive (job.x.lane d) v z)
      (none : (v ≠ job.lo ∧ v ≠ job.a.pivot) ∨ (z ≠ job.a.pivot ∧ z ≠ job.hi)) :
      Consecutive (job.data.lane d) v z := by
    by_cases side : d = b
    · subst d
      rw [before] at pair
      rw [after];exact (Codec.splice_pair job.vs pair).resolve_right (by tauto)
    rw [show d = !b by cases d <;> cases b <;> first | rfl | contradiction,job.post.model.other]
    rwa [show (!b) = d by cases d <;> cases b <;> first | rfl | contradiction]
  exact ⟨change pairs.left (.inl off.1),change pairs.right (.inr off.2)⟩

theorem retained_support (m : z ∈ job.data.archive d) (own : z.owner = some o) :
    ∃ l r, Supports job.data z o l r := by
  obtain ⟨mz,mo,safe⟩ := safe_owner m own
  obtain ⟨l,r,h⟩ := old_support (job:=job) mz own
  exact ⟨l,r,{h with pairs := retain_pairs mo safe h.pairs}⟩

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish
