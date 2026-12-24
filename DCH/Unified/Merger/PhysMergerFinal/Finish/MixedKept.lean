module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MixedExisting
public import DCH.Unified.Merger.PhysMergerFinal.Finish.MixedEvents
import Mathlib.Tactic

/-! A crossing owner whose two supports survive is either kept or handled by the incident pass. -/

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

open SpineFront
theorem kept_iff : o ∈ owners job.data ↔ o ∈ owners job.x ∧
    o ∉ damageOwners job.x job.lo job.a.pivot job.hi := by
  constructor
  · intro m
    obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp m
    obtain ⟨d,md⟩ : ∃ d, z ∈ job.data.archive d :=
      (List.mem_append.mp mz).elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)
    exact (safe_owner md own).2
  rintro ⟨mo,safe⟩
  obtain ⟨z,mz,own⟩ := List.mem_filterMap.mp mo
  obtain ⟨d,md⟩ : ∃ d, z ∈ job.x.archive d :=
    (List.mem_append.mp mz).elim (fun l => ⟨false,l⟩) (fun l => ⟨true,l⟩)
  refine List.mem_filterMap.mpr ⟨z,both_mem (d:=d) ?_,own⟩
  rw [job.post.archive]
  obtain ⟨_,_,_,_,live,ov,_⟩ := job.post.indices
  have all := ArchivePath.unique live.graph
  rw [ArchivePath.both_eq] at all
  refine List.mem_filter.mpr ⟨md,decide_eq_true ?_⟩
  rintro (bad|mem)
  · obtain ⟨w,mw,r,op,n,eq⟩ := ownerSites_iff.mp bad
    cases List.inj_on_of_nodup_map all mz mw eq
    cases Option.some.inj (own.symm.trans op)
    exact safe n
  obtain ⟨w,mw,eq⟩ := List.mem_map.mp mem
  have mw' : w ∈ spine job.x := by
    obtain ⟨_,_,split⟩ := job.post.contiguous
    rw [split]
    exact List.mem_append_right _ (List.mem_append_left _ mw)
  cases List.inj_on_of_nodup_map all (Extract.in_archive ov mw') mz eq
  have plain : z ∈ History.plain job.x z.polarity := by rw [←ov.streams];simp [mw']
  have nil := Option.isNone_iff_eq_none.mp (List.mem_filter.mp plain).2
  cases nil.symm.trans own

def HasSource (os : List OwnerRec) (js : List Job) (τ : Params) (v : Point) :=
  (∃ j ∈ js, j.a.eval τ = v) ∨ (∃ o ∈ os, o.leftSrc.eval τ = v)

theorem from_surviving (mo : o ∈ owners job.x)
    (safe : o ∉ crossingOwners job.x job.lo job.a.pivot job.hi) :
    HasSource (owners job.data) c.plan.jobs τ (o.leftSrc.eval τ) := by
  by_cases m : o ∈ incidentOwners job.x job.a.pivot
  · have info : ∃ d, Ticket.Incident job d o := by
      rcases Finset.mem_union.mp m with l|r
      · exact ⟨true,mo,(Finset.mem_filter.mp l).2,safe⟩
      exact ⟨false,mo,(Finset.mem_filter.mp r).2,safe⟩
    obtain ⟨d,inc⟩ := info
    obtain ⟨j,mj,l,_⟩ := serves q c inc
    exact .inl ⟨j,mj,by rw [l]⟩
  exact .inr ⟨o,kept_iff.mpr ⟨mo,fun bad => safe ((Finset.mem_union.mp bad).resolve_left m)⟩,rfl⟩

theorem has_source (pass : Passage first s y events div initial final work)
    (m : Model τ (painted τ I K) I job.x cols)
    (triples : NoThreeCollinear (oldOuter job τ ∪ edited job τ : Finset Point))
    (pad : TieBookWrapper.Padded J (painted τ J G))
    (w : Joint (painted τ J G) d) :
    HasSource (owners job.data) c.plan.jobs τ w.e.l := by
  by_cases shared : w.e.point ∈ (painted τ I K).equalities
  · obtain ⟨o,mo,eq,safe⟩ := old_sources first.pass.ctx m triples w shared
    rw [←eq];exact from_surviving q c mo safe
  obtain ⟨j,mj,flag⟩ := (events_complete q c pass triples pad).2 _ ⟨joint_eq w,shared⟩
  exact .inl ⟨j,mj,flag.unique ⟨_,w,rfl,rfl⟩⟩

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
