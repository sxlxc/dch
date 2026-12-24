module
public import DCH.Unified.Merger.DisjointCore.Unspaced
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookCertificate
public import DCH.Unified.Merger.PhysMergerFinal.Finish.IndexReferences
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
open DisjointCoreCreate Relabel
variable {r : Frame (3+N)}
  (q : Routed r y events div initial final s a elapsed work)

namespace Assemble
variable {ctx : Context q} (c : Records q ctx) (ids : List ℕ) (g : Heap)
  (pre post : Bool → List SiteData) (rim : List Loc)

open Indexing
variable {x : Data}

theorem announce {t : Params}
    (cert : BareCertificate t (painted t J G) x)
    (pad : TieBookWrapper.Padded J (painted t J G))
    (cross : Seeding.Crossed (painted t J G).left.toFinset (painted t J G).right.toFinset ∧
      Seeding.Crossed (painted t J G).right.toFinset (painted t J G).left.toFinset)
    (i : Bool) : History.Paired t (painted t J G) x i := by
  have fw := (cert.directions (!i)).archive
  rw [Bool.not_not] at fw
  have rev := (cert.directions i).archive
  refine History.pair fw rev ⟨?_,?_,fun k m => ((cert.directions i).active k m).2,?_⟩ ?_
  · cases i
    · rw [Finset.union_comm]; exact pad.general
    exact pad.general
  · cases i
    · exact pad.apart.symm
    exact pad.apart
  · intro k m
    have := ((cert.directions (!i)).active k m).2
    rw [Bool.not_not] at this
    exact this
  cases i
  · exact cross.2
  exact cross.1

theorem forecast (edit : PerturbedEdit I K b p xs J G flip)
    (pr : Indexing.Projection job (q.selected.ls 5) (q.selected.rs 5) x (loc (relabel q)))
    (body : x.bodyIds.Nodup)
    (arc : ∀ d, x.archive d = archiveRows q c ids d)
    (reverse : ∀ d, ∀ k ∈ Retiring.surviving job d, ∃ c ∈ x.cuts d, k.addr = c.addr)
    (geo : Body.Geometry job x (relabel q) ctx.bg) (free : x.Unanchored) (sub : x.hull ⊆ x.all)
    (map : ∀ d, x.lane d = (job.data.lane d).map (loc (relabel q)))
    (span : ∀ d, ∀ z ∈ freshAt q ctx d, Log.Slice x d (Incident.site (relabel q) z))
    (refs : ∀ z ∈ x.both, Pointers x z)
    (cover : ∀ d, Indexing.Covered x d (x.archive (!d)))
    (crossing : ∀ d, ∀ z ∈ (CrossingWire.sideSites ctx.items d).map
      (allocated c.plan.jobs ids), z.owner ≠ none) :
    Predict q c ids x (relabel q) := by
  have legal := edit.pivot.2.2.2
  obtain ⟨t,cert,pad,cross⟩ := ((certify edit geo map free sub).and
    ((TieBookWrapper.padded legal G).and (History.crossed G legal))).exists
  have pair := announce cert pad cross
  have present (d) : ∀ z ∈ x.archive d, z.owner = none → z ∈ History.plain x d := by
    intro z m e
    exact (Outlook.perm_plain x d).symm.subset (List.mem_filter.mpr ⟨m,by simp [e]⟩)
  have site : x.SiteIndex := by
    refine ⟨?_,?_⟩
    · intro d z mz blank
      rw [arc] at mz
      rcases List.mem_append.mp mz with m|m
      · obtain ⟨v,mv,rfl⟩ := List.mem_map.mp m
        rcases List.mem_append.mp mv with mv|mv
        · exact span d v mv
        exact (crossing d _ mv (by simpa [Incident.site] using blank)).elim
      obtain ⟨z,mem,rfl⟩ := List.mem_map.mp m
      exact geo.span d z mem (by simpa [Incident.site] using blank)
    intro d z mz
    rw [arc] at mz
    rcases List.mem_append.mp mz with m|m
    · exact (fresh_sound ctx.sound m).safe.reach
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp m
    have md : z ∈ job.x.archive d := by have src := (ctx.bg.keep d).subset mem;rw [job.post.archive] at src;exact (List.mem_filter.mp src).1
    rw [Incident.entries]
    exact (old_index job).1.targets d z md
  refine ⟨pr,body,arc,?_,?_,FourHits.capacity cert pad site (archive_simple body)
    present pair,reverse⟩
  · intro d z mz
    have n : z ∈ x.archive d := by rw [arc];exact List.mem_append_left _ mz
    exact (refs _ (Log.both n)).names n cert (pair _) (present _) (site.span d z n)
  intro d
  exact targets_of_certificate cert (pair _) (present _) (List.Subset.refl _)
    (fun _ m hi _ l ml => ((refs _ (Log.both m)).edge hi l ml).2.2.1) (cover d)

end Assemble
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
