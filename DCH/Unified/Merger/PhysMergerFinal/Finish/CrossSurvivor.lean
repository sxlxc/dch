module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossOld
import Mathlib.Tactic

/-! An undamaged owner continues to describe the mixed hull edge after the edit. -/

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

open Start.Bridge

theorem survivor (edit : PerturbedEdit I K b p xs J G flip) :
    ∀ᶠ τ in levels, ∀ d, ∀ z ∈ job.data.archive d, ∀ o ∈ z.owner,
      Codec.OnHull o τ (painted τ J G) := by
  obtain ⟨_,_,post⟩ := job.post.slab
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  filter_upwards [post.logical.geometry,job.post.model.exact,Seek.nested post.logical.legal K,
    edit.geometry,TieBookWrapper.padded edit.pivot.2.2.2 G] with τ past now small step pad
  intro d z m o own
  obtain ⟨mz,mo,safe⟩ := safe_owner m own
  obtain ⟨l,r,old⟩ := old_support (job:=job) mz own
  obtain ⟨prior,cert,_⟩ := past
  have current (d : Bool) :
      ChainAt (job.data.lane d) τ ((painted τ J G).side d).toFinset :=
    ⟨(now d).2.1.trans (pad.legal.side_canonical d),by rw [(now d).2.1]⟩
  have keep := Codec.preserved old.pairs (retain_pairs mo safe old.pairs)
    (fun d => (cert.directions d).source.trans (prior.legal.side_canonical d)) current
  have can := keep.canonical (cert.sources z (both_mem mz) o own) small
  obtain ⟨left,right⟩ := Codec.old_contacts live.graph mo
  have shrinks := step.1.edit.union_shrinks
  rw [step.1.result] at shrinks
  have use (d) (v : Loc) (mv : v ∈ job.x.lane d) (off : v ≠ job.a.pivot) :
      v.eval τ ∈ ((painted τ J G).side d).toFinset := by
    rw [←(current d).full,List.mem_toFinset]
    exact List.mem_map_of_mem (Start.Bridge.retained job mv off)
  have hl := use _ _ left (contact_ne mo safe false)
  have hr := use _ _ right (contact_ne mo safe true)
  have adj := adjacent_persists (owner_span live.graph cert.bare prior.legal mo).1 shrinks
    (Tie.side_in (List.mem_toFinset.mp hl)) (Tie.side_in (List.mem_toFinset.mp hr))
  rw [can.1] at hr
  exact ⟨can,Ticket.mixed pad (by rw [Ticket.sides];exact adj) hl hr⟩

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish
