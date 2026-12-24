module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CrossResidual
import Mathlib.Tactic

/-! Both bare lines and all four owner pointers of a retained crossing remain live. -/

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

theorem old_crossing (clean : Boundaries job.x) (m : z ∈ job.data.archive d)
    (own : z.owner = some o) : Crossing job.data z := by
  obtain ⟨mz,mo,safe⟩ := safe_owner m own
  obtain ⟨l,r,hit⟩ := retained_support m own
  obtain ⟨_,_,_,_,live,_⟩ := job.post.indices
  obtain ⟨ol,or⟩ := Codec.old_contacts live.graph mo
  have left : o.left ∈ job.data.lane o.left.side :=
    Start.Bridge.retained job ol (Start.Bridge.contact_ne mo safe false)
  have right : o.right ∈ job.data.lane o.right.side :=
    Start.Bridge.retained job or (Start.Bridge.contact_ne mo safe true)
  obtain ⟨src,rb⟩ := hit.pairs.left.mem
  obtain ⟨la,dst⟩ := hit.pairs.right.mem
  refine ⟨⟨hit.low,?_,?_⟩,⟨hit.high,?_,?_⟩,hit.empty,?_,?_⟩
  · rw [hit.west];exact Indexing.in_all src
  · intro u mu
    cases Option.some.inj (hit.lo.symm.trans mu)
    exact ⟨Indexing.in_all la,by rw [hit.lb];exact Indexing.in_all dst,
      (clean d _ mz _ List.mem_cons_self).bare hit.low l hit.lo⟩
  · rw [hit.east];exact Indexing.in_all dst
  · intro u mu
    cases Option.some.inj (hit.hi.symm.trans mu)
    exact ⟨by rw [hit.ra];exact Indexing.in_all src,Indexing.in_all rb,
      (clean d _ mz _ (.tail _ List.mem_cons_self)).bare hit.high r hit.hi⟩
  · exact List.eq_nil_of_length_eq_zero
      (((live.graph.resident d).trees z mz).2.1.trans (congrArg List.length hit.empty))
  intro u mu
  cases Option.some.inj (own.symm.trans mu)
  exact ⟨Indexing.in_all left,Indexing.in_all right,Indexing.in_all src,Indexing.in_all dst⟩

end ArchiveNames
end DCH.Unified.Merger.PhysMergerFinal.Finish
