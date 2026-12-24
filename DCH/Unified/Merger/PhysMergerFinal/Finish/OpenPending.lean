module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPulse
import Mathlib.Tactic

/-! Track the old sites that still have to be processed across successive heap changes. -/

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



namespace WingChain
open Block Retiring
variable {r₀ : Block.Frame (3+N)} (q : Routed r₀ y events div initial final s a elapsed work)
local notation "staRows" => q.pass.result.sta
local notation "editRows" => q.pass.result.edit
local notation "together" => q.pass.result.fresh.map Prod.snd

open EnclosedSpan EnclosedSpan.SweepEdges
variable {g g' : Heap} {zs ys old : List SiteData} {z : SiteData}

structure Input (job : Work root I J K G u b flip p xs h f src out)
    (zs : List SiteData) : Prop where
  member : zs ⊆ job.data.both
  nodup : zs.Nodup
  plain : ∀ z ∈ zs, z.owner = none

variable {other : List SiteData}
theorem Input.perm (a : Input job old) (perm : old.Perm ys) : Input job ys :=
  ⟨fun _ m => a.member (perm.mem_iff.mpr m),perm.nodup_iff.mp a.nodup,
    fun _ m => a.plain _ (perm.mem_iff.mpr m)⟩

theorem Input.off (a : Input job (old ++ other)) (pr : Preconditions job τ) :
    List.Disjoint (claim old) (claim other) := by
  intro i x y
  obtain ⟨z,mz,mi⟩ := claim_subset y
  exact separate pr.actual pr.edit (fun _ m => a.member (List.mem_append_left _ m))
    (a.member (List.mem_append_right _ mz))
    (fun m => (List.nodup_append.mp a.nodup).2.2 _ m _ mz rfl) x mi

theorem Input.split (a : Input job (old ++ other)) : Input job old ∧ Input job other :=
  ⟨⟨fun _ m => a.member (List.mem_append_left _ m),(List.nodup_append.mp a.nodup).1,
    fun _ m => a.plain _ (List.mem_append_left _ m)⟩,
   ⟨fun _ m => a.member (List.mem_append_right _ m),(List.nodup_append.mp a.nodup).2.1,
    fun _ m => a.plain _ (List.mem_append_right _ m)⟩⟩

def Pending (q : Routed r₀ y events div initial final s a elapsed work)
    (g : Heap) (zs : List SiteData) :=
  ∀ z ∈ zs, MachineArc.Scope q g z
variable {q}

theorem waiting (q : Routed r₀ y events div initial final s a elapsed work)
    (zs : List SiteData) : Pending q q.output.heap zs := fun _ _ => MachineArc.scope q _

theorem Pending.live (active : Pending q g old) (pr : Preconditions job τ) (input : Input job old)
    (i) (mi : i ∈ claim old) : i ∈ g := by
  obtain ⟨r,lk⟩ := Finmap.mem_iff.mp (in_output q pr.actual pr.edit input.member i mi)
  obtain ⟨z,mz,n⟩ := claim_subset mi
  exact Finmap.mem_of_lookup_eq_some ((active z mz).site _ n r lk)

theorem Pending.restrict (active : Pending q g old) (sub : ys ⊆ old) :
    Pending q g ys := fun z m => active z (sub m)

theorem Pending.follow {ids : List ℕ} (active : Pending q g (old ++ other)) (pr : Preconditions job τ)
    (input : Input job (old ++ other)) (done : Swap g g' (claim old) ids) :
    Pending q g' other := by
  intro z mz
  have work := active z (List.mem_append_right _ mz)
  have sub := input.split.1.member
  constructor
  · intro i r rd
    have ok := work.access i r rd
    refine (done.keep _ ?_ (Finmap.mem_of_lookup_eq_some ok)).trans ok
    have key : i ∈ floorKeys job := by
      rw [floorHeap,CrossingWire.restrictRows_lookup] at rd
      split at rd
      · assumption
      contradiction
    intro hit
    obtain ⟨w,mw,n⟩ := claim_subset hit
    exact (List.nodup_append.mp (retained_keys pr.actual pr.edit)).2.2 _ key _
      (List.mem_flatMap.mpr ⟨_,sub mw,n⟩) rfl
  · intro i mi r rd
    have same := work.site _ mi _ rd
    exact (done.keep _ (fun u => separate pr.actual pr.edit sub
        (input.split.2.member mz) (fun m => (List.nodup_append.mp input.nodup).2.2 _ m _ mz rfl) u mi)
      (Finmap.mem_of_lookup_eq_some same)).trans same

  intro i r rd
  have ok := work.divs i r rd
  refine (done.keep _ ?_ (Finmap.mem_of_lookup_eq_some ok)).trans ok
  intro hit
  exact q.selected.batch.scrub.before.boxes _ (Finmap.mem_of_lookup_eq_some rd)
    (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr
      (.inl (in_ext pr.actual pr.edit sub i hit)))))

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
