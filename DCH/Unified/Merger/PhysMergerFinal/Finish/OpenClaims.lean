module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSwap
import Mathlib.Tactic

/-! A completed replacement does not disturb the input of another old wing. -/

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

def claim (zs : List SiteData) := zs.flatMap pairIds
def rests (zs : List SiteData) := zs.flatMap (fun z => z.ids.tail)

theorem claim_eq (plain : ∀ z ∈ zs, z.owner = none) : claim zs = rests zs := by
  unfold claim rests
  apply List.flatMap_congr
  intro z m
  simp [pairIds,Border.heads,SiteData.ids,plain _ m]

theorem claim_subset {i} (m : i ∈ claim old) :
    ∃ z ∈ old, i ∈ z.ids := by
  obtain ⟨z,mz,mi⟩ := List.mem_flatMap.mp m
  exact ⟨_,mz,(ids_sub _).subset mi⟩

theorem separate (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : old ⊆ job.data.both) (mem : z ∈ job.data.both) (off : z ∉ old) :
    List.Disjoint (claim old) z.ids := by
  intro i mi mz
  obtain ⟨x,mx,m⟩ := claim_subset mi
  exact separate_pair actual edit (sub mx) mem (fun e => off (e ▸ mx)) m mz

theorem in_ext (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : old ⊆ job.data.both) (i) (mi : i ∈ claim old) : i ∈ job.ext := by
  obtain ⟨z,mz,m⟩ := claim_subset mi
  exact Indexing.ext_members actual edit
    (.tail _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨z,sub mz,m⟩)))

theorem in_output (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : old ⊆ job.data.both) (i) (mi : i ∈ claim old) : i ∈ q.output.heap := by
  obtain ⟨_,rd⟩ := Finmap.mem_iff.mp (in_ext actual edit sub i mi)
  exact Finmap.mem_of_lookup_eq_some (output_ext q _ _ rd)

theorem scope_after {next : List ℕ} (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (sub : old ⊆ job.data.both) (mem : z ∈ job.data.both) (off : z ∉ old)
    (done : Swap q.output.heap g (claim old) next) :
    MachineArc.Scope q g z := by
  have init := MachineArc.scope q z
  constructor
  · intro i r rd
    have ok := init.access i r rd
    refine (done.keep _ ?_ (Finmap.mem_of_lookup_eq_some ok)).trans ok
    have key : i ∈ floorKeys job := by
      rw [floorHeap,CrossingWire.restrictRows_lookup] at rd
      split at rd
      · assumption
      contradiction
    intro hit
    obtain ⟨w,mw,n⟩ := claim_subset hit
    exact (List.nodup_append.mp (retained_keys actual edit)).2.2 _ key _
      (List.mem_flatMap.mpr ⟨_,sub mw,n⟩) rfl
  · intro i mi r rd
    exact (done.keep _ (fun u => separate actual edit sub mem off u mi)
      (Finmap.mem_of_lookup_eq_some rd)).trans rd

  intro i r rd
  have ok := init.divs i r rd
  refine (done.keep _ ?_ (Finmap.mem_of_lookup_eq_some ok)).trans ok
  intro hit
  exact q.selected.batch.scrub.before.boxes _ (Finmap.mem_of_lookup_eq_some rd)
    (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (in_ext actual edit sub i hit)))))

end WingChain
end DCH.Unified.Merger.PhysMergerFinal.Finish
