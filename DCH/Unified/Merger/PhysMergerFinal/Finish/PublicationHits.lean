module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationReplay
import Mathlib.Tactic

/-! The table observed after publication carries precisely the post-edit edge incidences. -/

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
variable {q : Block.Routed r y events div initial final s a elapsed work} {ctx : Context q} {c : Block.Records q ctx}
namespace Body
variable (a' : Body q c)



/-- Only the four hit fields are relevant here. Cut endpoints and both path
    links can change during the subsequent shortening pass. -/
structure Slots (x : Data) (tags : Links) (tab : IncidentTable) : Prop where
  addresses : ∀ v ∈ x.all, (tab v).addr = (a'.newTab tags v).addr
  locators : ∀ v ∈ x.all, ∃ r, a'.join.t.heap.lookup (tab v).addr = some r ∧
    ∀ j : Fin 10, 6 ≤ j.val → r j = incidentRow (tab v) j
  cuts : ∀ d, ∀ z ∈ x.cuts d, ∃ r, a'.join.t.heap.lookup z.addr = some r ∧
    ∀ j : Fin 10, 3 ≤ j.val → j.val ≤ 6 → r j = cutRow z .nil .nil j

variable {a'}

theorem Replayed.hits (replay : a'.Replayed x tags) (read : a'.Slots x tags tab) :
    HitIndex x tab ∧ HitBalance.Complete x tab := by
  suffices hit : HitIndex x tab from
    ⟨hit,Indexing.complete hit (fun d => (replay.data.targets d).cover)⟩
  obtain ⟨us,vs,run,eq⟩ := replay.written
  apply run.indexed replay.requests
  intro d s ms
  rw [←eq]
  let M := Indexing.layout x (a'.newTab tags)
  rcases s with v|z
  · have mv : v ∈ x.lane d := by simpa [HitBalance.slots] using ms
    have m := Indexing.in_all mv
    have off := replay.unique.off (M.index v) (List.mem_map_of_mem m)
    have which : M.cut (M.index v) = false := decide_eq_false off
    obtain ⟨r,lk,field⟩ := read.locators v m
    rw [read.addresses v m] at lk
    refine ⟨_,lk,?_⟩
    change ∀ k, r (Indexing.fields M (M.index v) k) = _
    rw [Indexing.fields,ite_eq_right (by simp [which])]
    intro k
    fin_cases k <;> exact field _ (by decide)
  have mz : z ∈ x.cuts d := by simpa [HitBalance.slots] using ms
  have m : z ∈ x.cuts false ++ x.cuts true := by
    cases d
    · exact List.mem_append_left _ mz
    exact List.mem_append_right _ mz
  have which : M.cut z.addr = true := decide_eq_true (List.mem_map_of_mem m)
  obtain ⟨r,lk,field⟩ := read.cuts d z mz
  refine ⟨_,lk,?_⟩
  change ∀ k, r (Indexing.fields M z.addr k) = _
  rw [Indexing.fields,ite_eq_left which]
  intro k
  fin_cases k <;> exact field _ (by decide) (by decide)

end Body

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
