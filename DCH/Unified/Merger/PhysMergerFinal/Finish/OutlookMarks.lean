module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OutlookBracket
public import DCH.Unified.Merger.PhysMergerFinal.Finish.ClearJumps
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




theorem marks (old : ∀ d, SpineFront.HistoricalTips job.x I K d) (edit : PerturbedEdit I K b p xs J G flip) :
    Marks (result q c ids g pre post rim) := by
  have left := q.selected.choice.lo
  have right := q.selected.choice.hi
  have current := Outlook.marked (g:=g) (hist:=archiveRows q c ids) (rim:=rim)
      (pres:=some (Outlook.file (archiveRows q c ids) (streamAt q pre post ctx)))
      edit (old b) left right
  obtain ⟨τ,m⟩ := current.exists
  refine ⟨fun d => (m d).2,current.mono (fun _ a d => (a d).1),?_,?_⟩
  · intro d z mz
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mz
    obtain ⟨_,l,r,br,_⟩ := job.post.pins d u mu
    exact ⟨_,_,Outlook.retained_bracket left right br⟩
  intro d z mz
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mz
  obtain ⟨v,mv,_,l,r⟩ := job.post.model.cuts d u mu
  obtain ⟨_,prior⟩ := (before job).logical.cert.exists
  have valid := (prior.directions d).cutPool v (CutList.retained_mem.mp mv).1
  change wellFormedTag u.left.point ∧ wellFormedTag u.right.point
  rwa [l,r]

theorem shortcut (old : ∀ d, SpineFront.HistoricalTips job.x I K d) (edit : PerturbedEdit I K b p xs J G flip) :
    let x := result q c ids g pre post rim
    ∀ v ∈ x.all, ∀ i ∈ v.shortcut, i ∈ (x.cuts v.side).map Cut.addr := by
  intro x v mv i hit
  obtain ⟨d,md⟩ : ∃ d, v ∈ (result q c ids g pre post rim).lane d :=
    (List.mem_append.mp mv).elim (fun m => ⟨false,m⟩) (fun m => ⟨true,m⟩)
  have target := (marks q c ids g pre post rim old edit).shortcut _ _ md i hit
  obtain ⟨w,mw,rfl⟩ := List.mem_map.mp md
  have side : (loc (relabel q) w).side = d := Indexing.loc_side (v:=w) job mw
  rw [show (loc (Excursion.tags q.selected.ls q.selected.rs) w).side = d from side]
  exact target

theorem jump (actual : Built job) (edit : PerturbedEdit I K b p xs J G flip)
    (nil : ∀ d i dir, job.x.jump d i dir = none) :
    (result q c ids g pre post rim).jump = installed c.plan.jumps c.plan.jobs := by
  funext d i dir
  exact (Cleared.plan_none c actual edit nil d i dir).symm

end Assemble
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
