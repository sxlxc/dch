module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinBounds
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBoardServed
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenPinEvidence
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenArchive
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSource
import Mathlib.Tactic

/-! Each renewed anchor records both of the old selected endpoints of its exterior wing. -/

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


open PhysMergerStep Overlay Border Border.Sequence
open Historical Exchange ArchiveWindow
open Launch (edited oldInner)
open DisjointCoreCreate Relabel
open SpineCore.Init SpineCore.Init.Cross
set_option maxRecDepth 16384
namespace EnclosedSpan
variable {S T V : Finset Point} {H R : Finset Shortcut} {tab : CandidateTable S}
  {l r : SiteEnd S V H} {i j : SiteEnd S T H}
  {d : Passage first s y events div initial final work}
  {us vs : List SiteData}

end EnclosedSpan

namespace Block
variable {r₀ : Frame (3+N)} {q : Routed r₀ y events div initial final s a elapsed work}
  {ctx : Context q} {us vs left right : List SiteData} {ll rr : Bool}


open EnclosedSpan EnclosedSpan.SweepEdges EnclosedSpan.SweepEdges.SideRun
  EnclosedSpan.SweepEdges.SideRun.Board
variable {scope : Margin.Scope job} {reg : Fin DeviceWidth → Word}
  {L R : List SiteData} {time : ℕ}

theorem Expanded.request (exp : Expanded q ctx us scope.us scope.vs vs ll rr)
    (edit : PerturbedEdit I K b p xs J G flip)
    (served : Served q first ll rr scope reg L R time) :
    OpenPin.Request (Repair.tailNotes (pinNotes q (reg ∘ tabs ll rr))) scope.us scope.vs := by
  let pins := reg ∘ tabs ll rr
  obtain ⟨west,east⟩ := exp.bounds edit
  refine ⟨?_,?_,?_⟩
  · change pinNotes q pins 3074 ≠ .nil
    rw [pinNotes_flag]
    exact nofun
  · change OpenPin.West _ (pinNotes q pins 3075) (pinNotes q pins 3076) (pinNotes q pins 3077)
    rw [show pinNotes q pins 3075 = pins 0 from pinNotes_read q pins 0,show pinNotes q pins 3076 = pins 1 from pinNotes_read q pins 1,show pinNotes q pins 3077 = pins 2 from pinNotes_read q pins 2]
    cases ll
    · obtain ⟨_,_,_,_,eq,_⟩ := served.exposed
      obtain ⟨a,b,c⟩ := served.nils.1 rfl
      exact .inl ⟨eq,c,a,b⟩
    obtain ⟨z,x,ln,e,m,a,b,c,_⟩ := served.savedLeft rfl
    exact .inr ⟨_,_,_,e,west _ _ e,m,a,b,c⟩
  change OpenPin.East _ (pinNotes q pins 3078) (pinNotes q pins 3079) (pinNotes q pins 3080)
  rw [show pinNotes q pins 3078 = pins 3 from pinNotes_read q pins 3,show pinNotes q pins 3079 = pins 4 from pinNotes_read q pins 4,show pinNotes q pins 3080 = pins 5 from pinNotes_read q pins 5]
  cases rr
  · obtain ⟨_,_,_,_,_,eq,_⟩ := served.exposed
    obtain ⟨a,b,c⟩ := served.nils.2 rfl
    exact .inl ⟨eq,c,a,b⟩
  obtain ⟨w,y,rn,e,m,a,b,c⟩ := served.savedRight rfl
  exact .inr ⟨_,_,_,e,east _ _ e,m,a,b,c⟩

end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
