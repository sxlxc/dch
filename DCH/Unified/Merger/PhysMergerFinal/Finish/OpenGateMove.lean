module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenGateTips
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

set_option maxRecDepth 16384
namespace Block
open DisjointCoreCreate Relabel
open ArchiveNames
open Assemble
variable {M γ : ℕ} {D : Directory} {k : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {x : Data} {w : SpineBack.Window}
  {ids : List ℕ} {g t : Heap} {pre post : Bool → List SiteData} {rim : List Loc}

open Border.Sequence
variable {us vs : List SiteData} {a' : Body q c} {name : Name}

open Retiring
namespace OpenGates
variable {d e : Bool} {z z' : Cut} {l u v : Loc} {bank ls rs : Tip.Register} {i : ℕ}
  {row : TieBookWrapper.Row} {dst : Heap}
open Body

theorem Tips.relabel {xs : List Loc} {links : Links} (a : Tips xs g z)
    (same : ∀ v, (loc links v).shortcut = v.shortcut) (k : Heap) :
    Tips (xs.map (loc links)) g (Outlook.refreshed k (Relabel.cut links z)) := by
  obtain ⟨v,w,br,_,rd,a,b⟩ := a
  refine ⟨loc links v,loc links w,?_,_,rd,a,b⟩
  refine ⟨List.mem_map_of_mem br.left,List.mem_map_of_mem br.right,?_,?_,?_,?_,?_,?_⟩
  · rw [same];exact br.neLeft
  · rw [same];exact br.neRight
  · rw [List.map_map];exact br.leftTip
  · rw [List.map_map];exact br.rightTip
  · obtain ⟨q,mq,mark⟩ := br.nonempty
    exact ⟨_,List.mem_map_of_mem mq,(same _).trans mark⟩
  filter_upwards [br.run] with τ now
  rw [List.pairwise_map]
  refine ⟨now.1,?_⟩
  intro q mq
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp mq
  rw [same]
  exact now.2 y my

end OpenGates
end Block

end DCH.Unified.Merger.PhysMergerFinal.Finish
