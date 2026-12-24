module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenEntries
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenInventory
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenSettlement
public import DCH.Unified.Merger.PhysMergerFinal.Finish.SurfaceAccount
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenBudget
public import DCH.Unified.Merger.PhysMergerFinal.Finish.OpenCharges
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

open EnclosedSpan
open GuardWindow.Queue (departures)
open Traversal (available)
namespace WingLedger
variable {M γ : ℕ} {r : Frame (A (3072+M))}
  {q : Routed r y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {x : Data} {w : SpineBack.Window}
  {m : ℕ} {tags : Links} {left right us vs old rows : List SiteData} {l e : Bool}
  {f₁ : First a (middle r) elapsed τ}

theorem settlement (a' : Body q c) (fc : Predict q c a'.ids x tags)
    (cut : Outlook.Expanded job ctx.bg.stock us left right vs l e)
    (gone : old.Perm (left ++ right))
    (order : ctx.rows.Perm (revised q ++ rows))
    (carry : Second.marked τ old ⊆ Second.marked τ rows)
    (paid : OpenBudget f₁ x (archiveReserve old) rows m γ 228)
    (west : (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr)
    (clean : ∀ d, w.dirty d = [])
    (size : w.sites.mid.length = (sta q ++ ctx.rows).length) :
    OpenSettlement q x c.plan w f₁ (shared q ctx) old rows m γ 228 := by
  exact ⟨previous cut gone,after fc a'.alloc order,carry,paid,le_rfl,
    by rw [entries c order];omega,c.renewal q a'.left a'.right,visits c order west east clean size⟩

end WingLedger
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
