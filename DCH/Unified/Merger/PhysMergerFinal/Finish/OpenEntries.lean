module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.RoutedBudget
public import DCH.Unified.Merger.PhysMergerFinal.Finish.PublicationBody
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
open Retiring
variable {r₀ : Frame (3+N)} {q : Routed r₀ y events div initial final s a elapsed work}
  {ctx : Context q} {c : Records q ctx} {rows : List SiteData} {w : SpineBack.Window}

namespace WingLedger

theorem entries (c : Records q ctx) (order : ctx.rows.Perm (revised q ++ rows)) :
    c.plan.count = (sta q).length + (revised q).length + q.selected.items.length + rows.length := by
  have split (ps : List CrossingWire.Item) :
      (CrossingWire.sideSites ps false).length + (CrossingWire.sideSites ps true).length =
        ps.length := by
    unfold CrossingWire.sideSites
    simp only [List.length_map]
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      cases hp : p.site.polarity <;> simp [hp] at ih ⊢ <;> omega
  have same : c.plan.count =
      (sta q).length + (ctx.rows).length + ctx.items.length := by
    change (ctx.side q false).fresh.length + (ctx.side q true).fresh.length = _
    simp only [Context.side,Basis.segment,List.length_append]
    have aux (b : Bool) (l e : List SiteData) : (plainSide b false l e).length + (plainSide b true l e).length = l.length + e.length := by
      cases b <;> simp [plainSide,add_comm]
    have eq : (plainSide b false (sta q) (ctx.rows)).length +
        (plainSide b true (sta q) (ctx.rows)).length =
          (sta q).length + (ctx.rows).length := aux b _ _
    have sizes := split ctx.items
    omega
  have old := congrArg List.length q.selected.batch.after_.originals.1
  have now := congrArg List.length ctx.batch.after_.originals.1
  have more := order.length_eq
  simp only [List.length_map,List.length_append] at old now more
  omega

theorem visits (c : Records q ctx)
    (order : ctx.rows.Perm (revised q ++ rows))
    (west : (w.cuts false).mid.map Loc.addr = c.plan.left.vs.map Loc.addr)
    (east : (w.cuts true).mid.map Loc.addr = c.plan.right.vs.map Loc.addr)
    (clean : ∀ d, w.dirty d = [])
    (size : w.sites.mid.length = (sta q ++ ctx.rows).length) :
    Selective.visits w ≤ (feeds q.pass 2).length + rows.length + 64 := by
  have l := congrArg List.length west
  have r := congrArg List.length east
  have eq : (feeds q.pass 2).length = (sta q ++ revised q).length := by
    change (names (q.pass.result.fresh.map Prod.snd)).length = _
    rw [names,List.length_map]
    exact q.pass.result.weave.1.perm.length_eq
  have more := order.length_eq
  have small := c.small_left q
  have tiny := c.small_right q
  unfold Selective.visits
  simp only [clean,List.length_nil,eq,List.length_map,List.length_append] at l r more size ⊢
  omega

end WingLedger
end Block
end DCH.Unified.Merger.PhysMergerFinal.Finish
