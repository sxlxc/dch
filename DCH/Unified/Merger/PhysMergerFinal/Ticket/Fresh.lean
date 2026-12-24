module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.NoOld
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Guard
import Mathlib.Tactic

/-! The guarded span contains every newly exposed contact. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open DCH.Unified.JoinDelete
open Fusion
open Reverse (Entry Sheet Links Fits EventAt)
open Launch (oldInner edited family)
open CertRefine.Seed (Contains)
open GuardWindowBridge Schedule DisjointCoreBack
open FingerTree24Mut (Step)
open Contact (firstNode lastNode far separator divider)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory}
  {w : Work root I J K G u b flip p xs h f src out} {τ : Params}
  {x : Data} {sd : Bool} {base g g' : Heap} {east : Bool} {s t v : State}
  {es ys : List Entry} {en : Entry} {events old news : List Event} {item : Event}
  {q : Exact.Query} {j : BandJob} {z : BoundRec}
  {bands : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {e : EventAt w τ}
variable {marks rest : List (Bool × EventAt w τ)} {change : Bool → Update.Query}
  {r : TieBookWrapper.Row} {i : ℕ}

open Set Launch
variable {z : Point}

theorem fresh_inside (ctx : Stage2Input τ (frontSource w.post))
    (hulls : z ∈ upperHull (oldInner w τ) ∩ upperHull (edited w τ))
    (new : z ∉ upperHull (oldOuter w τ)) :
    z.1 ∈ Ioo ctx.w.faces.p.point.1 ctx.w.faces.q.point.1 := guard_range ctx.w hulls new


end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
