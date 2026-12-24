module
public import DCH.Unified.Merger.PhysMergerFinal.Ticket.Adjacent
import Mathlib.Tactic

/-! A surviving divider beyond the edited interval, oriented by the two supporting edges. -/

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

open Set

def OffPatch (w : Work root I J K G u b flip p xs h f src out) (τ : Params) (east : Bool) (z : Point) :=
  if east then (w.hi.eval τ).1 < z.1 else z.1 < (w.lo.eval τ).1


def Outer (w : Work root I J K G u b flip p xs h f src out) (τ : Params) (east : Bool)
    (e : EventAt w τ) :=
  OffPatch w τ east e.point ∧ ∃ c : EdgeEquality (edited w τ) (oldInner w τ) ∅, c.point = e.point ∧
    if east then edgeSlope c.l c.r < edgeSlope e.l e.r else edgeSlope e.l e.r < edgeSlope c.l c.r

abbrev Mark (w : Work root I J K G u b flip p xs h f src out) (τ : Params) :=
  Bool × EventAt w τ

def Fringe (w : Work root I J K G u b flip p xs h f src out) (τ : Params)
    (east : Bool) (ms : List (Mark w τ)) :=
  ms.length ≤ 1 ∧ ∀ m ∈ ms, m.1 = east ∧ Outer w τ east m.2

theorem fringe_empty (w : Work root I J K G u b flip p xs h f src out) (τ : Params) (east : Bool) :
    Fringe w τ east [] := by simp [Fringe]

end DCH.Unified.Merger.PhysMergerFinal.Start.Ticket
