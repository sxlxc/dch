module
public import DCH.Unified.Merger.PhysMergerFinal.BackPrep.Route
public import DCH.Unified.Merger.DisjointCoreBack.HullRun
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.BackPrep
open PointerMachine MergerBands DisjointCoreBack
open TieBookWrapper (Heap)

abbrev HullWidth := 6

/-- Predecessor, successor, public head, root, job tape, and nil. -/
def hullPorts (w : Hull.Window) (js : List Job) : Fin HullWidth → Word :=
  ![.ptr w.pre, .ptr w.post, w.head, .ptr w.root, boxHead js, .nil]

def hullWalkRoute : Fin 16 → Source HullWidth :=
  ![.copy 0, .copy 4, .copy 1, .nil, .nil, .nil, .nil, .nil,
    .nil, .nil, .nil, .nil, .nil, .nil, .nil, .nil]

def hullPublishRoute : Fin 16 → Source HullWidth :=
  ![.nil, .copy 0, .copy 1, .copy 2, .nil, .nil, .nil, .nil,
    .nil, .copy 3, .nil, .nil, .nil, .nil, .nil, .nil]

def hullRoute : Fin 32 → Option (Source HullWidth) :=
  Fin.addCases (m := 16) (n := 16) (some ∘ hullWalkRoute) (some ∘ hullPublishRoute)

theorem hullRoute_spec (w : Hull.Window) (js : List Job) (d : Fin 32 → Word) :
    routed hullRoute (hullPorts w js) d = hullArgs w js := by
  funext i
  refine Fin.addCases (m := 16) (n := 16) (fun j => ?_) (fun j => ?_) i
  · rw [hullArgs, Banks.left_reg]
    fin_cases j <;> rfl
  · rw [hullArgs, show Fin.natAdd 16 j = Banks.right 16 16 j from rfl, Banks.right_reg]
    fin_cases j <;> rfl

def prepHullRoutine : Routine (HullWidth+32) 10 := routeRoutine 5 hullRoute

theorem prepHull_runs (w : Hull.Window) (js : List Job) (d : Fin 32 → Word) (h : Heap) :
    prepHullRoutine.Runs (Banks.store (hullPorts w js) d h)
      (Banks.store (hullPorts w js) (hullArgs w js) h) (routeCost 5 hullRoute) h.keys.card := by
  simpa only [prepHullRoutine, hullRoute_spec] using route_runs 5 hullRoute (hullPorts w js) d h rfl

end DCH.Unified.Merger.PhysMergerFinal.BackPrep
