module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseActual
public import DCH.Unified.Merger.SpineCore.Columns
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRepin
public import DCH.Unified.Merger.PhysMergerFinal.Finish.FuseRinse
import Mathlib.Tactic


@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreBack DisjointCoreCreate SymbolicCreate
open TieBookWrapper (Heap Row Split Mem Code Micro)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical

open Historical DisjointCoreWindow
set_option maxHeartbeats 600000

open Chord MarkerGap AdjacentRun SpineCore SpineCore.Init


def Covered (I : Params → Inputs) (x : Data) (j : Job) (us : List Loc) :=
  ∀ v ∈ us, ∀ᶠ τ in levels, ∃ z ∈ spine x, z.addr = claim j v ∧ z.polarity ≠ j.lane ∧
    (v.eval τ).1 ∈ Set.Ico ((Axis.columns τ (I τ) x).lo z) ((Axis.columns τ (I τ) x).hi z)

def fee (vs : List Loc) (gone : List Cut) :=
  1 + (visibleInside vs).length + gone.length

def Action (I : Params → Inputs) (root : ℕ) (j : Job) (x : Data) (h : Heap)
    (dst : Data) (k : Heap) (ticks : ℕ) :=
  ∃ pre vs tail g t gone, x.lane j.lane = pre ++ vs ++ tail ∧
    (∀ᶠ τ in levels, ∃ m : Opening x I j.lane τ, Details τ j m ∧ m.lo.1 ≤ m.hi.1 ∧
      m.eligible (protectedCuts m) = vs.map (Loc.eval τ)) ∧
    Processed x (rinse h vs) root j.lane vs dst g t gone ∧
    k = repinned j vs g ∧ ticks = fee vs gone

inductive Actions (I : Params → Inputs) (root : ℕ) : List Job → Data → Heap → Data → Heap → ℕ → Prop
  | nil {x h} : Actions I root [] x h x h 0
  | cons {x h y g dst k j js a b} :
      Action I root j x h y g a → Actions I root js y g dst k b →
      Actions I root (j::js) x h dst k (a+b)

end DCH.Unified.Merger.PhysMergerFinal.Finish.Fuse
