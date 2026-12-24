module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.First
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open TwoPhaseEngine.Contact
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open scoped Classical

open Launch (Report Board Snapshot StageWidth Register treeSlot helper Refreshed baseHeap)
open FrontWire (Source Load pair)
open Mixed.Sweep (Wide WideMem mid enter)
open GuardWindowBridge Schedule
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}
variable {y : SiteData} {n : ℕ} {v : State} {l : Line}

variable {r : Report} {regs : Register} {a : Enclosed w t} {prior rows : List SiteData}
  {g : Heap} {k limit : ℕ}

open Launch (seekOnly selectTime regAt tableMem argReg Width StoreAt table)
open Probe (Count pos)
variable {i : Fin 24} {y₀ : StoreAt}

open Launch (Charge Paid refreshRate workspace)
set_option maxRecDepth 4096
set_option maxHeartbeats 800000

open Launch (End oldInner oldOuter edited family firstX lastX Found Holds index)
open Refresh (Origin Flank Ready Former Packet Parcel Task Clear)
open Set
variable {l rightEnd : End w τ} {j : Task w τ}
  {A B : List (SiteBand (oldInner w τ) (edited w τ) (family w τ))}
  {X : ℝ}

open DisjointCoreBack
open Decode (Signal Traced Arrangement Retained Grouped)
open Refresh (SweepResult workJobs)
open GuardWindowBridge.Schedule (Event)
variable {outcome : WideMem} {divHeap : Heap} {ds : List Signal}
variable {rs : Results w τ} {pass : Pass a g rows τ outcome k}
  {es : List Reverse.Entry} {board : Fin Whole → Word}
open Interleave (Stored)

open TieBookWrapper (volume)
variable {dest : RunMem} {cost : ℕ}


theorem runner_unique {s d t : RunMem} {k₀ k₁ : ℕ}
    (go : (runner b).Runs s d k₀ limit) (other : (runner b).Runs s t k₁ limit) : d = t := by
  obtain ⟨x,eq,one,_⟩ := go.call
  obtain ⟨y,other,two,_⟩ := other.call
  exact eq.symm.trans ((congrArg (runner b).memory (one.unique two).1).trans other)

/-- The log of the first sweep uses a separate divider per crossing.
Only the divider and node fields are used in decoding. -/
def logQuery (w : Work root I J K G u b flip p xs h f src out) (east : Bool) :
    MergerBands.Update.Query :=
  let west := w.data.lane (if east then b else !b)
  let right := w.data.lane (if east then !b else b)
  ⟨MergerReplace.Search.model (west.map Loc.point), MergerReplace.Search.model (right.map Loc.point),
    .point w.lo.point w.lo.cache,fun d => w.data.jump (if d = east then !b else b),
    MergerReplace.Search.atAddr (west.map Loc.node), MergerReplace.Search.atAddr (right.map Loc.node),
    0,⟨⟨0,0,west.length⟩,⟨0,0,right.length⟩⟩⟩

theorem runner_runs (a : Enclosed w t) (s : RunMem)
    (before : (table s.base.base.base.base).base.base.base = record t w.a.pivot)
    (read : Probe.Reading w (table s.base.base.base.base))
    (edit : PerturbedEdit I K b p xs J G flip) (c : Conditions w)
    (room : maximum t w + 24*itemRate*(volume I + xs.length) + 24*8 ≤ limit) :
    ∃ cost target, (runner b).Runs s target cost limit ∧
      ∀ᶠ τ in levels, Nonempty (First a target cost τ) := by
  have all := run_levels a s before read edit edit.pivot.2.2.2 c (logQuery w) room
  have any : ∃ cost target, (runner b).Runs s target cost limit := by
    obtain ⟨_,k,outcome,run,_⟩ := all.exists
    exact ⟨k,outcome,run⟩
  obtain ⟨target,run⟩ := Nat.find_spec any
  refine ⟨_,_,run,?_⟩
  filter_upwards [all] with τ some
  obtain ⟨i,other,go,⟨d⟩⟩ := some
  rw [runner_unique run go]
  exact ⟨{d with price := (Nat.find_min' any ⟨_,go⟩).trans d.price}⟩

#print axioms runner_runs

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
