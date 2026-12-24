module
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Prepare
public import DCH.Unified.Merger.PhysMergerFinal.Refinement.Contacts
public import DCH.Unified.Merger.PhysMergerFinal.Reverse.Sheet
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

open Reverse (Entry Fits)
abbrev Arena := Store (Whole + R_tp) 10
def active (d : Arena) : State := ⟨d.extra,d.heap⟩

structure Extra (x : Data) (sd : Bool) (d t : Arena) (next : Word) (en : Entry) : Prop where
  bank : t.base.reg = d.base.reg
  saved' : saved (active t) = Function.update (saved (active d)) (arg 3) (.ptr en.addr)
  cursor : (active t).reg (port 0) = (active d).reg (port 0)
  region : Region t.heap d.heap en.ids
  link : t.heap.lookup en.addr = some (en.row next)
  live : Entry.live x sd t.heap en

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
