module
public import DCH.Unified.Merger.PhysMergerFinal.Fixed.Both
import Mathlib.Tactic

/-! Interface of the stationary endpoint refresh over the entire mixed worklist. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Fixed
open SymbolicApply (TaggedPointRow)
open CertRefine.Seed (Contains)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete (ifEq ifEq_true ifEq_false)
variable {v r q : State} {y x : SiteData} {g g' : Heap} {a : Enclosed w t}
  {pre post ys zs : List SiteData} {j : ℕ}

open DCH.Unified.JoinDelete (rCopy repeatWhileNeq)
open Candidate (openCode closedCode)

def both : Machine := .seq (port 27) (refresh false) (refresh true)

def walkFlag (b : Bool) : Step R_tp 10 := .seqList [
  .read (high 0) 6 (port 1),.const (openCode (!b)) (port 2),.const (closedCode (!b)) (port 3),
  .ifEq (port 1) (port 2) (.copy (high 0) (port 4))
    (.ifEq (port 1) (port 3) (.copy (high 0) (port 4)) (.clear (port 4)))]

def advance (b : Bool) : Machine := .seq (port 27) ((walkFlag b).toRoutine (port 27))
  (ifEq (port 4) (high 15) (.skip _ _) both)

def shift : Step R_tp 10 := .read (high 0) 9 (high 0)
def step (b : Bool) : Machine := .seq (port 27) (advance b) (shift.toRoutine (port 27))
def loop (b : Bool) : Machine := repeatWhileNeq (high 0) (high 15) (port 27) (step b)
def sweep (b : Bool) : Machine := .seq (port 27) (rCopy (high 16) (high 0)) (loop b)
def stepRate := Meter.bodyFee false + Meter.bodyFee true + 120
def sweepRate := 24*stepRate + 3

structure Swept (a : Enclosed w t) (v r : State) (ys zs : List SiteData) : Prop where
  head : bankRegs r 16 = DisjointCore.front (zs.map SiteData.addr)
  work : Refresh.Working w r.heap zs
  keys : r.heap.keys = v.heap.keys
  away : ∀ i ∉ ys.flatMap SiteData.ids, r.heap.lookup i = v.heap.lookup i
  ids : zs.flatMap SiteData.ids = ys.flatMap SiteData.ids
  addr : zs.map SiteData.addr = ys.map SiteData.addr
  reserve : archiveReserve zs = archiveReserve ys
  fields : List.Forall₂ Fields ys zs
  both : List.Forall₂ (Both w) ys zs
  next : ∀ᶠ τ in levels, List.Forall₂ (Refresh.Next a r.heap τ) ys zs

end Fixed
end DCH.Unified.Merger.PhysMergerFinal.Start
