module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Arguments
public import DCH.Unified.Merger.TwoPhaseEngine.Resume
import Mathlib.Tactic

/-! Load the repaired queue and the retained column tree for the mixed sweep. -/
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

def blank (n : ℕ) : Fin n → Source StageWidth := fun _ => .clear
def inputs := Function.update (blank R_tp) (port 1) (.copy (helper 16))
def patch : Fin R_tp → Source StageWidth := fun i => .copy (treeSlot i)
def ports : Fin Wide → Source StageWidth :=
  pair (pair (pair (pair (pair (blank R_win) inputs) patch) (blank R_tp)) (blank R_tp)) (blank 1)

def queue (rows : List SiteData) : State :=
  ⟨Function.update (fun _ => .nil) (port 1) (front (rows.map SiteData.addr)), ∅⟩
def tree (w : Work root I J K G u b flip p xs h f src out) (g : Heap) : State := ⟨w.z.reg,g⟩
def start (w : Work root I J K G u b flip p xs h f src out) (g : Heap) (rows : List SiteData) :=
  mid ⟨fun _ => .nil,∅⟩ (queue rows) (tree w g) (fun _ => .nil) (fun _ => .nil) .nil

theorem queue_regs (rows : List SiteData) :
    (queue rows).reg (port 1) = front (rows.map SiteData.addr) ∧
    saved (queue rows) (DisjointCoreTwoPhase.arg 9) = .nil ∧
    saved (queue rows) (Emit.source 3) = .nil := by
  simp (disch := first | exact (apart _ _).symm | exact apart _ _)
    [queue,Fusion.reg_saved]

set_option maxRecDepth 4096 in
theorem load (a : Enclosed w t) (snap : Snapshot w t r)
    (head : regs (high 16) = front (rows.map SiteData.addr)) (g : Heap)
    (scratch : Fin Wide → Word) :
    let d : Board := {(r.extend regs) with heap := g}
    (FrontWire.fill ports).Runs (d.extend scratch) (d.extend (start w g rows).reg)
      (2*Wide) d.size := by
  intro d
  have empty (n) : Load d (blank n) (fun _ => .nil) := fun _ => rfl
  have ptr : d.reg (helper 16) = _ := (Banks.right_reg ..).trans head
  have q : Load d inputs (queue rows).reg :=
    (empty _).update (port 1) (x:=.copy (helper 16)) ptr.symm
  have tr : Load d patch w.z.reg := fun i => (snap.tree_reg a regs i).symm
  exact FrontWire.fill_runs (((((empty _).pair q g).pair tr g).pair (empty _) g |>.pair
    (empty _) g).pair (empty _) g) scratch

end DCH.Unified.Merger.PhysMergerFinal.Start.Refinement
