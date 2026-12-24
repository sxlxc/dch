module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CutCommit
import Mathlib.Tactic

/-! The idle commands preserve both the register banks and the heap. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Name)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Start
variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} {z : SiteData}
  {east : Bool} {value : Word}

namespace Stationary
open Shorten (Targets commit commitBoth commitTime)
open Set DisjointCoreCreate.Bridge SpineCore.Init.Ends
variable {x : Data} {c : Cut} {l r v : Loc} {τ : Params} {A B : Inputs}

open TieBookWrapper (Row)
open FingerTree24Mut (Step)
open DCH.Unified.JoinDelete
variable {g : Heap} {m : Tip.Scratch} {u' : Loc}

open Probe (TableWidth TableMem)
open Tip (Register Scratch)


variable {ls rs a : Register} {k base : Heap}


theorem silent (ok : Assessed w east a) :
    (commit east).exec ⟨a,g⟩ = some ⟨a,g⟩ :=
  Step.exec_ifEq_true (ok.zero.trans ok.nil.symm) (Step.exec_skip _)

theorem commitBoth_runs (old : SpineFront.HistoricalTips w.x I K b) (left : Assessed w false ls)
    (right : Assessed w true rs)
    (_live : ls 5 = .nil → rs 5 = .nil → Targets w g) :
    ∃ k dst, commitBoth.Runs (Banks.store ls rs g) (Banks.store ls rs dst) commitTime g.keys.card ∧
      Tried w false g ⟨ls,k⟩ ∧ Tried w true k ⟨rs,dst⟩ ∧
      (ls 0 = .nil ∨ rs 0 = .nil) ∧ dst.keys = g.keys := by
  exact ⟨g,g,(Banks.runs 4 (Step.sound _ 4 (silent (g:=g) left)).1
    (Step.sound _ 4 (silent (g:=g) right)).1).mono le_rfl (max_le le_rfl le_rfl),
    clear left,clear right,one_hit old left right,rfl⟩

end Stationary
end DCH.Unified.Merger.PhysMergerFinal.Finish
