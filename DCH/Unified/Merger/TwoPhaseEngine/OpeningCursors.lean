module
public import DCH.Unified.Merger.TwoPhaseEngine.FrontCursorVacancy
public import DCH.Unified.Merger.TwoPhaseEngine.ChildResident
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {b flip : Bool}
  {p : Point} {xs : List Point} {f : Heap} {τ : Params}
  {scan : StageSource r I J K G b flip p xs f} {e : EngineInput τ scan}
  {v : Opening.Mem} {y z : State} {o : Heap} {hist : List (Bool × SiteData)}
  {m : ℕ} {gone : Finset ℕ} {site : SiteData}

theorem OpenOrder.no_stationary_straddles (order : OpenOrder e v y hist m gone)
    (sp : Split z.heap o y.heap) {S T : Finset Point} {H : Finset Shortcut}
    {j : Refine.Job S T H} (mem : j.z ∈ stream false hist) :
    ¬ Refine.Straddles scan.data (!b) τ z.heap j := by
  rintro ⟨a,_,_,_,cursor,_⟩
  rw [(order.null_stationary_cursor sp mem).1] at cursor
  contradiction

end DCH.Unified.Merger.TwoPhaseEngine
