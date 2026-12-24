module
public import DCH.Unified.Merger.PhysMergerFinal.Forward.Single
public import DCH.Unified.Merger.TwoPhaseEngine.CellHeld
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Border
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open scoped Classical
open Fusion Refine Start.Decode
open GuardWindowBridge Schedule
set_option maxHeartbeats 800000
set_option maxRecDepth 4096
variable {S T : Finset Point} {H : Finset Shortcut} {τ : Params}
  {W : EdgeWindows S (discretize T H)}
  {p q : SiteEnd S T H} {s : PayloadState S} {j : Refine.Job S T H} {tab : CandidateTable S}
  {os out : List Op} {rs : List (Report S T H)} {bs : List (StoredBand S T H)}
  {es : List (PhaseEvent S T H)} {zs : List SiteData} {events : List Event}

def Clear (bs : List (StoredBand S T H)) :=
  ∀ e f, StoredBand.inverted e f ∉ bs

theorem ordinary (trace : CellTrace W p q s bs es)
    (above : ∀ x ∈ Set.Ioo p.point.1 q.point.1,
      roof (UpperChain S) x < roof (UpperChain (discretize T H)) x) :
    Clear bs ∧ (es.map Refine.columns).sum = 0 := by
  induction trace with
  | zero => exact ⟨by simp [Clear],rfl⟩
  | pause => exact ⟨by simp [Clear],rfl⟩
  | select _ _ c _ l r _ _ il ir =>
    obtain ⟨al,bl⟩ := il (fun x h => above x ⟨h.1,h.2.trans r.1⟩)
    obtain ⟨ar,br⟩ := ir (fun x h => above x ⟨l.1.trans h.1,h.2⟩)
    exact ⟨fun e f m => (List.mem_append.mp m).elim (al e f) (ar e f),by simp [bl,br,Refine.columns]⟩
  | invert _ _ _ _ hit =>
    exact (lt_asymm (above _ ⟨hit.left.1.trans_lt hit.left.2,hit.right.1.trans_le hit.right.2⟩)
      (hit.polarity _ ⟨hit.left.2,hit.right.1⟩)).elim

theorem pair_append {α β : Type} {R : α → β → Prop} {l u : List α} {r v : List β}
    (one : List.Forall₂ R l r) (two : List.Forall₂ R u v) :
    List.Forall₂ R (l ++ u) (r ++ v) := by
  induction one with
  | nil => exact two
  | cons p _ ih => exact .cons p ih

theorem ordered (ord : Start.Decode.Order τ os bs out) (clean : Clear bs) :
    List.Forall₂ (Refine.Matches τ) bs (os.filterMap Op.parked) := by
  induction ord with
  | pause m => exact .cons m .nil
  | select _ _ il ir =>
    rw [List.filterMap_append,List.filterMap_append]
    simp only [List.filterMap_cons,Op.parked,List.filterMap_nil,List.append_nil]
    exact pair_append (il fun e f m => clean e f (List.mem_append_left _ m))
      (ir fun e f m => clean e f (List.mem_append_right _ m))
  | invert => exact (clean _ _ (List.mem_append_right _ List.mem_cons_self)).elim

theorem held (forest : Start.Decode.Forest τ W [j] os rs)
    (model : RoofSite S T (discretize T H) H j.a.point.1 j.d.point.1)
    (above : Above (discretize T H) j)
    (frame : CandidateFrame tab j.a.point j.d.point j.state.rows)
    (log : Emissions τ [] events rs) (kept : os.filterMap Op.parked = zs) :
    events = [] ∧ ∃ cells : HeldSites tab j.a j.d, aligned τ cells zs ∧
      SiteBand.Tiling (discretize T H) j.a.point.1 j.d.point.1 (cellBands cells) := by
  cases forest with
  | cons trace enc tail =>
    cases tail
    obtain ⟨clean,nothing⟩ := ordinary trace above
    refine ⟨?_,trace.held model frame (kept ▸ ordered enc clean)⟩
    obtain ⟨fresh,rfl,_,same⟩ := log
    have eq := congrArg Multiset.card same
    simp [reportColumns,nothing] at eq
    simp [eq]

end DCH.Unified.Merger.PhysMergerFinal.Border
