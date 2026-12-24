module
public import DCH.Unified.Merger.TwoPhaseEngine.Prepared
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Split Name)
open DCH.JoinDelete.Physical (Directory)
open PerturbCmp PhysMergerStep Historical Overlay Filter
open scoped Classical


variable {S T V U : Finset Point} {H G L : Finset Shortcut} {τ : Params} {view : SpliceView}
  {tab : CandidateTable S} {W : EdgeWindows S U} {p q : SiteEnd S V G}
  {sites : Sites tab p q} {init : Updated T U H p} {arr : ColumnArray (UpperChain U)}
  {raw : List (SiteBand S T H)} {rows : List (Bool × SiteData)}

/-- Each segment names the exact physical input row, the comparison
at its right boundary and the fragment of the historical pass it owns. -/
def Segment (τ : Params) (view : SpliceView) (L : Finset Shortcut)
    (tab : CandidateTable S) (W : EdgeWindows S U) (G : Finset Shortcut) (V : Finset Point)
    (row : Bool × SiteData) (out : List (SiteBand S T H)) :=
  ∃ (l r : SiteEnd S V G) (cell : Cell tab l r) (a : Updated T U H l) (b : Updated T U H r)
      (cursor : ColumnArray (UpperChain U)),
    HistoricalRow τ view L cell.band row ∧
    b.current.inversions = (if (cursor.align r.point.1).2.2.1.2 < r.point.2 then 1 else 0) ∧
    Historical.Step W cell a b out ∧ ArchiveOrder.Ordered out 1

theorem segments (pass : Historical.Pass W sites init arr raw)
    (al : sites.bands.Forall₂ (HistoricalRow τ view L) rows) :
    ∃ blocks, blocks.flatten = raw ∧ rows.Forall₂ (Segment τ view L tab W G V) blocks := by
  induction pass generalizing rows with
  | done => cases al;exact ⟨[],rfl,.nil⟩
  | step arr a b test first _ ih =>
    rw [Sites.bands] at al
    cases al with
    | cons head more =>
      obtain ⟨blocks,rfl,rest⟩ := ih more
      exact ⟨_::blocks,rfl,.cons ⟨_,_,_,a,b,arr,head,test,first,ArchiveOrder.cell first⟩ rest⟩

theorem reverse_segment {z : SiteData}
    (step : Segment τ view L tab W G V (true,z) raw) :
    z.inner = [] ∧ ∃ (e f : EdgeEquality S V G)
      (a : Updated T U H (.equality e)) (b : Updated T U H (.equality f)),
      HistoricalRow τ view L (.reversed (.equality e) (.equality f)) (true,z) ∧
      raw = [.reversed a.reverseEnd b.reverseEnd] := by
  obtain ⟨_,_,cell,_,_,_,row,_,run,_⟩ := step
  cases run with
  | forward => exact False.elim row
  | reverse e f _ _ a b =>
    refine ⟨?_,e,f,a,b,row,rfl⟩
    obtain ⟨_,_,_,_,_,_,_,empty⟩ := row
    exact empty

/-- An old equality is strictly inside an edge. No locator in the
stationary lane can serve as the point query at its column. -/
theorem equality_not_locator {lane : List Loc} (chain : ChainAt lane τ S)
    (e : EdgeEquality S V G) : ∀ z ∈ lane, (z.eval τ).1 ≠ e.point.1 := by
  intro z mem
  have m := List.mem_map_of_mem (f:=Loc.eval τ) mem
  rw [chain.order] at m
  exact e.no_vertex (mem_upperChain.mp m)

end DCH.Unified.Merger.TwoPhaseEngine
