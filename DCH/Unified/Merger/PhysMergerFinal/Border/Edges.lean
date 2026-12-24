module
public import DCH.Unified.Merger.PhysMergerFinal.Border.Expose
public import DCH.Unified.Merger.TwoPhaseEngine.StampColors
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



open PacketSite SplitterFast Splitter Splitter.ClosedTree
open FingerTree24Mut (Item)
open FingerTree24SplitJoin (Rep)
variable {x : SiteData} {a f : Heap} {u y : ArchivePath.State}
  {c : ProtectedColoring x.entries.length}


open DisjointCoreWindow.Opening

def Regular (x : SiteData) :=
  ∀ c, fastSplitter.closed x.handle x.entries c x.splitterPhi x.storage →
    Edge c → x.entries ≠ [] → Wrapped false Single x.handle x.entries c x.splitterPhi x.storage

theorem edge_of_covered (arc : Archived tab p q)
    (bits : ExactColors (z:=x) arc.saved.rows.items p.redExit q.blueExit c)
    (eq : p.redExit = none ∨ q.blueExit = none) :
    Edge c := by
  have covered := arc.valid.1.search_covered arc.valid.2.2.1 arc.valid.2.2.2
  have len := bits.1
  have elems (i : ℕ) (hi : i < arc.saved.rows.items.length) :=
    covered _ (arc.valid.1.contained _ (List.getElem_mem hi))
  have tests (i : ℕ) (hi : i < arc.saved.rows.items.length) := bits.2 i hi
  simp only [ProtectedColoring.inspect,Prod.mk.injEq,decide_eq_decide] at tests
  rcases eq with eq|eq
  · left
    by_contra! bad
    have lt : 0 < arc.saved.rows.items.length := by have := c.beforeBlue.isLt;omega
    have blue := (elems 0 lt).resolve_left (by simp [eq,siteRed])
    have := (tests _ lt).2.mpr blue
    omega
  right
  by_contra! bad
  have lt : c.redEnd.val < arc.saved.rows.items.length := by have := c.redEnd.isLt;omega
  have red := (elems _ lt).resolve_right (by simp [eq,siteBlue])
  have := (tests _ lt).1.mpr red
  omega

theorem exposed {data : Data} {h : Heap} (arc : Archived tab p q)
    (reg : Regular x) (guards : Stamp.Guards τ S T H x)
    (len : x.keys.length = x.inner.length)
    (lo : x.lo.matches τ false p) (hi : x.hi.matches τ true q)
    (pts : arc.saved.rows.items.map SiteInput.p = x.inner.map (Loc.eval τ))
    (tree : CutList.ClosedSite data h x) (nonempty : x.inner ≠ [])
    (eq : p.redExit = none ∨ q.blueExit = none) : Exposed x := by
  have joined := suspended_of_closed tree nonempty
  obtain ⟨c,tr,bits⟩ := guards.recover len lo hi pts arc.valid.1.ordered joined
  have edge := edge_of_covered arc bits eq
  have nz : x.entries ≠ [] := by
    apply List.ne_nil_of_length_pos
    simpa [SiteData.entries,len] using List.length_pos_iff.mpr nonempty
  exact ⟨c,reg c tr edge nz,edge⟩

end DCH.Unified.Merger.PhysMergerFinal.Border
