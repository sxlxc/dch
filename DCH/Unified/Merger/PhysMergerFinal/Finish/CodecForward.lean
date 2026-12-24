module
public import DCH.Unified.Merger.PhysMergerFinal.Finish.CodecOutside
import Mathlib.Tactic

/-! Reinterpret the stationary archive on the unchanged clipped region. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
open PointerMachine HeapFrame DCH.Merger DCH.Unified.JoinDelete
open DisjointCore DisjointCoreCreate DisjointCoreWindow SpineCore
open TieBookWrapper (Heap Row Split Mem Code Micro Name)
open FingerTree24Mut (Step)
open PerturbCmp Filter
open scoped Classical
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
variable {h g f : Heap} {root i j : ℕ} {d : Bool} {l r v : Loc} {vs : List Loc}
  {s : Mem} {c : Cut} {x : Data} {pre tail xs ys : List Loc} {row : Row}
  {I : Inputs} {K : Finset Point} {u : Name} {enc : Bool}

open Set Overlay Historical Exchange
variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {left right : Point} {view : SpliceView} {own : SpliceView.AnchorOwners view}
  {ss us : List SiteData} {k : Shortcut}
  {q a b : Point} {z : SiteData}


namespace Cover
variable (m : Cover S V T H L view left right)
include m

variable {p q : SiteEnd S V H} {tab : CandidateTable S}

theorem discretized : UpperChain (discretize T H) = UpperChain (discretize V H) := by
  have eq : vertexFinset (discretize T H) = vertexFinset (discretize V H) := by
    ext x
    simp only [mem_vertexFinset,upperVertices,discretize_exact,m.same]
  rw [UpperChain,UpperChain,eq]

def site : SiteEnd S V H → SiteEnd S T H
  | .selected c => .selected (m.chosen c)
  | .equality e => .equality (m.forward e)

theorem point (p : SiteEnd S V H) : (m.site p).point = p.point := by cases p <;> rfl

theorem saved (a : Archived tab p q) : Nonempty (Archived tab (m.site p) (m.site q)) := by
  have ordered : (m.site p).Ordered (m.site q) := by cases p <;> cases q <;> exact a.valid.2.1
  have red : (m.site p).redExit = p.redExit := by cases p <;> rfl
  have blue : (m.site q).blueExit = q.blueExit := by cases q <;> rfl
  exact ⟨a.saved,⟨by simpa only [m.point] using a.valid.1,ordered,
    by simpa only [red,blue] using a.valid.2.2.1,a.valid.2.2.2⟩,by simpa only [m.point] using a.frame⟩

def cell (c : Cell tab p q) : Cell tab (m.site p) (m.site q) := by
  cases c with
  | forward p q ar sound width =>
    let f := (m.saved ar).some
    have gap := SiteEnd.covered_gap _ _ f.valid.2.1
      (f.valid.1.search_covered f.valid.2.2.1 f.valid.2.2.2)
    refine .forward _ _ f ⟨gap,?_⟩ (by simpa only [m.point] using width)
    intro x pos
    simp only [m.point] at pos
    rw [m.discretized]
    exact sound.2 _ pos
  | reverse e f width sign =>
    refine .reverse (m.forward e) (m.forward f) width ?_
    rw [m.discretized]
    exact sign

def sites : {p q : SiteEnd S V H} → Historical.Sites tab p q →
    Historical.Sites tab (m.site p) (m.site q)
  | _,_,.done _ => .done _
  | _,_,.step c tail => .step (m.cell c) (sites tail)

theorem matching {e : BoundRec} {d : Bool} (h : e.matches τ d p) : e.matches τ d (m.site p) := by
  cases p with
  | selected _ => exact h
  | equality c =>
    obtain ⟨k,v,line,ml,adj,along⟩ := h
    refine ⟨k,v,line,ml,?_,along⟩
    have span := DCH.Merger.Exterior.segment_column adj.2.2.1.le along
    rcases m.far_forward c with a|b
    · exact Border.unaffected (m.wing false) adj (.inl (span.1.trans_lt a))
    exact Border.unaffected (m.wing true) adj (.inr (b.trans_le span.2))

theorem ordinary (s : Historical.Sites tab p q)
    (old : List.Forall₂ (History.Corresponds τ) (inside s) ss) :
    List.Forall₂ (History.Corresponds τ) (inside (m.sites s)) ss := by
  induction s generalizing ss with
  | done => cases old;exact .nil
  | step c _ ih =>
    cases c with
    | reverse => exact ih old
    | forward p q =>
      cases old with
      | cons h t =>
        refine .cons ⟨m.matching h.low,m.matching h.high,?_⟩ (ih t)
        simpa only [m.point] using h.points

end Cover

end DCH.Unified.Merger.PhysMergerFinal.Finish.Codec
