module
public import DCH.Unified.Merger.PhysMergerFinal.Launch.Mount
import Mathlib.Tactic

/-! Recover the stationary edge from the same query that measured the old endpoint. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start.Launch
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

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {src out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f src out} {z : SiteData}
  {back wall : Bool} {q : Exact.Query} {s : State} {τ : Params}


section
abbrev oldInner (_ : Work root I J K G u b flip p xs h f src out) (τ : Params) := ((painted τ J G).side (!b)).toFinset
abbrev oldOuter (_ : Work root I J K G u b flip p xs h f src out) (τ : Params) := ((painted τ I K).side b).toFinset
abbrev edited (_ : Work root I J K G u b flip p xs h f src out) (τ : Params) := ((painted τ J G).side b).toFinset
abbrev family (w : Work root I J K G u b flip p xs h f src out) (τ : Params) := w.x.family τ b
end

def Station (lane : List Loc) (τ : Params) (wall : Bool) (q : Exact.Query)
    {S V : Finset Point} {H : Finset Shortcut} (e : SiteEnd S V H) : Prop :=
  match e with
  | .equality g => wall = false ∧ q.a ∈ lane ∧ q.b ∈ lane ∧
      q.a.eval τ = g.l ∧ q.b.eval τ = g.r
  | .selected c => wall = true ∧ q.a ∈ lane ∧ q.a.eval τ = c.origin

theorem crossing_station (a : Enclosed w t) (mem : z ∈ stream false w.hist)
    {l r : Loc} {line : Line} (rows : CrossingRows w.x w.data b t.heap z back l r line) :
    ∀ᶠ τ in levels, ∀ e : SiteEnd (oldInner w τ) (oldOuter w τ) (family w τ), (if back then z.hi else z.lo).matches τ back e →
      Station (w.data.lane (!b)) τ false (w.query t l r line) e := by
  filter_upwards [a.inner_edge] with τ inner
  intro e ok
  cases e with
  | selected c => exact Kind.noConfusion (rows.kind.symm.trans ok.1)
  | equality g =>
    obtain ⟨i,j,seq,vertex,lo,hi,lc,rc,step,prev⟩ := inner z mem back g ok
    have other : CrossingRows w.x w.data b t.heap z back i j line :=
      ⟨seq,vertex,rows.kind,rows.ref,rows.sourceA,rows.sourceB,lc,rc,step,prev,
        rows.site,rows.bound,rows.edge⟩
    obtain ⟨left,right,_⟩ := rows.evals other τ
    obtain ⟨pre,post,pair⟩ := rows.pair
    exact ⟨rfl,show l ∈ _ by simp [pair],show r ∈ _ by simp [pair],left.trans lo,right.trans hi⟩

theorem wall_station (rows : WallRows w.data b t.heap z back) (e : SiteEnd (oldInner w τ) (oldOuter w τ) (family w τ))
    (ok : (if back then z.hi else z.lo).matches τ back e) :
    Station (w.data.lane (!b)) τ true (Exact.point (if back then z.hi else z.lo).vertex) e := by
  cases e with
  | selected c => exact ⟨rfl,rows.vertex,ok.2.1⟩
  | equality g => exact Kind.noConfusion (rows.kind.symm.trans ok.1)

theorem Station.start {A B : Finset Point} {G : Finset Shortcut} {lane : List Loc} {loc : Point → Loc}
    {e : SiteEnd A B G} (st : Station lane τ wall q e)
    (inv : ∀ j ∈ lane, loc (j.eval τ) = j)
    {y : ℝ} (span : InnerSpan (UpperChain A) y)
    (width : axis (!back) e.point.1 < axis (!back) y) :
    ∃ i j, Starts (!back) A e.point.1 i j ∧ Facing back wall q (loc i) (loc j) := by
  cases e with
  | selected c =>
    obtain ⟨rfl,ma,ha⟩ := st
    obtain ⟨j,arc⟩ := next_arc c.rays.vertex width span
    refine ⟨c.origin,j,⟨arc,le_rfl,arc.points.2.2⟩,?_⟩
    exact (ha ▸ inv q.a ma : loc c.origin = q.a).symm
  | equality g =>
    obtain ⟨rfl,ma,mb,ha,hb⟩ := st
    have left : loc g.l = q.a := ha ▸ inv q.a ma
    have right : loc g.r = q.b := hb ▸ inv q.b mb
    cases back
    · exact ⟨g.l,g.r,⟨g.edge,g.column.1.le,g.column.2⟩,left.symm,right.symm⟩
    exact ⟨g.r,g.l,⟨g.edge,neg_le_neg g.column.2.le,neg_lt_neg g.column.1⟩,left.symm,right.symm⟩

end DCH.Unified.Merger.PhysMergerFinal.Start.Launch
