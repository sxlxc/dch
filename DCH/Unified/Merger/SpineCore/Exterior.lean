module
public import DCH.Unified.Merger.SpineCore.GuardBounds
public import DCH.Unified.Merger.PhysMergerStep.Exterior
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.SpineCore
open PointerMachine DCH.Merger DCH.Unified.JoinDelete
open DisjointCore PerturbCmp Filter
open TieBookWrapper (Heap Row Split Name volume)
open scoped Classical
open Overlay Historical Exchange GuardIndex Set DisjointCoreWindow

variable {S V T : Finset Point} {H L : Finset Shortcut} {τ : Params}
  {ss us : List SiteData} {view : SpliceView} {l r : Point} {own : SpliceView.AnchorOwners view}
  {z : SiteData} {c : Columns}


variable {x : Data} {a b : ℝ} {pre post zs : List SiteData}

private theorem end_le (tiles : Interval c a b zs) (lt : a < b)
    (test : ∀ y ∈ zs, c.hi y ≤ c.lo z) :
    b ≤ c.lo z := by
  induction tiles with
  | done => exact (lt_irrefl _ lt).elim
  | @step a b y ys _ tail ih =>
    cases ys with
    | nil => cases tail;exact test _ List.mem_cons_self
    | cons v vs =>
      by_cases h : c.hi y < b
      · exact ih h (fun _ m => test _ (.tail _ m))
      exact (le_of_not_gt h).trans (test _ List.mem_cons_self)

theorem Interval.exterior (tiles : Interval c a b zs) (lt : a < b) (ord : Ordered x c)
    (split : spine x = pre ++ (zs ++ post)) (m : z ∈ pre ++ post) :
    c.hi z ≤ a ∨ b ≤ c.lo z := by
  have sorted := ord.sorted
  rw [split] at sorted
  obtain ⟨_,tail,before⟩ := List.pairwise_append.mp sorted
  rcases List.mem_append.mp m with left|right
  · cases tiles with
    | done => exact (lt_irrefl _ lt).elim
    | step eq _ => exact .inl ((before z left _ List.mem_cons_self).trans_eq eq)
  exact .inr (end_le tiles lt (fun _ n => (List.pairwise_append.mp tail).2.2 _ n _ right))

def Avoids (τ : Params) (old : Point) (z : SiteData) :=
  z.lo.vertex.eval τ ≠ old ∧ z.hi.vertex.eval τ ≠ old ∧ old ∉ z.inner.map (Loc.eval τ)

private theorem paired {α : Type} {R : α → SiteData → Prop} {xs : List α}
    (rel : List.Forall₂ R xs ss) (mem : z ∈ ss) : ∃ y, R y z := by
  induction rel with
  | nil => cases mem
  | cons h _ ih =>
    rcases List.mem_cons.mp mem with rfl|m
    · exact ⟨_,h⟩
    exact ih m

variable (w : History.Guarded τ S V T H L ss us view l r own)
include w

theorem forward_safe (m : z ∈ ss) : Avoids τ view.old z := by
  obtain ⟨row,h⟩ := paired w.pair.ordinary m
  have off := Finset.disjoint_left.mp w.facts.oldDis.symm
    (upperVertices_subset _ w.facts.valid.old_vertex)
  refine ⟨fun e => off (e ▸ PhysMergerStep.matched_vertex h.low),
    fun e => off (e ▸ PhysMergerStep.matched_vertex h.high),?_⟩
  rw [h.points]
  exact fun hit => off (upperVertices_subset _ (mem_upperChain.mp (List.mem_filter.mp hit).1))

theorem reverse_safe (m : z ∈ us) (bw : Reflects τ V S L us c)
    (width : c.lo z < c.hi z) (away : c.hi z ≤ w.faces.p.point.1 ∨ w.faces.q.point.1 ≤ c.lo z) :
    Avoids τ view.old z := by
  obtain ⟨row,h⟩ := paired w.pair.opposite m
  obtain ⟨lo,hi⟩ := bw z m _ _ h.low h.high
  refine ⟨fun eq => ?_,fun eq => ?_,?_⟩
  · obtain ⟨left,right⟩ := low_contact w h.low eq
    rw [←lo] at left right
    exact away.elim (fun le => width.not_ge (le.trans left)) right.not_ge
  · obtain ⟨left,right⟩ := high_contact w h.high eq
    rw [←hi] at left right
    exact away.elim left.not_ge (fun le => width.not_ge (right.trans le))
  rw [h.points]
  intro hit
  have pos := of_decide_eq_true (List.mem_filter.mp hit).2
  rw [lo,hi] at away
  exact away.elim (fun le => w.faces.left.not_ge (pos.2.trans le))
    (fun le => w.faces.right.not_ge (le.trans pos.1))

end DCH.Unified.Merger.SpineCore
