module
public import DCH.Unified.Merger.TwoPhaseEngine.CursorSteps
public import DCH.Unified.Merger.TwoPhaseEngine.Wings
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.TwoPhaseEngine
open PointerMachine HeapFrame DCH.Merger DisjointCore DisjointCoreFront DisjointCoreWindow
open TieBookWrapper (Heap Row Name Split)
open PerturbCmp Overlay Filter PhysMergerStep DisjointCoreTwoPhase ColumnRay Historical CutList
open scoped Classical

namespace Cursor

variable {v w : Point} {T : Finset Point} {H : Finset Shortcut} {goal : ℝ}

theorem Marked.west (m : Marked false T H 17 v w) (limit : WingLimit T H goal v.1)
    (range : InnerSpan (UpperChain T) goal) : w.1 < goal := by
  rcases m.2 with last|⟨xs,len,ord,more⟩
  · obtain ⟨a,mem,lt⟩ := range.1
    exact lt_of_le_of_lt (neg_le_neg_iff.mp (last _ mem)) lt
  by_contra! bad
  have inc : xs.reverse.Pairwise (fun a b => a.1 < b.1) :=
    List.pairwise_reverse.mpr (ord.imp fun h => neg_lt_neg_iff.mp h)
  have bound := limit _ inc (by
    intro z mz
    obtain ⟨mem,lo,hi⟩ := more _ (List.mem_reverse.mp mz)
    exact ⟨mem,bad.trans (neg_le_neg_iff.mp hi),(neg_lt_neg_iff.mp lo).le⟩)
  rw [List.length_reverse,len] at bound
  contradiction

theorem Marked.east (m : Marked true T H 17 v w) (limit : WingLimit T H v.1 goal)
    (range : InnerSpan (UpperChain T) goal) : goal < w.1 := by
  rcases m.2 with last|⟨xs,len,ord,more⟩
  · obtain ⟨a,mem,lt⟩ := range.2
    exact lt_of_lt_of_le lt (last _ mem)
  by_contra! bad
  have bound := limit xs ord (by
    intro z mz
    obtain ⟨mem,lo,hi⟩ := more _ mz
    exact ⟨mem,lo.le,hi.trans bad⟩)
  rw [len] at bound
  contradiction

end Cursor

variable {r : ℕ} {I J : Inputs} {K G : Finset Point} {u u' : Name}
  {b flip : Bool} {p : Point} {xs : List Point} {h f owned ext : Heap}
  {s t : SpineFront.FrontMem} {a : Anchors} {x data : Data} {lo hi : Loc}
  {rows : List (Bool × SiteData)} {l right : List ℕ} {vs : List Loc}
  (post : SpineFront.PostFront r I J K G u u' b flip p xs h f s t owned ext x data
    a lo hi rows l right vs)

include post

/-- Each step either stops at the end of the lane or passes a distinct
vertex of the current clipped chain. At most sixteen such vertices lie
in each closed wing, so seventeen steps suffice for strict containment. -/
theorem front_guard_walks_strict :
    ∃ west east, Cursor.Walk ext false 17 lo west ∧ Cursor.Walk ext true 17 hi east ∧
      west ∈ data.lane b ∧ east ∈ data.lane b ∧
      ∀ᶠ τ in levels, ∀ e : Slab τ (frontSource post),
        (west.eval τ).1 < e.w.faces.p.point.1 ∧ e.w.faces.q.point.1 < (east.eval τ).1 := by
  have lane : Cursor.Physical data ext b := ⟨post.lanes b,post.pins,post.targets b⟩
  obtain ⟨_,_,_,span⟩ := post.model.span
  obtain ⟨_,_,slab⟩ := post.slab
  have kept (v : Loc) (m : v ∈ data.lane b) (pin : v ∈ [lo,a.pivot,hi]) :
      ¬scalarTag ext v.addr := by
    obtain ⟨_,_,index⟩ := post.live b v m
    obtain ⟨row,lk,_,mark⟩ := index.loc
    rintro ⟨_,read,deep⟩
    cases Option.some.inj (lk.symm.trans read)
    rw [mark.resolve_right (fun bad => slab.decoded _ pin bad.2.2.2)] at deep
    cases e : v.shortcut <;> simp [e,DCH.Unified.JoinDelete.optPtr] at deep
  obtain ⟨west,mw,lw,marksL⟩ := lane.walk false 17 (v:=lo) (by simp [span]) (kept _ (by simp [span]) (by simp))
  obtain ⟨east,me,rw',marksR⟩ := lane.walk true 17 (v:=hi) (by simp [span]) (kept _ (by simp [span]) (by simp))
  refine ⟨west,east,lw,rw',mw,me,?_⟩
  filter_upwards [marksL,marksR,post.model.exact] with τ left right current
  intro e
  obtain ⟨geo,_,owners⟩ := current b
  have model : Cursor.Model data b τ ((painted τ J G).side b).toFinset (x.family τ b) :=
    ⟨e.chains b,owners,geo.apart,geo.region⟩
  obtain ⟨west',east'⟩ := closed_wing_bounds e.fr
  have width := e.w.faces.left.trans e.w.faces.right
  exact ⟨(left model).west west' (e.fr.domain _ ⟨le_rfl,width.le⟩).2,
    (right model).east east' (e.fr.domain _ ⟨width.le,le_rfl⟩).2⟩

theorem front_guard_walks :
    ∃ west east, Cursor.Walk ext false 17 lo west ∧ Cursor.Walk ext true 17 hi east ∧
      west ∈ data.lane b ∧ east ∈ data.lane b ∧
      ∀ᶠ τ in levels, ∀ e : Slab τ (frontSource post),
        (west.eval τ).1 ≤ e.w.faces.p.point.1 ∧ e.w.faces.q.point.1 ≤ (east.eval τ).1 := by
  obtain ⟨west,east,wl,wr,mw,me,bounds⟩ := front_guard_walks_strict post
  refine ⟨west,east,wl,wr,mw,me,?_⟩
  filter_upwards [bounds] with τ ends
  exact fun e => ⟨(ends e).1.le,(ends e).2.le⟩

end DCH.Unified.Merger.TwoPhaseEngine
