module
public import DCH.Unified.Merger.PhysMergerFinal.InnerRows
import Mathlib.Tactic

/-! Reconstruct the old equality as a query for the column comparison.
Only evaluations matter for the query, so a copy of a retired cache
can replace its original address. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.PhysMergerFinal.Start
open PointerMachine HeapFrame DCH.Merger
open DisjointCore DisjointCoreFront DisjointCoreWindow DisjointCoreTwoPhase
open TieBookWrapper (Heap Row Name Split volume)
open PerturbCmp PhysMergerStep Overlay Filter ColumnRay MergerBands TwoPhaseEngine
open DCH.JoinDelete.Physical (Directory)
open scoped Classical

variable {S V : Finset Point} {H : Finset Shortcut} {τ : Params}
  {l r c d : Loc}

theorem inner_intersection (gp : GeneralPosition (S ∪ V : Finset Point)) (dis : Disjoint S V)
    (e : EdgeEquality S V H) (left : l.eval τ = e.l) (right : r.eval τ = e.r)
    (outer : Adjacent (upperVertices V) (c.eval τ) (d.eval τ))
    (pt : e.point ∈ segment ℝ (c.eval τ) (d.eval τ)) :
    Exact.Intersection ⟨l,r,c,d⟩ τ e.point := by
  apply Exact.intersection _ pt
  · change (homMeet (l.eval τ) (r.eval τ) (c.eval τ) (d.eval τ)).2.2 ≠ 0
    rw [left,right]
    exact (SpineCore.Init.Compare.equality_x gp dis e outer pt).1
  change e.point ∈ segment ℝ (l.eval τ) (r.eval τ)
  rw [left,right]
  exact e.along

theorem intersection_congr {p : Point} {l' r' c' d' : Loc}
    (old : Exact.Intersection ⟨l,r,c,d⟩ τ p)
    (left : l'.eval τ = l.eval τ) (right : r'.eval τ = r.eval τ)
    (west : c'.eval τ = c.eval τ) (east : d'.eval τ = d.eval τ) :
    Exact.Intersection ⟨l',r',c',d'⟩ τ p := by
  simpa only [Exact.Intersection,Exact.meet,left,right,east,west] using old

structure CrossingRows (x data : Data) (side : Bool) (heap : Heap) (z : SiteData)
    (high : Bool) (l r : Loc) (line : Line) : Prop where
  pair : ∃ pre post, data.lane (!side) = pre ++ l :: r :: post
  vertex : (if high then z.hi else z.lo).vertex = if high then l else r
  kind : (if high then z.hi else z.lo).kind = .equality
  ref : (if high then z.hi else z.lo).line = some line
  sourceA : line.a ∈ x.lane side
  sourceB : line.b ∈ x.lane side
  left : Access.Cache heap l
  right : Access.Cache heap r
  next : ∃ row, heap.lookup l.addr = some row ∧ row 1 = .ptr r.addr ∧ row 2 = .ptr l.cache
  prev : ∃ row, heap.lookup r.addr = some row ∧ row 3 = .ptr l.addr ∧ row 2 = .ptr r.cache
  site : ∃ row, heap.lookup z.addr = some row ∧
    row (if high then 3 else 2) = .ptr (if high then z.hi else z.lo).addr
  bound : ∃ stop, heap.lookup (if high then z.hi else z.lo).addr =
    some (boundRow (if high then z.hi else z.lo) stop)
  edge : heap.lookup line.addr = some (lineRow line)

variable {root : ℕ} {I J : Inputs} {K G : Finset Point} {u : Name} {b flip : Bool}
  {p : Point} {xs : List Point} {h f : Heap} {s out : Memory} {t : CursorMem}
  {w : Work root I J K G u b flip p xs h f s out} (a : Enclosed w t) {z : SiteData}

include a

theorem Enclosed.crossing :
    ∀ᶠ τ in levels,
      let S := ((painted τ J G).side (!b)).toFinset
      let V := ((painted τ I K).side b).toFinset
      let H := w.x.family τ b
      ∀ z ∈ stream false w.hist, ∀ (high : Bool) (e : EdgeEquality S V H),
        let d := if high then z.hi else z.lo
        d.matches τ high (.equality e) →
        ∃ l r line, CrossingRows w.x w.data b t.heap z high l r line ∧
          Exact.Intersection ⟨l,r,line.a,line.b⟩ τ e.point := by
  filter_upwards [w.ordered,a.inner_edge,w.outer_edge] with τ ready inner outer
  obtain ⟨input,_⟩ := ready
  intro S V H z mem high e d match_
  obtain ⟨l,r,pair,vertex,left,right,lc,rc,lo,hi⟩ := inner z mem high e match_
  obtain ⟨line,m,ma,mb,adj,pt⟩ := outer z mem high e match_
  have stored := a.stationary mem
  refine ⟨l,r,line,⟨pair,vertex,match_.1,m,ma,mb,lc,rc,lo,hi,?_,?_,?_⟩,
    inner_intersection input.fr.oldGP input.fr.oldDis e left right adj pt⟩
  · obtain ⟨_,_,_,rd,_⟩ := stored.header
    exact ⟨_,rd,by cases high <;> rfl⟩
  · obtain ⟨_,_,one,two⟩ := a.bound_rows mem
    cases high
    · exact ⟨_,one⟩
    exact ⟨_,two⟩
  apply stored.lines
  cases high
  · exact .inl m
  exact .inr m

end DCH.Unified.Merger.PhysMergerFinal.Start
