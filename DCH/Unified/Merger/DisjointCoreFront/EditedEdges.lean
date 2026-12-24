module
public import DCH.Unified.Merger.DisjointCoreFront.DamageBound
public import DCH.Unified.Merger.DisjointCoreFront.Exposed
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.DisjointCoreFront
open PointerMachine HeapFrame DCH.Merger DisjointCore PerturbCmp
open TieBookWrapper (Heap Padded)
open scoped Classical

variable {x : Data} {I J : Inputs} {b : Bool} {a : Anchors} {lo hi : Loc} {t : Params}

theorem eval_simple (pad : Padded I J) (c : Certificate t J x) :
    (x.all.map (Loc.eval t)).Nodup := by
  have nd (d : Bool) : (J.side d).Nodup := by
    rw [pad.legal.side_canonical]
    exact (upperChain_increasing _).imp (fun h e => h.ne (congrArg Prod.fst e))
  rw [Data.all,List.map_append,(c.directions false).source,(c.directions true).source]
  refine List.nodup_append.mpr ⟨nd _,nd _,?_⟩
  intro p hp q hq e
  subst q
  exact Finset.disjoint_left.mp pad.apart (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hq)

theorem edited_edges (legal : J.Legal) (c : Certificate t J x) (n : Neighbors x b a lo hi) :
    let U := upperVertices (J.side b).toFinset
    Adjacent U (lo.eval t) (a.pivot.eval t) ∧ Adjacent U (a.pivot.eval t) (hi.eval t) := by
  obtain ⟨pre,post,eq⟩ := n.span
  have lane := (c.directions b).source.trans (legal.side_canonical b)
  rw [eq,List.map_append,List.map_cons,List.map_cons,List.map_cons] at lane
  let xs := pre.map (Loc.eval t)
  let ys := post.map (Loc.eval t)
  have first : UpperChain (J.side b).toFinset =
      (xs ++ [lo.eval t]) ++ a.pivot.eval t :: hi.eval t :: ys := by
    simp only [← lane,xs,ys,List.append_assoc,List.cons_append,List.nil_append]
  have second : UpperChain (J.side b).toFinset =
      ((xs ++ [lo.eval t]) ++ [a.pivot.eval t]) ++ hi.eval t :: ys := by
    simp only [first,List.append_assoc,List.cons_append,List.nil_append]
  have l := Publish.previous_of_cut first
  have r := Publish.previous_of_cut second
  rw [List.getLast?_concat] at l r
  exact ⟨l,r⟩

variable {S T : Finset Point} {G : Finset Shortcut} {u v w : Point}

theorem edge_in_edit (left : Adjacent (upperVertices S) u v)
    (right : Adjacent (upperVertices S) v w) (e : EdgeEquality S T G) :
    e.point.1 ∈ Set.Ioo u.1 w.1 ↔ (e.l,e.r) = (u,v) ∨ (e.l,e.r) = (v,w) := by
  constructor
  · intro span
    rcases lt_or_gt_of_ne (e.no_vertex left.2.1) with lt|gt
    · right;by_contra ne
      rcases edges_ordered upperVertex_x_injective e.edge right ne with l|r
      · exact lt.not_ge (e.column.2.le.trans l)
      exact span.2.not_ge (r.trans e.column.1.le)
    left;by_contra ne
    rcases edges_ordered upperVertex_x_injective e.edge left ne with l|r
    · exact span.1.not_ge (e.column.2.le.trans l)
    exact gt.not_ge (r.trans e.column.1.le)
  rintro (p|p)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
    exact ⟨e.column.1,e.column.2.trans right.2.2.1⟩
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj p
  exact ⟨left.2.2.1.trans e.column.1,e.column.2⟩

end DCH.Unified.Merger.DisjointCoreFront
