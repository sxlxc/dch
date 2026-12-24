module

public import DCH.Merger.LocalEquality
public import DCH.Merger.SpliceBypass
import Mathlib.Tactic

/-! The concrete replacement in the merger agrees with the old polygonal
roof strictly before its predecessor and strictly after its successor.
The same local equality holds for any fixed clipping lines, including on
the two vertical end rays. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay
open scoped Classical Topology

theorem Inputs.Legal.side_canonical {I : Inputs} (valid : I.Legal) (d : Bool) :
    I.side d = UpperChain (I.side d).toFinset := by cases d <;> first | exact valid.1 | exact valid.2

theorem BaseChain.of_canonical {xs : List Point} (h : xs = UpperChain xs.toFinset) : BaseChain xs.toFinset xs :=
  ⟨h ▸ upperChain_increasing _,fun p => (Iff.of_eq (congrArg (fun L => p ∈ L) h)).trans mem_upperChain,by simp⟩

theorem BaseChain.canonical {T : Finset Point} {xs : List Point} (h : BaseChain T xs) :
    xs = UpperChain T := by
  have nd {L : List Point} (s : L.Pairwise (fun p q => p.1 < q.1)) : L.Nodup :=
    s.imp fun lt eq => lt.ne (congrArg Prod.fst eq)
  exact ((List.perm_ext_iff_of_nodup (nd h.increasing) (nd (upperChain_increasing T))).mpr
    (fun p => (h.vertices p).trans mem_upperChain.symm)).eq_of_pairwise
    (fun _ _ _ _ h₁ h₂ => (h₁.asymm h₂).elim) h.increasing (upperChain_increasing T)

theorem splice_at (p : Point) (fresh pre post : List Point) (absent : p ∉ pre) :
    splice p fresh (pre++p::post) = pre++fresh++post := by
  induction pre with
  | nil => simp [splice]
  | cons q pre ih =>
    have ne : q ≠ p := fun eq => absent (eq ▸ List.mem_cons_self)
    simp [splice,ne,ih (fun h => absent (.tail _ h))]

private theorem split_last (A : List Point) : A.dropLast ++ A.getLast?.toList = A := by
  by_cases h : A = []
  · simp [h]
  · rw [List.getLast?_eq_some_getLast h]
    exact List.dropLast_concat_getLast h

private theorem split_first (A : List Point) : A.head?.toList ++ A.tail = A := by cases A <;> rfl

/-- The predecessor/successor view used by the repair is obtained for
every legal public replacement that removes its designated coordinate. -/
theorem LegalReplace.splice_view {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (old : I.Legal) (rep : LegalReplace I d p L) (removed : p ∉ L) :
    ∃ v : SpliceView, v.Valid (I.side d).toFinset ((I.replace d p L).side d).toFinset ∧
      v.oldList = I.side d ∧ v.newList = (I.replace d p L).side d ∧ v.old = p ∧ v.fresh = L := by
  obtain ⟨pre,post,eq⟩ := List.append_of_mem rep.present
  have increasing := (BaseChain.of_canonical (old.side_canonical d)).increasing
  rw [eq] at increasing
  have absent : p ∉ pre := fun mem => ((List.pairwise_append.mp increasing).2.2 p mem p List.mem_cons_self).false
  have newEq : (I.replace d p L).side d = pre++L++post := by
    have raw : (I.replace d p L).side d = splice p L (I.side d) := by cases d <;> rfl
    rw [raw,eq,splice_at _ _ _ _ absent]
  let v : SpliceView := ⟨pre.dropLast,pre.getLast?,p,L,post.head?,post.tail⟩
  have oldEq : v.oldList = I.side d := by
    rw [eq]
    cases post <;> simp [v,SpliceView.oldList,split_last]
  have afterEq : v.newList = (I.replace d p L).side d := by
    rw [newEq]
    simp only [v,SpliceView.newList,split_last,List.append_assoc,split_first]
  have nc := (BaseChain.of_canonical (rep.result.side_canonical d)).increasing
  rw [newEq] at nc
  have fresh (q : Point) (hq : q ∈ L) : q ∉ (I.side d).toFinset := by
    simp only [eq,List.mem_toFinset,List.mem_append,List.mem_cons]
    obtain ⟨prior,_,last⟩ := List.pairwise_append.mp nc
    have mid := (List.pairwise_append.mp prior).2.2
    exact fun h => h.elim (fun h => (mid q h q hq).false) (fun h => h.elim (fun same => removed (same ▸ hq))
      (fun h => (last q (List.mem_append_right _ hq) q h).false))
  refine ⟨v,⟨by rw [oldEq]; exact BaseChain.of_canonical (old.side_canonical d),
      by rw [afterEq]; exact BaseChain.of_canonical (rep.result.side_canonical d),?_,?_,fresh⟩,oldEq,afterEq,rfl,rfl⟩
  · intro h
    change pre.getLast? = none at h
    simp [v,List.getLast?_eq_none_iff.mp h]
  · intro h
    change post.head? = none at h
    simp [v,List.head?_eq_none_iff.mp h]

/-- A finite roof can be read from any incident edge at the given column. -/
theorem closure_iff_below_graph {T : Finset Point} (p : Point) :
    p ∈ upperClosure T ↔ ∃ y ≥ p.2, Graph (edges (UpperChain T)) (p.1,y) := by
  rw [closure_iff_roof]
  simp only [graph_roof (upperChain_increasing T)]
  grind

theorem graph_before_anchor (pre post : List Point) (a p : Point)
    (sorted : (a::post).Pairwise (fun p q => p.1 < q.1)) (left : p.1 < a.1) :
    Graph (edges (pre++a::post)) p ↔ Graph (edgeRun pre a) p := by
  rw [edges_append]
  constructor
  · rintro ⟨e,he,on⟩
    rcases List.mem_append.mp he with first | second
    · exact ⟨e,first,on⟩
    · have lm := (edge_shape sorted second).1
      have bound : a.1 ≤ e.l.1 := by
        rcases List.mem_cons.mp lm with eq | h
        · exact (congrArg Prod.fst eq.symm).le
        · exact ((List.pairwise_cons.mp sorted).1 _ h).le
      exact (left.not_ge (bound.trans on.1.1)).elim
  · rintro ⟨e,he,on⟩
    exact ⟨e,List.mem_append_left _ he,on⟩

theorem graph_after_anchor (pre post : List Point) (a p : Point)
    (ordered : ∀ q ∈ pre, q.1 ≤ a.1) (right : a.1 < p.1) :
    Graph (edges (pre++a::post)) p ↔ Graph (edges (a::post)) p := by
  rw [edges_append]
  constructor
  · rintro ⟨e,he,on⟩
    rcases List.mem_append.mp he with first | second
    · have rm := (edgeRun_endpoints first).2
      have bound : e.r.1 ≤ a.1 := by
        rcases List.mem_append.mp rm with mem | eq
        · exact ordered e.r mem
        · exact (congrArg Prod.fst (List.mem_singleton.mp eq)).le
      exact (right.not_ge (on.1.2.trans bound)).elim
    · exact ⟨e,second,on⟩
  · rintro ⟨e,he,on⟩
    exact ⟨e,List.mem_append_right _ he,on⟩

namespace SpliceView

def Outside (v : SpliceView) (x : ℝ) : Prop :=
  (∃ l ∈ v.leftEnd, x < l.1) ∨ (∃ r ∈ v.rightEnd, r.1 < x)

theorem outside_open (v : SpliceView) : IsOpen {p : Point | v.Outside p.1} := by
  change IsOpen ({p : Point | ∃ l ∈ v.leftEnd, p.1 < l.1} ∪ {p : Point | ∃ r ∈ v.rightEnd, r.1 < p.1})
  apply IsOpen.union
  · cases hl : v.leftEnd with
    | none => simp
    | some l => simpa using (isOpen_lt (continuous_fst : Continuous (Prod.fst : Point → ℝ)) (continuous_const (y:=l.1)))
  · cases hr : v.rightEnd with
    | none => simp
    | some r => simpa using (isOpen_lt (continuous_const (y:=r.1)) (continuous_fst : Continuous (Prod.fst : Point → ℝ)))

theorem Valid.outside_graph {S T : Finset Point} {v : SpliceView} (h : v.Valid S T) {p : Point}
    (outside : v.Outside p.1) : Graph (edges (UpperChain S)) p ↔ Graph (edges (UpperChain T)) p := by
  rw [←h.before.canonical,←h.after.canonical]
  rcases outside with ⟨l,hl,lt⟩ | ⟨r,hr,lt⟩
  · have le : v.leftEnd = some l := hl
    have oldEq : v.oldList = v.prefixPart++l::(v.old::(v.rightEnd.toList++v.suffixPart)) := by simp [oldList,le]
    have newEq : v.newList = v.prefixPart++l::(v.fresh++v.rightEnd.toList++v.suffixPart) := by simp [newList,le]
    have os := h.before.increasing
    have ns := h.after.increasing
    rw [oldEq] at os ⊢
    rw [newEq] at ns ⊢
    rw [graph_before_anchor _ _ _ _ (List.pairwise_append.mp os).2.1 lt,
      graph_before_anchor _ _ _ _ (List.pairwise_append.mp ns).2.1 lt]
  · have re : v.rightEnd = some r := hr
    have oldEq : v.oldList = (v.prefixPart++v.leftEnd.toList++[v.old])++r::v.suffixPart := by simp [oldList,re]
    have newEq : v.newList = (v.prefixPart++v.leftEnd.toList++v.fresh)++r::v.suffixPart := by simp [newList,re]
    have os := h.before.increasing
    have ns := h.after.increasing
    rw [oldEq] at os ⊢
    rw [newEq] at ns ⊢
    rw [graph_after_anchor _ _ _ _ (fun q hq => ((List.pairwise_append.mp os).2.2 q hq r List.mem_cons_self).le) lt,
      graph_after_anchor _ _ _ _ (fun q hq => ((List.pairwise_append.mp ns).2.2 q hq r List.mem_cons_self).le) lt]

theorem Valid.outside_closure {S T : Finset Point} {v : SpliceView} (h : v.Valid S T) {p : Point}
    (outside : v.Outside p.1) : p ∈ upperClosure S ↔ p ∈ upperClosure T := by
  simp only [closure_iff_below_graph p]
  exact exists_congr fun y => and_congr_right fun _ => h.outside_graph (p:=(p.1,y)) outside

/-- Interior, boundary and membership for the geometrically re-clipped hull
are unchanged away from the two incident edges, for every set of old cuts. -/
theorem Valid.outside_clipped {S T : Finset Point} {v : SpliceView} (h : v.Valid S T)
    (K : Finset Shortcut) {p : Point} (outside : v.Outside p.1) :
    let A := clippedRegion (upperClosure S) K
    let B := clippedRegion (upperClosure T) K
    (p ∈ A ↔ p ∈ B) ∧ (p ∈ interior A ↔ p ∈ interior B) ∧ (p ∈ frontier A ↔ p ∈ frontier B) := by
  let A := clippedRegion (upperClosure S) K
  let B := clippedRegion (upperClosure T) K
  have mem {q : Point} (ho : v.Outside q.1) : q ∈ A ↔ q ∈ B := by
    simp only [A,B,mem_clippedRegion,h.outside_closure ho]
  have localEq : A =ᶠ[𝓝 p] B := by
    filter_upwards [v.outside_open.mem_nhds outside] with q hq using propext (mem hq)
  have inter := localEq.mem_interior_iff
  have closed (U : Finset Point) : IsClosed (clippedRegion (upperClosure U) K) := (isClosed_upperClosure U).inter
    (isClosed_iInter fun s => isClosed_iInter fun _ => s.halfplane_closed)
  refine ⟨mem outside,inter,?_⟩
  change p ∈ frontier A ↔ p ∈ frontier B
  rw [frontier,frontier,show closure A = A from (closed S).closure_eq,show closure B = B from (closed T).closure_eq]
  exact and_congr (mem outside) (not_congr inter)

end SpliceView
end DCH.Merger
