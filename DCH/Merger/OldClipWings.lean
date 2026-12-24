module

public import DCH.Merger.AppliedClipCursor
public import DCH.Merger.MarkerScan
import Mathlib.Tactic

/-! Extract the two persistent exterior cursors from the old clipped
finger. The discarded interval of the old chain spans only the edited
vertex and its two old neighbors. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.ApplyShortcuts
open Set Overlay SpliceView
open scoped Classical

def cutWings (before after : List Point) (lo hi : ℝ) : ClipFinger :=
  let l := MarkerGap.readWhile (fun p : Point => decide (lo≤p.1)) before
  let r := MarkerGap.readWhile (fun p : Point => decide (p.1≤hi)) after
  ⟨l.rest,r.rest,l.visits+r.visits⟩

theorem cutWings_spec {D : Finset Point} {pivot lo hi : ℝ}
    (c : Reestablish.Cursor (UpperChain D) pivot) (mid : pivot∈Icc lo hi) :
    let cut := cutWings c.before c.after lo hi
    (∃w : Wings D lo hi,w.left=cut.before ∧ w.right=cut.after) ∧
      cut.work=(centerPart (UpperChain D) lo hi).length+2 := by
  let f (p : Point) := decide (lo≤p.1)
  let g (p : Point) := decide (p.1≤hi)
  let l := MarkerGap.readWhile f c.before
  let r := MarkerGap.readWhile g c.after
  have o := upperChain_increasing D
  rw [c.repr] at o
  obtain ⟨pre,post,_⟩ := List.pairwise_append.mp o
  have ls := MarkerGap.readWhile_spec f c.before (List.pairwise_reverse.mp pre) (by simp [f];grind)
  have rs := MarkerGap.readWhile_spec g c.after post (by simp [g];grind)
  have left : l.rest.reverse=leftPart (UpperChain D) lo := by
    rw [leftPart,c.repr,List.filter_append]
    have empty : c.after.filter (fun p => decide (p.1<lo))=[] := List.filter_eq_nil_iff.mpr
      (fun p m => by simp;exact mid.1.trans (c.upper _ m).le)
    rw [empty,List.append_nil,List.filter_reverse]
    apply congrArg List.reverse
    exact ls.2.trans (List.filter_congr (fun p _ => by by_cases ok : lo≤p.1 <;> simp_all [f]))
  have right : r.rest=rightPart (UpperChain D) hi := by
    rw [rightPart,c.repr,List.filter_append]
    have empty : c.before.reverse.filter (fun p => decide (hi<p.1))=[] := List.filter_eq_nil_iff.mpr
      (fun p m => by simp;exact (c.lower _ (List.mem_reverse.mp m)).trans mid.2)
    rw [empty,List.nil_append]
    exact rs.2.trans (List.filter_congr (fun p _ => by by_cases ok : p.1≤hi <;> simp_all [g]))
  have cent : centerPart (UpperChain D) lo hi=l.taken.reverse++r.taken := by
    rw [centerPart,c.repr,List.filter_append,List.filter_reverse]
    congr 1
    · apply congrArg List.reverse
      exact (List.filter_congr (fun p m => by simp [f,(c.lower _ m).trans mid.2])).trans ls.1.symm
    · exact (List.filter_congr (fun p m => by simp [g,mid.1.trans (c.upper _ m).le])).trans rs.1.symm
  refine ⟨⟨⟨_,_,left,right⟩,rfl,rfl⟩,?_⟩
  have lc : l.visits=l.taken.length+1 := (MarkerGap.readWhile_cost f c.before).2
  have rc : r.visits=r.taken.length+1 := (MarkerGap.readWhile_cost g c.after).2
  change l.visits+r.visits=_
  rw [lc,rc,cent,List.length_append,List.length_reverse];omega

theorem old_center_size {S V H} (c : Cursor) (rep : Rep S V H c.chain)
    (l r : Point) (left : l∈(c.left.toList++[c.center]++c.right.toList).map MarkedVertex.p)
    (right : r∈(c.left.toList++[c.center]++c.right.toList).map MarkedVertex.p) :
    (centerPart (UpperChain (discretize V H)) l.1 r.1).length≤18 := by
  let W := c.left.toList++[c.center]++c.right.toList
  let P := W.map MarkedVertex.p
  let T := P.toFinset
  have split : UpperChain V=c.before.map MarkedVertex.p++P++c.after.map MarkedVertex.p := by
    simp [←rep.points,Cursor.chain,P,W,List.append_assoc]
  have sub : (T : Set Point)⊆V := fun p m => upperVertices_subset _ (mem_upperChain.mp
    (split ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_toFinset.mp m))))
  have owners (v : MarkedVertex) (m : v∈W) : v.Valid H :=
    rep.owners v (by simpa [Cursor.chain,W,List.mem_append,List.mem_singleton] using
      (show v∈c.before++W++c.after from List.mem_append_left _ (List.mem_append_right _ m)))
  have sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)) :=
    fun _ hk _ hj ne => (rep.separate hk hj ne).mono (fun _ h => upperClosure_mono sub h) (fun _ h => upperClosure_mono sub h)
  have hull := materialized_chain (window_canonical split).symm owners sep
  have hits : (centerPart (UpperChain (discretize V H)) l.1 r.1)⊆(Scan.build (allCutSamples W)).1 := by
    intro p m
    obtain ⟨vert,at_⟩ := List.mem_filter.mp m
    have range : p.1∈Icc l.1 r.1 := of_decide_eq_true at_
    have old : p∈ClippedChain V H := by simpa only [ClippedChain,upperVertices,discretize_exact] using mem_upperChain.mp vert
    have h := window_clipped_vertex split H old ⟨⟨l,left,range.1⟩,r,right,range.2⟩
    rw [hull,mem_upperChain];simpa only [ClippedChain,upperVertices,discretize_exact] using h
  have nd := (upperChain_increasing (discretize V H)).imp (fun lt eq => lt.ne (congrArg Prod.fst eq))
  have hit : (centerPart (UpperChain (discretize V H)) l.1 r.1).length≤_ := list_size (nd.filter _) hits
  have size : W.length≤3 := by cases hl : c.left <;> cases hr : c.right <;> simp [W,hl,hr]
  have stack := Scan.visits_le (allCutSamples W)
  have num := samples_length W
  omega

theorem old_center_bound {S V H} (c : Cursor) (L : List Point) (rep : Rep S V H c.chain)
    {l r : Point} (left : (c.view L).leftEnd=some l) (right : (c.view L).rightEnd=some r) :
    (centerPart (UpperChain (discretize V H)) l.1 r.1).length≤18 := by
  change c.left.map MarkedVertex.p=some l at left
  change c.right.map MarkedVertex.p=some r at right
  apply old_center_size c rep l r <;> cases hl : c.left <;> cases hr : c.right <;> simp_all

/-- A missing source guard uses the deleted vertex's column. This also
bounds the number of old clipped vertices inspected at either source end. -/
theorem old_center_ends {S V H} (c : Cursor) (L : List Point) (rep : Rep S V H c.chain) :
    let v := c.view L
    (centerPart (UpperChain (discretize V H)) (v.leftEnd.getD v.old).1 (v.rightEnd.getD v.old).1).length≤18 := by
  apply old_center_size c rep <;> cases l : c.left <;> cases r : c.right <;> simp [Cursor.view,l,r]

/-- The caller supplies one old finger. Both the retained exterior
pointers and the new pivot finger are computed by bounded local passes. -/
def applyAt (c : Cursor) (L before after : List Point) (lo hi : ℝ) : ClipFinger :=
  let prior := cutWings before after lo hi
  let out := renew prior.before (apply c L).roof prior.after c.center.p.1
  {out with work := prior.work+out.work}

theorem applyAt_correct {S V U H} (c : Cursor) (L : List Point) (rep : Rep S V H c.chain)
    (edit : (c.view L).Valid V U) (shrinks : upperClosure U⊆upperClosure V) {l r : Point}
    (left : (c.view L).leftEnd=some l) (right : (c.view L).rightEnd=some r)
    (prior : Reestablish.Cursor (UpperChain (discretize V H)) c.center.p.1) :
    let out := applyAt c L prior.before prior.after l.1 r.1
    (∃cur : Reestablish.Cursor (UpperChain (discretize U H)) c.center.p.1,
      cur.before=out.before ∧ cur.after=out.after) ∧ out.work≤78*(L.length+2)+52 := by
  have mid : c.center.p.1∈Icc l.1 r.1 :=
    ⟨(edit.old_left_link left).2.2.1.le,(edit.old_right_link right).2.2.1.le⟩
  obtain ⟨⟨w,hl,hr⟩,pre⟩ := cutWings_spec prior mid
  have small := old_center_bound c L rep left right
  obtain ⟨⟨cur,cl,cr⟩,cost⟩ := apply_cursor c L rep edit shrinks left right w
  rw [hl,hr] at cl cr cost
  refine ⟨⟨cur,cl,cr⟩,?_⟩
  change (cutWings prior.before prior.after l.1 r.1).work+_≤_
  omega

end DCH.Merger.ApplyShortcuts
