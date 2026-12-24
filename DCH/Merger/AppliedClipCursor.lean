module

public import DCH.Merger.AppliedClipStitch
import Mathlib.Tactic

/-! Renew the clipped-chain finger at the old edit column. The nearest
retained vertex from each wing participates in the strict scan. The
remaining wing tails are reused directly. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.ApplyShortcuts
open Set Overlay SpliceView
open scoped Classical

structure ClipFinger where
  before : List Point
  after : List Point
  work : ℕ

def renew (left core right : List Point) (pivot : ℝ) : ClipFinger :=
  let samples := left.head?.toList++core++right.head?.toList
  let result := Scan.build samples
  let low := result.1.filter fun p => decide (p.1≤pivot)
  let high := result.1.filter fun p => decide (pivot<p.1)
  ⟨low.reverse++left.tail,high++right.tail,result.2+6*result.1.length+core.length+8⟩

theorem renew_work (left core right : List Point) (pivot : ℝ) :
    (renew left core right pivot).work≤13*core.length+32 := by
  let xs := left.head?.toList++core++right.head?.toList
  have size : xs.length≤core.length+2 := by
    cases left <;> cases right <;> simp [xs]
  have cost := Scan.visits_le xs
  change (Scan.build xs).2+6*(Scan.build xs).1.length+core.length+8≤_
  omega

theorem renew_correct {D lo hi} (w : Wings D lo hi) {pivot : ℝ} (mid : pivot∈Icc lo hi) (core : List Point)
    (asc : core.Pairwise (fun x y => x.1<y.1)) (width : ∀p∈core,p.1∈Icc lo hi) (sound : ∀p∈core,p∈upperClosure D)
    (covers : ∀p∈UpperChain D,p.1∈Icc lo hi → p∈core) :
    let out := renew w.left core w.right pivot
    ∃cur : Reestablish.Cursor (UpperChain D) pivot,cur.before=out.before ∧ cur.after=out.after := by
  let L := (Scan.build (w.samples core)).1
  let A := L.filter (fun p => decide (p.1≤pivot))
  let B := L.filter (fun p => decide (pivot<p.1))
  have shape : UpperChain D=w.left.tail.reverse++L++w.right.tail := by
    have lparts : w.left.tail.reverse++w.left.head?.toList=w.left.reverse := by cases w.left <;> simp
    have rparts : w.right.head?.toList++w.right.tail=w.right := by cases w.right <;> simp
    rw [show L=_ from w.stitch (mid.1.trans mid.2) core asc width sound covers]
    rw [List.append_assoc, List.append_assoc, List.append_assoc, rparts, ←List.append_assoc w.left.tail.reverse, lparts, w.before,w.after_]
    simpa only [List.append_assoc] using column_partition _ (upperChain_increasing D) (mid.1.trans mid.2)
  have order := upperChain_increasing D
  rw [shape] at order
  have o := (List.pairwise_append.mp (List.pairwise_append.mp order).1).2.1
  have split : L=A++B := by
    apply sorted_eq o (List.pairwise_append.mpr ⟨o.filter _,o.filter _,?_⟩)
    · intro p;simp;grind
    · intro a am b bm
      exact (of_decide_eq_true (List.mem_filter.mp am).2 : a.1≤pivot).trans_lt (of_decide_eq_true (List.mem_filter.mp bm).2)
  have repr : UpperChain D=(A.reverse++w.left.tail).reverse++(B++w.right.tail) := by
    rw [shape,split];simp [List.append_assoc]
  have before (p : Point) (mem : p∈A.reverse++w.left.tail) : p.1≤pivot := by
    rcases List.mem_append.mp mem with m|m
    · exact of_decide_eq_true (List.mem_filter.mp (List.mem_reverse.mp m)).2
    · have hm : p∈leftPart (UpperChain D) lo := w.before ▸ List.mem_reverse.mpr ((List.tail_sublist _).subset m)
      exact (of_decide_eq_true (List.mem_filter.mp hm).2 : p.1<lo).le.trans mid.1
  have after (p : Point) (mem : p∈B++w.right.tail) : pivot<p.1 := by
    rcases List.mem_append.mp mem with m|m
    · exact of_decide_eq_true (List.mem_filter.mp m).2
    · have hm : p∈rightPart (UpperChain D) hi := w.after_ ▸ (List.tail_sublist _).subset m
      exact mid.2.trans_lt (of_decide_eq_true (List.mem_filter.mp hm).2)
  exact ⟨⟨_,_,repr,before,after⟩,rfl,rfl⟩


/-- Stitch the actual array produced by Apply Shortcuts into the saved
exterior streams, including the old guard columns in the replaced part. -/
theorem apply_cursor_at {S V U H} (c : Cursor) (L : List Point) (rep : Rep S V H c.chain)
    (edit : (c.view L).Valid V U) (shrinks : upperClosure U⊆upperClosure V) {l r : Point}
    (left : (c.view L).leftEnd=some l) (right : (c.view L).rightEnd=some r)
    (w : Wings (discretize V H) l.1 r.1) {x : ℝ} (mid : x∈Icc l.1 r.1) :
    let applied := apply c L
    let result := renew w.left applied.roof w.right x
    (∃cur : Reestablish.Cursor (UpperChain (discretize U H)) x,
      cur.before=result.before ∧ cur.after=result.after) ∧ result.work≤78*(L.length+2)+32 := by
  let v := c.view L
  let a := c.owners L
  let Z := discretize v.patch.toFinset H
  let D := discretize U H
  let core := (apply c L).roof
  have owned := c.correct L rep
  have counts := a.columns owned edit shrinks rep.separate
  have eq : core=UpperChain Z := (a.array_correct owned edit shrinks rep.separate).1
  have src : (v.patch.toFinset : Set Point)⊆U := fun x hx => upperVertices_subset _ (mem_upperChain.mp
    (edit.new_patch ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_toFinset.mp hx))))
  have base (p : Point) (m : p∈core) : p∈clippedRegion (upperClosure v.patch.toFinset) H := by
    rw [eq] at m
    exact discretize_exact v.patch.toFinset H ▸ subset_upperClosure Z (upperVertices_subset _ (mem_upperChain.mp m))
  have bounds (p : Point) (m : p∈v.patch) : p.1∈Icc l.1 r.1 := by
    rcases List.mem_append.mp m with pre|post
    · rcases List.mem_append.mp pre with direct|fresh
      · have e : p=l := by simpa [v,left] using direct
        simpa [e] using mid.1.trans mid.2
      · exact ⟨((edit.fresh_column p fresh).1 l left).le,((edit.fresh_column p fresh).2 r right).le⟩
    · have e : p=r := by simpa [v,right] using post
      simpa [e] using mid.1.trans mid.2
  have width (p : Point) (m : p∈core) : p.1∈Icc l.1 r.1 := by
    have span := (closure_iff_roof.mp (mem_clippedRegion.mp (base p m)).1).1
    rw [window_canonical edit.new_patch] at span
    rcases span with ⟨⟨x,xm,xb⟩,y,ym,yb⟩
    exact ⟨(bounds x xm).1.trans xb,yb.trans (bounds y ym).2⟩
  have sound (p : Point) (m : p∈core) : p∈upperClosure D := by
    obtain ⟨orig,cuts⟩ := mem_clippedRegion.mp (base p m)
    exact (discretize_exact U H).symm ▸ mem_clippedRegion.mpr ⟨upperClosure_mono src orig,cuts⟩
  have transported := w.transport edit left right
  let w' : Wings D l.1 r.1 := ⟨w.left,w.right,transported.1,transported.2⟩
  have len : core.length≤6*(L.length+2) := counts.2
  have cost := renew_work w.left core w.right x
  exact ⟨renew_correct w' mid core (eq ▸ upperChain_increasing Z) width sound
      (fun p m hx => counts.1 p m (anchor_spans left right hx)),by change (renew w.left core w.right x).work≤_;omega⟩

theorem apply_cursor {S V U H} (c : Cursor) (L : List Point) (rep : Rep S V H c.chain)
    (edit : (c.view L).Valid V U) (shrinks : upperClosure U⊆upperClosure V) {l r : Point}
    (left : (c.view L).leftEnd=some l) (right : (c.view L).rightEnd=some r)
    (w : Wings (discretize V H) l.1 r.1) :
    let applied := apply c L
    let result := renew w.left applied.roof w.right c.center.p.1
    (∃cur : Reestablish.Cursor (UpperChain (discretize U H)) c.center.p.1,
      cur.before=result.before ∧ cur.after=result.after) ∧ result.work≤78*(L.length+2)+32 :=
  apply_cursor_at c L rep edit shrinks left right w
    ⟨(edit.old_left_link left).2.2.1.le,(edit.old_right_link right).2.2.1.le⟩

end DCH.Merger.ApplyShortcuts
