module

public import DCH.Merger.OldClipWings
import Mathlib.Tactic

/-! Clip a replacement at an open end of a source chain. At a missing
guard the old vertex supplies the bounding column: shrinkage excludes
all updated vertices beyond that column. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
open scoped Classical

def lowerColumn (v : SpliceView) := (v.leftEnd.getD v.old).1
def upperColumn (v : SpliceView) := (v.rightEnd.getD v.old).1

theorem Valid.pivot_bounds {V U v} (h : Valid v V U) : v.old.1∈Icc v.lowerColumn v.upperColumn := by
  constructor
  · cases l : v.leftEnd with
    | none => simp [lowerColumn,l]
    | some p => simpa only [lowerColumn,l,Option.getD_some] using (h.old_left_link l).2.2.1.le
  · cases r : v.rightEnd with
    | none => simp [upperColumn,r]
    | some p => simpa only [upperColumn,r,Option.getD_some] using (h.old_right_link r).2.2.1.le

theorem Valid.end_bounds {V U v} (h : Valid v V U) {p : Point} (inside : p∈upperClosure V) :
    (v.leftEnd=none → v.old.1≤p.1) ∧ (v.rightEnd=none → p.1≤v.old.1) := by
  obtain ⟨⟨a,ha,lt⟩,b,hb,gt⟩ := (closure_iff_roof.mp inside).1
  rw [←h.before.canonical] at ha hb
  have ord := h.before.increasing
  constructor
  · intro empty
    simp only [oldList,h.left empty,empty,Option.toList_none,List.nil_append,List.cons_append] at ha ord
    rcases List.mem_cons.mp ha with rfl|tail
    · exact lt
    · exact ((List.pairwise_cons.mp ord).1 _ tail).le.trans lt
  · intro empty
    simp only [oldList,h.right empty,empty,Option.toList_none,List.append_nil] at hb ord
    rcases List.mem_append.mp hb with front|pivot
    · exact gt.trans ((List.pairwise_append.mp ord).2.2 _ front _ List.mem_cons_self).le
    · exact List.mem_singleton.mp pivot ▸ gt

theorem Valid.patch_bounds {V U v} (h : Valid v V U) (shrinks : upperClosure U⊆upperClosure V)
    {p : Point} (mem : p∈v.patch) : p.1∈Icc v.lowerColumn v.upperColumn := by
  have src : p∈UpperChain U := h.new_patch ▸ List.mem_append_left _ (List.mem_append_right _ mem)
  have extreme := h.end_bounds (shrinks (mem_upperChain.mp src).1)
  have ord := upperChain_increasing U
  rw [h.new_patch] at ord
  have mid := (List.pairwise_append.mp (List.pairwise_append.mp ord).1).2.1
  constructor
  · cases l : v.leftEnd with
    | none => simpa [lowerColumn,l] using extreme.1 l
    | some a =>
      simp only [patch,l,Option.toList_some,List.cons_append] at mid mem
      exact (List.mem_cons.mp mem).elim (fun e => by simp [lowerColumn,l,e]) (fun tail => by simpa [lowerColumn,l] using ((List.pairwise_cons.mp mid).1 _ tail).le)
  · cases r : v.rightEnd with
    | none => simpa [upperColumn,r] using extreme.2 r
    | some b =>
      simp only [patch,r,Option.toList_some] at mid mem
      rcases List.mem_append.mp mem with front|eq
      · simpa [upperColumn,r] using ((List.pairwise_append.mp mid).2.2 _ front _ List.mem_cons_self).le
      · simp [upperColumn,r,List.mem_singleton.mp eq]

private theorem clipped_inside {V H p} (mem : p∈UpperChain (discretize V H)) : p∈upperClosure V :=
  (mem_clippedRegion.mp ((discretize_exact V H) ▸ (mem_upperChain.mp mem).1)).1

/-- Every updated clipped vertex in the changed slab has source witnesses
on both sides of its abscissa within the replacement window itself. -/
theorem Valid.patch_spans {V U v} (h : Valid v V U) {H p} (vert : p∈UpperChain (discretize U H))
    (inside : p.1∈Icc v.lowerColumn v.upperColumn) : Spans v.patch p.1 := by
  obtain ⟨⟨a,ha,ax⟩,b,hb,bx⟩ := (closure_iff_roof.mp (clipped_inside vert)).1
  have ord := upperChain_increasing U
  rw [h.new_patch] at ha hb ord
  obtain ⟨front,_,right⟩ := List.pairwise_append.mp ord
  have left := (List.pairwise_append.mp front).2.2
  constructor
  · cases l : v.leftEnd with
    | some x => exact ⟨x,by simp [patch,l],by simpa [lowerColumn,l] using inside.1⟩
    | none =>
      simp only [h.left l,List.nil_append] at ha
      rcases List.mem_append.mp ha with m|m
      · exact ⟨a,m,ax⟩
      · cases r : v.rightEnd with
        | none => simp [h.right r] at m
        | some y =>
          have ym : y∈v.patch := by simp [patch,r]
          exact ⟨y,ym,((right _ (List.mem_append_right _ ym) _ m).le.trans ax)⟩
  · cases r : v.rightEnd with
    | some y => exact ⟨y,by simp [patch,r],by simpa [upperColumn,r] using inside.2⟩
    | none =>
      simp only [h.right r,List.append_nil] at hb
      rcases List.mem_append.mp hb with m|m
      · cases l : v.leftEnd with
        | none => simp [h.left l] at m
        | some x =>
          have xm : x∈v.patch := by simp [patch,l]
          exact ⟨x,xm,bx.trans (left _ m _ xm).le⟩
      · exact ⟨b,m,bx⟩

theorem Valid.outside_default {V U v} (h : Valid v V U) (shrinks : upperClosure U⊆upperClosure V)
    (H : Finset Shortcut) {p : Point} (off : p.1<v.lowerColumn ∨ v.upperColumn<p.1) :
    p∈UpperChain (discretize U H) ↔ p∈UpperChain (discretize V H) := by
  have transfer (far : v.Outside p.1) : p∈UpperChain (discretize U H) ↔ p∈UpperChain (discretize V H) := by
    simpa only [mem_upperChain,upperVertices,ClippedChain,discretize_exact] using (h.outside_vertex H far).symm
  rcases off with low|high
  · cases l : v.leftEnd with
    | some x => exact transfer (.inl ⟨x,l,by simpa [lowerColumn,l] using low⟩)
    | none =>
      have small : p.1<v.old.1 := by simpa [lowerColumn,l] using low
      exact ⟨fun new_ => (small.not_ge ((h.end_bounds (shrinks (clipped_inside new_))).1 l)).elim,
        fun old => (small.not_ge ((h.end_bounds (clipped_inside old)).1 l)).elim⟩
  · cases r : v.rightEnd with
    | some x => exact transfer (.inr ⟨x,r,by simpa [upperColumn,r] using high⟩)
    | none =>
      have large : v.old.1<p.1 := by simpa [upperColumn,r] using high
      exact ⟨fun new_ => (large.not_ge ((h.end_bounds (shrinks (clipped_inside new_))).2 r)).elim,
        fun old => (large.not_ge ((h.end_bounds (clipped_inside old)).2 r)).elim⟩

end DCH.Merger.SpliceView

namespace DCH.Merger.ApplyShortcuts
open Set Overlay SpliceView
open scoped Classical

theorem Wings.default_transport {V U H v} (h : Valid v V U) (shrinks : upperClosure U⊆upperClosure V)
    (w : Wings (discretize V H) v.lowerColumn v.upperColumn) :
    w.left.reverse=leftPart (UpperChain (discretize U H)) v.lowerColumn ∧
      w.right=rightPart (UpperChain (discretize U H)) v.upperColumn := by
  rw [w.before,w.after_]
  constructor <;> apply sorted_eq ((upperChain_increasing _).filter _) ((upperChain_increasing _).filter _) <;> intro p
  · simp only [List.mem_filter,decide_eq_true_eq];exact and_congr_left fun h' => (h.outside_default shrinks H (.inl h')).symm
  · simp only [List.mem_filter,decide_eq_true_eq];exact and_congr_left fun h' => (h.outside_default shrinks H (.inr h')).symm

theorem stitch_default {S V U H} (c : Cursor) (L : List Point) (rep : Rep S V H c.chain)
    (edit : (c.view L).Valid V U) (shrinks : upperClosure U⊆upperClosure V)
    (w : Wings (discretize V H) (c.view L).lowerColumn (c.view L).upperColumn) :
    let core := (apply c L).roof
    let joined := (Scan.build (w.samples core)).1
    UpperChain (discretize U H)=w.left.tail.reverse++joined++w.right.tail ∧
      joined=w.left.head?.toList++centerPart (UpperChain (discretize U H)) (c.view L).lowerColumn (c.view L).upperColumn++w.right.head?.toList ∧
      ∃cur : Reestablish.Cursor (UpperChain (discretize U H)) c.center.p.1,
        cur.before=(renew w.left core w.right c.center.p.1).before ∧ cur.after=(renew w.left core w.right c.center.p.1).after := by
  let v := c.view L
  let a := c.owners L
  let core := (apply c L).roof
  let D := discretize U H
  let Z := discretize v.patch.toFinset H
  have owned := c.correct L rep
  have eq : core=UpperChain Z := (a.array_correct owned edit shrinks rep.separate).1
  have sub : (v.patch.toFinset : Set Point)⊆U := fun q m => upperVertices_subset _ (mem_upperChain.mp
    (edit.new_patch ▸ List.mem_append_left _ (List.mem_append_right _ (List.mem_toFinset.mp m))))
  have parcel (p : Point) (m : p∈core) : p∈clippedRegion (upperClosure v.patch.toFinset) H :=
    (discretize_exact v.patch.toFinset H) ▸ (mem_upperChain.mp (eq ▸ m)).1
  have width (p : Point) (m : p∈core) : p.1∈Icc v.lowerColumn v.upperColumn := by
    have span := (closure_iff_roof.mp (mem_clippedRegion.mp (parcel p m)).1).1
    rw [window_canonical edit.new_patch] at span
    obtain ⟨⟨x,hx,lo⟩,y,hy,hi⟩ := span
    exact ⟨(edit.patch_bounds shrinks hx).1.trans lo,hi.trans (edit.patch_bounds shrinks hy).2⟩
  have sound (p : Point) (m : p∈core) : p∈upperClosure D := by
    obtain ⟨inside,cuts⟩ := mem_clippedRegion.mp (parcel p m)
    exact (discretize_exact U H).symm ▸ mem_clippedRegion.mpr ⟨upperClosure_mono sub inside,cuts⟩
  have coverage := (a.columns owned edit shrinks rep.separate).1
  have covers p (m : p∈UpperChain D) (inside : p.1∈Icc v.lowerColumn v.upperColumn) : p∈core := coverage p m (edit.patch_spans m inside)
  have saved := Wings.default_transport edit shrinks w
  let w' : Wings D v.lowerColumn v.upperColumn := ⟨w.left,w.right,saved.1,saved.2⟩
  have mid := edit.pivot_bounds
  have result := w'.stitch (mid.1.trans mid.2) core (eq ▸ upperChain_increasing Z) width sound covers
  refine ⟨?_,result,renew_correct w' mid core (eq ▸ upperChain_increasing Z) width sound covers⟩
  have l : w.left.tail.reverse++w.left.head?.toList=w.left.reverse := by cases w.left <;> simp
  have r : w.right.head?.toList++w.right.tail=w.right := by cases w.right <;> simp
  change UpperChain D=w.left.tail.reverse++(Scan.build (w'.samples core)).1++w.right.tail
  rw [result]
  change UpperChain D=w.left.tail.reverse++(w.left.head?.toList++centerPart (UpperChain D) v.lowerColumn v.upperColumn++w.right.head?.toList)++w.right.tail
  rw [List.append_assoc,List.append_assoc,List.append_assoc,r,←List.append_assoc w.left.tail.reverse,l,saved.1,saved.2]
  simpa only [List.append_assoc] using column_partition _ (upperChain_increasing D) (mid.1.trans mid.2)

end DCH.Merger.ApplyShortcuts
