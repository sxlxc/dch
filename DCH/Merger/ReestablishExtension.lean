module

public import DCH.Merger.ReestablishFringe
import Mathlib.Tactic

/-! Restore a reverse boundary region that ends at a newly reported
equality. Its old selected endpoint may be far outside the replacement
window and may be an extreme point of the source chain. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G K : Finset Shortcut} {table : CandidateTable S} {tab : CandidateTable V}
local notation "Old" => SiteEnd S V G
local notation "E" => EdgeEquality S V G
local notation "Rev" => EdgeEquality V S K
local notation "New" => EdgeEquality S T G
local notation "C" => PointCertificate V S K
local notation "U" => discretize T G
local notation "D" => discretize S K

theorem retained_vertex {Q R : Finset Point} {v : SpliceView} (edit : v.Valid Q R)
    {z : Point} (old : z∈upperVertices Q) (diff : z≠v.old) : z∈upperVertices R := by
  apply (edit.after.vertices _).mp
  have h := (edit.before.vertices _).mpr old
  simp only [SpliceView.oldList,List.mem_append,List.mem_singleton] at h
  simp only [SpliceView.newList,List.mem_append]
  tauto

theorem selected_span {Q R : Finset Point} {H : Finset Shortcut} (p : PointCertificate Q R H) :
    InnerSpan (UpperChain R) p.origin.1 :=
  (interior_iff_roof.mp (interior_mono (fun _ h => (mem_clippedRegion.mp h).1) p.inside)).1

theorem model_between {Q R : Finset Point} {H : Finset Shortcut} {a b : Point}
    (gp : GeneralPosition (Q∪R : Finset Point)) (dis : Disjoint Q R) (cuts : ∀ h∈H, h.Local (upperClosure Q) (upperClosure R))
    (qa : a∈upperClosure Q) (qb : b∈upperClosure Q)
    (ra : InnerSpan (UpperChain R) a.1) (rb : InnerSpan (UpperChain R) b.1) :
    RoofSite Q R (discretize R H) H a.1 b.1 := by
  refine RoofSite.of_shortcuts cuts ?_ (fun _ h => span_between qa qb h) ?_
  · intro x h
    obtain ⟨p,hp,le⟩ := ra.1
    obtain ⟨q,hq,ge⟩ := rb.2
    exact ⟨⟨p,hp,le.trans_le h.1⟩,q,hq,h.2.trans_lt ge⟩
  · intro z h _
    exact no_partner_boundary gp (upperVertices_subset _ h) (Finset.disjoint_left.mp dis (upperVertices_subset _ h))

theorem opposite_avoids {z : Point} (e : New) (vertex : z∈upperVertices T)
    (inner : InnerSpan (UpperChain T) e.point.1) (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) : e.point.1≠z.1 := by
  have front := (front_unchanged cuts e.inner).mp e.facing
  have inside := (isClosed_upperClosure T).closure_eq ▸ front.1
  have height : e.point.2=roof (UpperChain T) e.point.1 :=
    (closure_iff_roof.mp inside).2.antisymm (le_of_not_gt (fun lt => front.2 (interior_iff_roof.mpr ⟨inner,lt⟩)))
  intro same
  have equal : e.point=z := Prod.ext same (height.trans ((congrArg _ same).trans (RoofSite.vertex_height vertex).symm))
  exact no_partner_boundary (Finset.union_comm S T ▸ gp) (upperVertices_subset _ vertex)
    (Finset.disjoint_left.mp dis.symm (upperVertices_subset _ vertex)) (equal ▸ e.front)

/-- Both old and new numerical model domains originate from the boundary
certificates. Only the new crossing is required to be within the edited
packet; the retained selected point has no such restriction. -/
theorem restore_left_open_to {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (p : C) (old : Rev) (e : E) (eq : old.point=e.point) (f : New) (saved : Archived tab (.selected p) (.equality old))
    (before : e.point.1∈Ioo l.1 v.old.1) (now : f.point.1∈Ioo l.1 r.1) (ord : e.point.1≤f.point.1)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V)
    (forward : RoofSite S T U G e.point.1 f.point.1)
    (frag : ∀ x∈Ioo e.point.1 f.point.1, roof (UpperChain U) x<roof (UpperChain S) x)
    (rows : CandidateTable T) (array : ColumnArray (UpperChain T)) (lo : array.Valid p.origin.1) (hi : array.Valid f.point.1) :
    ∃ (a : PointCertificate T S K) (b : EdgeEquality T S K), a.origin=p.origin ∧ b.point=f.point ∧
      Nonempty (Extended rows array (.selected a) (.equality b) saved.cell.energy v.fresh.length) := by
  have low : p.origin.1<old.point.1 := saved.valid.2.1.1
  have diff : p.origin≠v.old := fun h => ((eq ▸ low).trans before.2).ne (congrArg Prod.fst h)
  have newVert := retained_vertex edit p.rays.vertex diff
  have revCuts (h : Shortcut) (m : h∈K) := (oldCuts h m).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have base := model_between (Finset.union_comm S V ▸ oldGP) oldDis.symm oldCuts p.rays.vertex.1 old.inner
    (selected_span p) (eq ▸ e.span_pair e (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩))
  have ff := (front_unchanged cuts f.inner).mp f.facing
  have back := model_between (Finset.union_comm S T ▸ gp) dis.symm revCuts newVert.1 ((isClosed_upperClosure T).closure_eq ▸ ff.1)
    (selected_span p) (f.span_pair f (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩))
  exact extend_before_to edit left right p old f saved (eq ▸ before) now (eq ▸ ord) base back (eq ▸ forward) cuts revCuts shrunk (eq ▸ frag) rows array lo hi

theorem restore_left_open {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (p : C) (old : Rev) (e : E) (eq : old.point=e.point) (f : New) (saved : Archived tab (.selected p) (.equality old))
    (before : e.point.1∈Ioo l.1 v.old.1) (now : f.point.1∈Ioo l.1 r.1) (ord : e.point.1<f.point.1)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V)
    (forward : RoofSite S T U G e.point.1 f.point.1)
    (frag : (SiteBand.reversed (S:=S) (T:=T) (H:=G) (.cut e.point.1) (.equality f)).Sound U)
    (rows : CandidateTable T) (array : ColumnArray (UpperChain T)) (lo : array.Valid p.origin.1) (hi : array.Valid f.point.1) :
    ∃ (a : PointCertificate T S K) (b : EdgeEquality T S K), a.origin=p.origin ∧ b.point=f.point ∧
      Nonempty (Extended rows array (.selected a) (.equality b) saved.cell.energy v.fresh.length) :=
  restore_left_open_to edit left right p old e eq f saved before now ord.le oldGP oldDis gp dis cuts oldCuts shrunk forward frag.2.2 rows array lo hi

theorem restore_right_open_to {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (p : C) (old : Rev) (e : E) (eq : old.point=e.point) (f : New) (saved : Archived tab (.equality old) (.selected p))
    (before : e.point.1∈Ioo v.old.1 r.1) (now : f.point.1∈Ioo l.1 r.1) (ord : f.point.1≤e.point.1)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V)
    (forward : RoofSite S T U G f.point.1 e.point.1)
    (frag : ∀ x∈Ioo f.point.1 e.point.1, roof (UpperChain U) x<roof (UpperChain S) x)
    (rows : CandidateTable T) (array : ColumnArray (UpperChain T)) (lo : array.Valid f.point.1) (hi : array.Valid p.origin.1) :
    ∃ (a : EdgeEquality T S K) (b : PointCertificate T S K), a.point=f.point ∧ b.origin=p.origin ∧
      Nonempty (Extended rows array (.equality a) (.selected b) saved.cell.energy v.fresh.length) := by
  have high : old.point.1<p.origin.1 := saved.valid.2.1.1
  have diff : p.origin≠v.old := fun h => (before.1.trans (eq ▸ high)).ne (congrArg Prod.fst h.symm)
  have newVert := retained_vertex edit p.rays.vertex diff
  have revCuts (h : Shortcut) (m : h∈K) := (oldCuts h m).shrink shrunk (Subset.rfl : upperClosure S⊆_)
  have base := model_between (Finset.union_comm S V ▸ oldGP) oldDis.symm oldCuts old.inner p.rays.vertex.1
    (eq ▸ e.span_pair e (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩)) (selected_span p)
  have ff := (front_unchanged cuts f.inner).mp f.facing
  have back := model_between (Finset.union_comm S T ▸ gp) dis.symm revCuts ((isClosed_upperClosure T).closure_eq ▸ ff.1) newVert.1
    (f.span_pair f (Set.mem_Icc.mpr ⟨le_rfl,le_rfl⟩)) (selected_span p)
  exact extend_after_to edit left right p old f saved (eq ▸ before) now (eq ▸ ord) base back (eq ▸ forward) cuts revCuts shrunk (eq ▸ frag) rows array lo hi

theorem restore_right_open {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (p : C) (old : Rev) (e : E) (eq : old.point=e.point) (f : New) (saved : Archived tab (.equality old) (.selected p))
    (before : e.point.1∈Ioo v.old.1 r.1) (now : f.point.1∈Ioo l.1 r.1) (ord : f.point.1<e.point.1)
    (oldGP : GeneralPosition (S∪V : Finset Point)) (oldDis : Disjoint S V)
    (gp : GeneralPosition (S∪T : Finset Point)) (dis : Disjoint S T)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure T)) (oldCuts : ∀ h∈K, h.Local (upperClosure V) (upperClosure S))
    (shrunk : upperClosure T⊆upperClosure V)
    (forward : RoofSite S T U G f.point.1 e.point.1)
    (frag : (SiteBand.reversed (S:=S) (T:=T) (H:=G) (.equality f) (.cut e.point.1)).Sound U)
    (rows : CandidateTable T) (array : ColumnArray (UpperChain T)) (lo : array.Valid f.point.1) (hi : array.Valid p.origin.1) :
    ∃ (a : EdgeEquality T S K) (b : PointCertificate T S K), a.point=f.point ∧ b.origin=p.origin ∧
      Nonempty (Extended rows array (.equality a) (.selected b) saved.cell.energy v.fresh.length) :=
  restore_right_open_to edit left right p old e eq f saved before now ord.le oldGP oldDis gp dis cuts oldCuts shrunk forward frag.2.2 rows array lo hi

end DCH.Merger.Historical
