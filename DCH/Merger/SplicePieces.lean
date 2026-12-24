module

public import DCH.Merger.SpliceDamage
import Mathlib.Tactic

/-! The two actual incident edges and up to three shortcut lines cover the
part of the old outer boundary from which ray links may disappear.
Missing neighbors use the correct vertical outer end. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.SpliceView
open Set Overlay
open scoped Classical
variable {S T U : Finset Point} {H : Finset Shortcut} {v : SpliceView}
local notation "B" => clippedRegion (upperClosure T) H
local notation "C" => PointCertificate S T H
local notation "P" => OuterPiece B

def Valid.leftPiece (h : v.Valid T U) (H : Finset Shortcut) : Option (OuterPiece (clippedRegion (upperClosure T) H)) :=
  match he : v.leftEnd with
  | none => some (.vertical v.old)
  | some l => (retained H (h.old_left_link (t:=l) he)).piece

def Valid.rightPiece (h : v.Valid T U) (H : Finset Shortcut) : Option (OuterPiece (clippedRegion (upperClosure T) H)) :=
  match he : v.rightEnd with
  | none => some (.vertical v.old)
  | some r => (retained H (h.old_right_link (t:=r) he)).piece

def Valid.pieces (h : v.Valid T U) (H : Finset Shortcut) : Finset (OuterPiece (clippedRegion (upperClosure T) H)) :=
  (h.leftPiece H).toFinset ∪ (h.rightPiece H).toFinset ∪
    (v.cutsAt T H).attach.biUnion fun k =>
      (k.val.face (T:=T) (Finset.mem_filter.mp k.property).1).piece.toFinset

theorem Valid.pieces_card (h : v.Valid T U)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T))) : (h.pieces H).card ≤ 5 := by
  have small {α : Type} (p : Option α) : p.toFinset.card ≤ 1 := by cases p <;> simp
  let K := (v.cutsAt T H).attach
  let F := fun k : {s // s ∈ v.cutsAt T H} => (k.val.face (T:=T) (Finset.mem_filter.mp k.property).1).piece.toFinset
  have few : (K.biUnion F).card ≤ (v.cutsAt T H).card := calc
    _ ≤ ∑ k ∈ K, (F k).card := Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ K, 1 := Finset.sum_le_sum fun _ _ => small _
    _ = _ := by simp [K]
  have n := v.cutsAt_card sep
  have p := Finset.card_union_le (h.leftPiece H).toFinset (h.rightPiece H).toFinset
  have q := Finset.card_union_le ((h.leftPiece H).toFinset ∪ (h.rightPiece H).toFinset) (K.biUnion F)
  have := small (h.leftPiece H)
  have := small (h.rightPiece H)
  change ((_ ∪ _) ∪ K.biUnion F).card ≤ 5
  omega

private theorem left_mem (h : v.Valid T U) {k : P} (hk : k ∈ h.leftPiece H) : k ∈ h.pieces H :=
  Finset.mem_union_left _ (Finset.mem_union_left _ (Option.mem_toFinset.mpr hk))

private theorem right_mem (h : v.Valid T U) {k : P} (hk : k ∈ h.rightPiece H) : k ∈ h.pieces H :=
  Finset.mem_union_left _ (Finset.mem_union_right _ (Option.mem_toFinset.mpr hk))

private theorem active_mem (h : v.Valid T U) {s : Shortcut} (hs : s ∈ H) (active : s ∈ v.cutsAt T H)
    {k : P} (hk : k ∈ (s.face hs).piece) : k ∈ h.pieces H :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨⟨s,active⟩,Finset.mem_attach _ _,Option.mem_toFinset.mpr hk⟩)

theorem clipped_interior_column {x : ℝ} (span : InnerSpan (UpperChain T) x) :
    ∃ p ∈ interior B, p.1 = x := by
  let D := discretize T H
  have dom : InnerSpan (UpperChain D) x := (discretize_innerSpan (T:=T) (H:=H) x).mpr span
  refine ⟨(x,roof (UpperChain D) x-1),?_,rfl⟩
  rw [←discretize_exact T H]
  exact interior_iff_roof.mpr ⟨dom,by dsimp only; linarith⟩

private theorem cover_left (h : v.Valid T U) {p l : Point} (hl : v.leftEnd = some l)
    (span : p.1 ∈ Icc l.1 v.old.1) (inner : InnerSpan (UpperChain T) p.1)
    (front : p ∈ frontier B) : ∃ k ∈ h.pieces H, p ∈ k.carrier := by
  have edge := h.old_left_link hl
  rcases cover_original_edge edge span front (clipped_interior_column inner) with ⟨k,hk,hp⟩ | ⟨s,hs,ha,k,hk,hp⟩
  · exact ⟨k,left_mem h (by unfold Valid.leftPiece; split <;> simp_all; subst l; exact hk),hp⟩
  · have hit := cut_at_one_endpoint edge span ha
    have member : s ∈ v.cutsAt T H := Finset.mem_filter.mpr ⟨hs,by
      rcases hit with lhs | rhs
      · exact ⟨l.1,by simp [anchors,hl],lhs⟩
      · exact ⟨v.old.1,by simp [anchors],rhs⟩⟩
    exact ⟨k,active_mem h hs member hk,hp⟩

private theorem cover_right (h : v.Valid T U) {p r : Point} (hr : v.rightEnd = some r)
    (span : p.1 ∈ Icc v.old.1 r.1) (inner : InnerSpan (UpperChain T) p.1)
    (front : p ∈ frontier B) : ∃ k ∈ h.pieces H, p ∈ k.carrier := by
  have edge := h.old_right_link hr
  rcases cover_original_edge edge span front (clipped_interior_column inner) with ⟨k,hk,hp⟩ | ⟨s,hs,ha,k,hk,hp⟩
  · exact ⟨k,right_mem h (by unfold Valid.rightPiece; split <;> simp_all; subst r; exact hk),hp⟩
  · have hit := cut_at_one_endpoint edge span ha
    have member : s ∈ v.cutsAt T H := Finset.mem_filter.mpr ⟨hs,by
      rcases hit with lhs | rhs
      · exact ⟨v.old.1,by simp [anchors],lhs⟩
      · exact ⟨r.1,by simp [anchors,hr],rhs⟩⟩
    exact ⟨k,active_mem h hs member hk,hp⟩

inductive IncidentColumn (v : SpliceView) (T : Finset Point) (x : ℝ) : Prop where
  | left (l : Point) (neighbor : v.leftEnd = some l) (span : x ∈ Icc l.1 v.old.1) (inner : InnerSpan (UpperChain T) x)
  | right (r : Point) (neighbor : v.rightEnd = some r) (span : x ∈ Icc v.old.1 r.1) (inner : InnerSpan (UpperChain T) x)
  | vertical (leftOrRight : v.leftEnd = none ∨ v.rightEnd = none) (column : x = v.old.1)

theorem Valid.incident_column (h : v.Valid T U) {p : Point} (original : p ∈ upperClosure T)
    (edit : v.InEdit p.1) : IncidentColumn v T p.1 := by
  have dom := (closure_iff_roof.mp original).1
  have om := mem_upperChain.mpr h.old_vertex
  rcases lt_trichotomy p.1 v.old.1 with lt | eq | rt
  · cases hl : v.leftEnd with
    | none =>
      obtain ⟨l,mem,before⟩ := dom.1
      rw [←h.before.canonical] at mem
      have chain : v.oldList = v.old::(v.rightEnd.toList++v.suffixPart) := by simp [oldList,hl,h.left hl]
      have ord := h.before.increasing
      rw [chain] at mem ord
      rcases List.mem_cons.mp mem with eq | there
      · exact (lt.not_ge (eq ▸ before)).elim
      · exact (lt.not_ge (((List.pairwise_cons.mp ord).1 _ there).le.trans before)).elim
    | some l =>
      have low := edit.1 l hl
      have mem := mem_upperChain.mpr (h.old_left_link hl).1
      exact .left l hl ⟨low.le,lt.le⟩ ⟨⟨l,mem,low⟩,v.old,om,lt⟩
  · cases hl : v.leftEnd with
    | none => exact .vertical (.inl hl) eq
    | some l =>
      cases hr : v.rightEnd with
      | none => exact .vertical (.inr hr) eq
      | some r =>
        have low := edit.1 l hl
        have high := edit.2 r hr
        exact .left l hl ⟨low.le,eq.le⟩ ⟨⟨l,mem_upperChain.mpr (h.old_left_link hl).1,low⟩,
          r,mem_upperChain.mpr (h.old_right_link hr).2.1,high⟩
  · cases hr : v.rightEnd with
    | none =>
      obtain ⟨r,mem,after⟩ := dom.2
      rw [←h.before.canonical] at mem
      have chain : v.oldList = (v.prefixPart++v.leftEnd.toList)++[v.old] := by simp [oldList,hr,h.right hr]
      have ord := h.before.increasing
      rw [chain] at mem ord
      rcases List.mem_append.mp mem with there | eq
      · exact (rt.not_ge (after.trans (((List.pairwise_append.mp ord).2.2 _ there _ List.mem_cons_self).le))).elim
      · exact (rt.not_ge ((List.mem_singleton.mp eq) ▸ after)).elim
    | some r =>
      have hi := edit.2 r hr
      have mem := mem_upperChain.mpr (h.old_right_link hr).2.1
      exact .right r hr ⟨rt.le,hi.le⟩ ⟨⟨v.old,om,rt⟩,r,mem,hi⟩

theorem Valid.cover_edit (h : v.Valid T U) {p : Point} (front : p ∈ frontier B) (edit : v.InEdit p.1) :
    ∃ k ∈ h.pieces H, p ∈ k.carrier := by
  have closed : IsClosed B := (isClosed_upperClosure T).inter
    (isClosed_iInter fun s => isClosed_iInter fun _ => s.halfplane_closed)
  have original := (mem_clippedRegion.mp (closed.closure_eq ▸ front.1)).1
  rcases h.incident_column original edit with ⟨l,hl,span,inner⟩ | ⟨r,hr,span,inner⟩ | ⟨side,eq⟩
  · exact cover_left h hl span inner front
  · exact cover_right h hr span inner front
  · have point : p ∈ (@OuterPiece.vertical B v.old).carrier :=
      ⟨eq,upperVertex_top h.old_vertex (show (v.old.1,p.2) ∈ upperClosure T by simpa only [←eq] using original)⟩
    rcases side with hl | hr
    · exact ⟨_,left_mem h (by unfold Valid.leftPiece; split <;> simp_all),point⟩
    · exact ⟨_,right_mem h (by unfold Valid.rightPiece; split <;> simp_all),point⟩

set_option maxHeartbeats 800000 in
theorem Valid.touched_ray_bound (h : v.Valid T U)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (Q : Finset C) (disjoint : (Q : Set C).PairwiseDisjoint PointCertificate.interval) :
    (Q.filter fun c => v.InEdit c.left.1 ∨ v.InEdit c.right.1).card ≤ 11 := by
  let I : Set (ℝ ×ₗ ℝ) := {z | v.InEdit (ofLex z).1}
  have connected : I.OrdConnected := by
    constructor
    intro x hx y hy z hz
    have xz := Prod.Lex.monotone_fst _ _ hz.1
    have zy := Prod.Lex.monotone_fst _ _ hz.2
    exact ⟨fun l hl => (hx.1 l hl).trans_le xz,fun r hr => zy.trans_lt (hy.2 r hr)⟩
  have count := PointCertificate.origins_on_five_piece_arc Q disjoint (h.pieces H) (h.pieces_card sep) 0 I connected (by
    intro c _ p hp span
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact h.cover_edit c.leftExit span
    · rw [Finset.mem_singleton.mp hp] at span ⊢
      exact h.cover_edit c.rightExit span)
  exact count

set_option maxHeartbeats 800000 in
theorem Valid.changed_ray_bound (h : v.Valid T U) (shrink : upperClosure U ⊆ upperClosure T)
    (sep : (H : Set Shortcut).PairwiseDisjoint (fun k => k.extent (upperClosure T)))
    (Q : Finset C) (disjoint : (Q : Set C).PairwiseDisjoint PointCertificate.interval) :
    (Q.filter fun c => c.left ∉ frontier (clippedRegion (upperClosure U) H) ∨
      c.right ∉ frontier (clippedRegion (upperClosure U) H)).card ≤ 11 := by
  have count := h.touched_ray_bound sep Q disjoint
  apply (Finset.card_le_card (t:=Q.filter fun c => v.InEdit c.left.1 ∨ v.InEdit c.right.1) ?_).trans count
  intro c hc
  obtain ⟨hm,left|right⟩ := Finset.mem_filter.mp hc
  · exact Finset.mem_filter.mpr ⟨hm,.inl (h.lost_in_edit (p:=c.left) shrink c.leftExit left)⟩
  · exact Finset.mem_filter.mpr ⟨hm,.inr (h.lost_in_edit (p:=c.right) shrink c.rightExit right)⟩

end DCH.Merger.SpliceView
