module

public import DCH.Merger.MarkerScheduleZone
public import DCH.Merger.ReestablishWindowImage
import Mathlib.Tactic

/-! Use the facing exit of each guard as the renewal boundary. The outside case reuses its saved exit. The inside case uses the old equality column, even if the equality was lost. -/
@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay GuardIndex Historical
open scoped Classical
variable {S T : Finset Point} {H : Finset Shortcut} {Z : Set ℝ} {a b c : ℝ}
  {E F : Finset Point} {gs hs : List (MarkerGap S T H)}

local notation "Endpoint" => SiteEnd S T H
local notation "Gap" => MarkerGap S T H
variable {p q r : SiteEnd S T H} {tab : CandidateTable S}

namespace Historical
variable {V : Finset Point} {K : Finset Shortcut} {oldTab : CandidateTable V}
  {i j t y : SiteEnd S V H} {l r' : Point} {v : SpliceView}
  {all_ : Sites tab t y} {part : all_.Local i j} {prior : Opposite (K:=K) oldTab all_.bands}
local notation "Old" => SiteEnd S V H

theorem Sites.headExit (s : Sites tab p q) : p.toRight∈s.markerSet :=
  Finset.mem_biUnion.mpr ⟨p,List.mem_toFinset.mpr List.mem_cons_self,p.exit_mem.2⟩

theorem Sites.lastExit (s : Sites tab p q) : q.toLeft∈s.markerSet :=
  Finset.mem_biUnion.mpr ⟨q,List.mem_toFinset.mpr s.last_record,q.exit_mem.1⟩

variable {Q : Finset (PointCertificate S V H)} {X : Finset (EdgeEquality S V H)}

theorem Choice.first_column (h : Choice false Q X l.1 v.old.1 i) (before : l.1<v.old.1) :
    i.toRight.1<v.old.1 := by
  cases h with
  | outside near _ => exact near.2.1.trans_lt before
  | inside _ _ arc _ _ => exact arc.2

theorem Choice.last_column (h : Choice true Q X r'.1 v.old.1 j) (after : v.old.1<r'.1) :
    v.old.1<j.toLeft.1 := by
  cases h with
  | outside near _ => exact after.trans_le (neg_le_neg_iff.mp near.2.1)
  | inside _ _ arc _ _ => exact neg_lt_neg_iff.mp arc.2

theorem Choice.same_left (h : Choice false Q X l.1 v.old.1 i)
    (edit : v.Valid V T) (left : v.leftEnd=some l) (shrink : upperClosure T⊆upperClosure V)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (same : p.point.1=i.point.1) (key : ownerKey p=ownerKey i) :
    p.toRight=i.toRight := by
  cases h with
  | outside near _ =>
    have keep := stable_before edit left gp dis i near.2.1
    have eq : p=retype edit shrink i keep :=
      SiteEnd.column_injective (same.trans (congrArg Prod.fst (retype_point edit shrink i keep)).symm)
    rw [eq]
    cases i <;> rfl
  | inside e _ _ _ _ =>
    cases p with
    | selected => cases key
    | equality g => exact Sum.inr.inj key

theorem Choice.same_right (h : Choice true Q X r'.1 v.old.1 j)
    (edit : v.Valid V T) (right : v.rightEnd=some r') (shrink : upperClosure T⊆upperClosure V)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (same : q.point.1=j.point.1) (key : ownerKey q=ownerKey j) :
    q.toLeft=j.toLeft := by
  cases h with
  | outside near _ =>
    have keep := stable_after edit right gp dis j (neg_le_neg_iff.mp near.2.1)
    have eq : q=retype edit shrink j keep :=
      SiteEnd.column_injective (same.trans (congrArg Prod.fst (retype_point edit shrink j keep)).symm)
    rw [eq]
    cases j <;> rfl
  | inside e _ _ _ _ =>
    cases q with
    | selected => cases key
    | equality g => exact Sum.inr.inj key

theorem Margin.left_trim (m : Margin t i) (s : Sites tab p q)
    (ch : Choice false Q X l.1 v.old.1 i)
    (edit : v.Valid V T) (left : v.leftEnd=some l) (shrink : upperClosure T⊆upperClosure V)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (same : p.point.1=t.point.1) (key : ownerKey p=ownerKey t) (late : i.toRight.1<q.point.1) :
    ∀g∈s.markerGaps,i.toRight.1∉g.slab := by
  cases m with
  | same =>
    rw [←ch.same_left edit left shrink gp dis same key]
    exact fun g mg => s.schedule.clear _ mg _ s.headExit
  | inverted e f width rev =>
    apply s.no_left_crossing (same.trans_lt width) late
    intro x mem
    have span_ := span_between (endpoint_mem p) (endpoint_mem q) (x:=x)
      ⟨mem.1.le,(mem.2.trans late).le⟩
    exact (Margin.inverted e f width rev).negative shrink span_ ⟨same.symm.trans_lt mem.1,mem.2⟩

theorem Margin.right_trim (m : Margin j y) (s : Sites tab p q)
    (ch : Choice true Q X r'.1 v.old.1 j)
    (edit : v.Valid V T) (right : v.rightEnd=some r') (shrink : upperClosure T⊆upperClosure V)
    (gp : GeneralPosition (S∪V : Finset Point)) (dis : Disjoint S V)
    (same : q.point.1=y.point.1) (key : ownerKey q=ownerKey y) (early : p.point.1<j.toLeft.1) :
    ∀g∈s.markerGaps,j.toLeft.1∉g.slab := by
  cases m with
  | same =>
    rw [←ch.same_right edit right shrink gp dis same key]
    exact fun g mg => s.schedule.clear _ mg _ s.lastExit
  | inverted e f width rev =>
    apply s.no_right_crossing early (width.trans_eq same.symm)
    intro x mem
    have span_ := span_between (endpoint_mem p) (endpoint_mem q) (x:=x)
      ⟨(early.trans mem.1).le,mem.2.le⟩
    exact (Margin.inverted e f width rev).negative shrink span_ ⟨mem.1,mem.2.trans_eq same⟩

end Historical

end DCH.Merger
