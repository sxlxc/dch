module

public import DCH.Merger.CreateForwardBounds
import Mathlib.Tactic

/-! Recover both exit markers on a framed prefix or suffix from the equality of its resident row keys and the splice geometry. -/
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

open CreateShortcuts
variable {after_ : Sites tab p q} {n : ℕ} {retained : Finset Shortcut}
local notation "a_" => Prod.fst (SiteEnd.toRight i)
local notation "b_" => Prod.fst (SiteEnd.toLeft j)
local notation "U" => discretize T H

theorem Sites.record_keys {z : Point ⊕ Point} (s : Sites tab p q) :
    z∈s.rowKeys.map Prod.fst ↔ ∃e∈s.records,ownerKey e=z := by
  induction s with
  | done => simp [Sites.rowKeys,Sites.records]
  | step c tail ih => simp [Sites.rowKeys,Sites.records,ih,eq_comm (a:=z)]

theorem key_point (same : ownerKey p=ownerKey i) : p.point=i.point := by
  cases p <;> cases i <;> simp [ownerKey,SiteEnd.point] at same ⊢ <;> exact same

theorem stable_marks (edit : v.Valid V T) (shrink : upperClosure T⊆upperClosure V)
    (stable : StableEnd v i) (same : ownerKey p=ownerKey i) : p.marks=i.marks := by
  have eq : p=retype edit shrink i stable := SiteEnd.column_injective
    (congrArg Prod.fst ((key_point same).trans (retype_point edit shrink i stable).symm))
  rw [eq]
  cases i <;> rfl

theorem Sites.stable_markers (s : Sites tab p q) (old : Sites tab i j)
    (edit : v.Valid V T) (shrink : upperClosure T⊆upperClosure V)
    (stable : ∀e∈i::old.records,StableEnd v e)
    (first : ownerKey p=ownerKey i) (keys : s.rowKeys=old.rowKeys) :
    s.markerSet=old.markerSet := by
  have mem (key : Point ⊕ Point) :
      (∃e∈p::s.records,ownerKey e=key) ↔ (∃e∈i::old.records,ownerKey e=key) := by
    simp only [List.mem_cons,or_and_right,exists_or,exists_eq_left,←Sites.record_keys,first,keys]
  ext z
  constructor
  · intro h
    obtain ⟨e,m,hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨u,mu,same⟩ := (mem (ownerKey e)).mp ⟨e,List.mem_toFinset.mp m,rfl⟩
    rw [stable_marks edit shrink (stable u mu) same.symm] at hz
    exact Finset.mem_biUnion.mpr ⟨u,List.mem_toFinset.mpr mu,hz⟩
  · intro h
    obtain ⟨e,m,hz⟩ := Finset.mem_biUnion.mp h
    obtain ⟨u,mu,same⟩ := (mem (ownerKey e)).mpr ⟨e,List.mem_toFinset.mp m,rfl⟩
    rw [←stable_marks edit shrink (stable e (List.mem_toFinset.mp m)) same] at hz
    exact Finset.mem_biUnion.mpr ⟨u,List.mem_toFinset.mpr mu,hz⟩

variable {Q : Finset (PointCertificate S V H)} {X : Finset (EdgeEquality S V H)}

theorem Margin.left_safe (m : Margin t i) (ch : Choice false Q X l.1 v.old.1 i)
    (gap : t.point.1<l.1) : t.toRight.1≤l.1 := by
  cases m with
  | same =>
    cases ch with
    | outside near _ => exact near.2.1
    | inside => exact gap.le
  | inverted => exact gap.le

theorem Margin.right_safe (m : Margin j y) (ch : Choice true Q X r'.1 v.old.1 j)
    (gap : r'.1<y.point.1) : r'.1≤y.toLeft.1 := by
  cases m with
  | same =>
    cases ch with
    | outside near _ => exact neg_le_neg_iff.mp near.2.1
    | inside => exact gap.le
  | inverted => exact gap.le

def ArchivePatch.Brackets (patch : ArchivePatch part after_ n) (l r' : Point) :=
  patch.low.point.1<l.1 ∧ r'.1<patch.high.point.1

theorem FringeInput.same_wings (h : FringeInput part prior v l r' T) (patch : ArchivePatch part after_ n)
    (bracket : patch.Brackets l r') :
    patch.window.before.markerSet=patch.old.front.markerSet ∧
    patch.window.after.markerSet=patch.old.back.markerSet := by
  have low := patch.old.left.left_safe h.first (patch.lowColumn.symm.trans_lt bracket.1)
  have high := patch.old.right.right_safe h.last (bracket.2.trans_eq patch.highColumn)
  have safe := patch.old.localPart.stable_wings h.edit h.left h.right h.oldGP h.oldDis h.apart
  exact ⟨patch.window.before.stable_markers _ h.edit h.shrink (safe.1 low) patch.initial patch.prefixKeys,
    patch.window.after.stable_markers _ h.edit h.shrink (safe.2 high) patch.highOwner patch.suffixKeys⟩

end Historical

end DCH.Merger
