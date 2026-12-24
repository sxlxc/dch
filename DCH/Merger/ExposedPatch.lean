module

public import DCH.Merger.MixedTwoPhase
import Mathlib.Tactic

/-! The public exposed-vertex premise determines the old polarity at the
removed point. This supplies both working handles for a mixed replacement
from one old certificate, without assuming the sign of either true neighbor. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.Historical
open Set Overlay GuardIndex
open scoped Classical
variable {S V T : Finset Point} {G : Finset Shortcut} {table : CandidateTable S}
local notation "Prior" => discretize V G
local notation "End" => SiteEnd S V G

theorem exposed_above {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (shown : v.old∈upperVertices (S∪V : Finset Point)) (different : v.old∉S)
    (span : Spans (UpperChain S) v.old.1) (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V)) :
    InnerSpan (UpperChain Prior) v.old.1 ∧ roof (UpperChain S) v.old.1<roof (UpperChain Prior) v.old.1 := by
  have first := edit.old_left_link left
  have last := edit.old_right_link right
  have inner : InnerSpan (UpperChain V) v.old.1 := inner_between first.1.1 last.2.1.1 ⟨first.2.2.1,last.2.2.1⟩
  have out := (upperVertex_iff_erase (upperVertices_subset _ shown)).mp shown
  have away : v.old∉upperClosure S := by
    intro member
    apply out (upperClosure_mono (show S ⊆ (S∪V).erase v.old from ?_) member)
    exact fun a ha => Finset.mem_erase.mpr ⟨fun eq => different (eq ▸ ha),Finset.mem_union_left _ ha⟩
  have strict : roof (UpperChain S) v.old.1<v.old.2 := lt_of_not_ge (fun h => away (closure_iff_roof.mpr ⟨span,h⟩))
  let pt : Point := (v.old.1, roof (UpperChain S) v.old.1)
  have sRoof : pt∈upperClosure S := closure_iff_roof.mpr ⟨span,le_rfl⟩
  have vRoof : pt∈interior (upperClosure V) := interior_iff_roof.mpr ⟨inner,strict.trans_eq (RoofSite.vertex_height first.2.1)⟩
  have clipped := (clipped_classification cuts sRoof).2.mpr vRoof
  rw [←discretize_exact] at clipped
  exact interior_iff_roof.mp clipped

/-- Both old guards are found by the sign test, and their addresses
determine an actual contiguous section of the retained historical state. -/
theorem Sites.from_exposed {a b : End} (archive : Sites table a b) {v : SpliceView} (edit : v.Valid V T)
    {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    (shown : v.old∈upperVertices (S∪V : Finset Point)) (different : v.old∉S)
    (cuts : ∀ h∈G, h.Local (upperClosure S) (upperClosure V))
    (leftSpan : l.1∈Icc a.point.1 b.point.1) (rightSpan : r.1∈Icc a.point.1 b.point.1)
    (before : ∃ p∈a::archive.records, (face false p).1≤l.1) (after : ∃ p∈a::archive.records, r.1≤(face true p).1) :
    ∃ p q : End, Choice false archive.certs archive.equalities l.1 v.old.1 p ∧
      Choice true archive.certs archive.equalities r.1 v.old.1 q ∧ Nonempty (archive.Local p q) := by
  have ll := (edit.old_left_link left).2.2.1
  have rr := (edit.old_right_link right).2.2.1
  have span := span_between (endpoint_inner a) (endpoint_inner b) ⟨leftSpan.1.trans ll.le,rr.le.trans rightSpan.2⟩
  obtain ⟨inner,above⟩ := exposed_above edit left right shown different span cuts
  obtain ⟨p,lp⟩ := archive.choose false l.1 v.old.1 ll leftSpan inner above before
  obtain ⟨q,rq⟩ := archive.choose true r.1 v.old.1 (neg_lt_neg rr) rightSpan inner above (by
    obtain ⟨z,mem,h⟩ := after; exact ⟨z,mem,neg_le_neg h⟩)
  exact ⟨p,q,lp,rq,archive.slice ((archive.index p).mp lp.record) ((archive.index q).mp rq.record)
    ((lp.bound ll).trans (neg_lt_neg_iff.mp (rq.bound (neg_lt_neg rr))))⟩

end DCH.Merger.Historical
