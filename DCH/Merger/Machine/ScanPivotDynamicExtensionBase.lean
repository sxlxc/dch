module

public import DCH.Merger.ReestablishExtendSlice
import Mathlib.Tactic

/-! When only one side of the reverse window opens inward, the last address of the left opening and the first address of the right opening are the two neighbors of the deleted record. -/
@[expose] public section
noncomputable section
namespace DCH.Merger.Physical.PaperReplace.Direct.Junction
open OracleArray Overlay Historical
open scoped Classical


namespace Gaps
variable {T V : Finset Point} {v : SpliceView} {lo hi p q : Point}
  {old : CandidateTable V} {s : Slice (SiteInput V)}

private theorem punched (edit : v.Valid V T) (left : v.leftEnd=some lo) (right : v.rightEnd=some hi) :
    let i := v.prefixPart.length
    (UpperChain V)[i]?=some lo ∧ (UpperChain V)[i+1]?=some v.old ∧ (UpperChain V)[i+2]?=some hi := by
  rw [←edit.before.canonical]
  simp [SpliceView.oldList,left,right,List.append_assoc]

theorem old_past (edit : v.Valid V T) (left : v.leftEnd=some lo) (right : v.rightEnd=some hi)
    (inside : q.1∈Set.Ioo lo.1 v.old.1)
    (f : CandidateFrame old p q s) (rows : SliceRows p q s) (width : p.1≤q.1) :
    s.past=v.prefixPart.length+1 := by
  obtain ⟨l,m,_⟩ := punched edit left right
  obtain ⟨hl,l⟩ := List.getElem?_eq_some_iff.mp l
  obtain ⟨hm,m⟩ := List.getElem?_eq_some_iff.mp m
  have a : v.prefixPart.length<s.past :=
    lt_of_not_ge (fun ge => inside.1.asymm (l ▸ f.later _ hl ge))
  have b : s.first≤v.prefixPart.length+1 :=
    le_of_not_gt (fun gt => (width.trans_lt inside.2).asymm (m ▸ f.earlier _ hm gt))
  apply le_antisymm _ a
  exact le_of_not_gt (fun gt => inside.2.not_ge (m ▸ (f.between rows _ b gt).2.2))

theorem old_first (edit : v.Valid V T) (left : v.leftEnd=some lo) (right : v.rightEnd=some hi)
    (inside : p.1∈Set.Ioo v.old.1 hi.1)
    (f : CandidateFrame old p q s) (rows : SliceRows p q s) (width : p.1≤q.1) :
    s.first=v.prefixPart.length+2 := by
  obtain ⟨_,m,r⟩ := punched edit left right
  obtain ⟨hm,m⟩ := List.getElem?_eq_some_iff.mp m
  obtain ⟨hr,r⟩ := List.getElem?_eq_some_iff.mp r
  have a : s.first≤v.prefixPart.length+2 :=
    le_of_not_gt (fun gt => inside.2.asymm (r ▸ f.earlier _ hr gt))
  have b : v.prefixPart.length+1<s.past :=
    lt_of_not_ge (fun ge => (inside.1.trans_le width).asymm (m ▸ f.later _ hm ge))
  apply le_antisymm a
  exact lt_of_not_ge (fun ge => inside.1.not_ge (m ▸ (f.between rows _ ge b).2.1))

end Gaps

end DCH.Merger.Physical.PaperReplace.Direct.Junction
