module

public import DCH.Merger.RestoreCells
public import DCH.Merger.SplicePieces
import Mathlib.Tactic

/-! At a coalescence, the new splitter's keys are exactly the two
retained old boundary slices and the true packet. The inherited keys may
be arbitrarily numerous. Identifying them uses the ordered source splice
and the old archive's exact coverage, with no copying charge. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
open scoped Classical
variable {V T S : Finset Point} {K : Finset Shortcut}

def closedPart (xs : List Point) (a b : ℝ) := xs.filter (fun z => decide (z.1∈Icc a b))

theorem SliceRows.points {p q : Point} {s : Slice (SiteInput V)} (rows : SliceRows p q s) :
    s.items.map SiteInput.p=closedPart (UpperChain V) p.1 q.1 := by
  have sorted := (upperChain_increasing V).filter (fun z => decide (z.1∈Icc p.1 q.1))
  have ordered : (s.items.map SiteInput.p).Pairwise (fun p q => p.1<q.1) := List.pairwise_map.mpr rows.ordered
  have nd {L : List Point} (h : L.Pairwise (fun a b => a.1<b.1)) := h.imp (fun lt (eq : _=_) => lt.ne (congrArg Prod.fst eq))
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (h₁.asymm h₂).elim) ordered sorted
  apply (List.perm_ext_iff_of_nodup (nd ordered) (nd sorted)).mpr
  intro z
  constructor
  · rintro mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact List.mem_filter.mpr ⟨mem_upperChain.mpr v.ray.vertex,decide_eq_true (rows.contained v hv)⟩
  · intro h
    obtain ⟨mem,in_⟩ := List.mem_filter.mp h
    exact List.mem_map.mpr (rows.complete z (mem_upperChain.mp mem) (of_decide_eq_true in_))

theorem SpliceView.Valid.join_parts {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (p e f q : ℝ)
    (pl : p≤l.1) (le : l.1<e) (er : e<v.old.1) (rf : v.old.1<f) (fy : f<r.1) (yq : r.1≤q) :
    closedPart (UpperChain T) p q =
      closedPart (UpperChain V) p e ++ v.fresh ++ closedPart (UpperChain V) f q := by
  let A := v.prefixPart++[l]
  let B := r::v.suffixPart
  have old : UpperChain V = A++v.old::B := by
    rw [←edit.before.canonical]
    simp [SpliceView.oldList,left,right,A,B,List.append_assoc]
  have updated : UpperChain T = A++v.fresh++B := by
    rw [←edit.after.canonical]
    simp [SpliceView.newList,left,right,A,B,List.append_assoc]
  have oldSorted := upperChain_increasing V
  have newSorted := upperChain_increasing T
  rw [old] at oldSorted
  rw [updated] at newSorted
  have aEnd : l∈A := by simp [A]
  have bStart : r∈B := List.mem_cons_self
  have aBound (z : Point) (m : z∈A) : z.1≤l.1 := by
    apply edit.left_target_covers left
    · exact mem_upperChain.mp (old ▸ List.mem_append_left _ m)
    · exact (List.pairwise_append.mp oldSorted).2.2 _ m _ List.mem_cons_self
  have bBound (z : Point) (m : z∈B) : r.1≤z.1 := by
    apply edit.right_target_covers right
    · exact mem_upperChain.mp (old ▸ List.mem_append_right _ (List.mem_cons_of_mem _ m))
    · exact (List.pairwise_cons.mp (List.pairwise_append.mp oldSorted).2.1).1 _ m
  have freshBound (z : Point) (m : z∈v.fresh) : l.1<z.1 ∧ z.1<r.1 :=
    ⟨(List.pairwise_append.mp (List.pairwise_append.mp newSorted).1).2.2 _ aEnd _ m,
     (List.pairwise_append.mp newSorted).2.2 _ (List.mem_append_right _ m) _ bStart⟩
  have pre : closedPart A p q=closedPart A p e := by
    apply List.filter_congr
    intro z h
    have hh := aBound z h
    simp [mem_Icc,hh.trans (le.trans (er.trans (rf.trans (fy.trans_le yq)))).le,hh.trans le.le]
  have post : closedPart B p q=closedPart B f q := by
    apply List.filter_congr
    intro z h
    have hh := bBound z h
    simp [mem_Icc,(pl.trans (le.trans (er.trans (rf.trans fy))).le).trans hh,fy.le.trans hh]
  have noL : closedPart B p e=[] := List.filter_eq_nil_iff.mpr (fun z m => by
    have zz := bBound z m; simp [mem_Icc,not_le_of_gt ((er.trans (rf.trans fy)).trans_le zz)])
  have noR : closedPart A f q=[] := List.filter_eq_nil_iff.mpr (fun z m => by
    have zz := aBound z m; simp [mem_Icc,not_le_of_gt (zz.trans_lt (le.trans (er.trans rf)))])
  have yes : closedPart v.fresh p q=v.fresh := List.filter_eq_self.mpr (fun z m => decide_eq_true
    ⟨pl.trans (freshBound z m).1.le,(freshBound z m).2.le.trans yq⟩)
  rw [updated,old]
  unfold closedPart at pre post yes noL noR ⊢
  simp only [List.filter_append,List.filter_cons,mem_Icc,er.not_ge,rf.not_ge,and_false,false_and,decide_false,Bool.false_eq_true,↓reduceIte] at *
  rw [pre,post,noL,noR,yes,List.append_nil,List.nil_append]

end DCH.Merger
