module

public import DCH.Merger.CertificateColumns

/-! In an ordinary working slab all four source ends lie outside its
interior columns. An edit with two surviving source neighbors therefore
preserves every directed side event, including its height and tag. -/

@[expose] public section
noncomputable section
namespace DCH.Merger.CertificateEventDelta
open Set Overlay
open scoped Classical

private theorem same_ends {V T : Finset Point} {v : SpliceView} (edit : v.Valid V T) {l r : Point}
    (left : v.leftEnd=some l) (right : v.rightEnd=some r) (d : Bool) :
    endpoint (UpperChain V) d = endpoint (UpperChain T) d := by
  rw [←edit.before.canonical,←edit.after.canonical]
  cases d with
  | true =>
    cases h : v.prefixPart <;> simp [SpliceView.oldList,SpliceView.newList,endpoint,h,left]
  | false =>
    cases h : v.suffixPart with
    | nil => simp [SpliceView.oldList,SpliceView.newList,endpoint,h,right,List.getLast?_append]
    | cons z zs => simp [SpliceView.oldList,SpliceView.newList,endpoint,h,right,List.getLast?_append,
        List.getLast?_eq_some_getLast (List.cons_ne_nil z zs)]

private theorem tip_outside {S : Finset Point} {lo hi : ℝ} {p : Point} {d : Bool}
    (ends : endpoint (UpperChain S) d=some p) (inside : ∀ x∈Icc lo hi, InnerSpan (UpperChain S) x) : p.1∉Icc lo hi := by
  intro wrong
  obtain ⟨⟨a,ha,ax⟩,b,hb,bx⟩ := inside p.1 wrong
  have extreme := ((endpoint_spec d p).mp ends).2
  cases d with
  | false => exact bx.not_ge (extreme b (upperVertices_subset _ (mem_upperChain.mp hb)))
  | true => exact ax.not_ge (extreme a (upperVertices_subset _ (mem_upperChain.mp ha)))

private theorem at_unchanged_tip {S V T : Finset Point} {v : SpliceView} (edit : v.Valid V T)
    {lo hi : ℝ} (inside : ∀ x∈Icc lo hi, InnerSpan (UpperChain S) x)
    (beyond : ∀ x∉Icc lo hi, v.Outside x) (d : Bool) (q : Point) :
    SideAt (UpperChain V) (UpperChain S) d q ↔ SideAt (UpperChain T) (UpperChain S) d q := by
  apply exists_congr
  intro tip
  apply and_congr_right
  intro ep
  have off := beyond tip.1 (tip_outside ep inside)
  have mem (p : Point) (col : p.1=tip.1) : p ∈ interior (upperClosure V) ↔ p ∈ interior (upperClosure T) := by
    simpa [clippedRegion] using (edit.outside_clipped ∅ (p:=p) (col ▸ off)).2.1
  have inner : InnerSpan (UpperChain V) tip.1 ↔ InnerSpan (UpperChain T) tip.1 := by
    constructor
    · intro i
      let a : Point := (tip.1,roof (UpperChain V) tip.1-1)
      exact (interior_iff_roof.mp ((mem a rfl).mp (interior_iff_roof.mpr ⟨i,by dsimp [a]; linarith⟩))).1
    · intro i
      let a : Point := (tip.1,roof (UpperChain T) tip.1-1)
      exact (interior_iff_roof.mp ((mem a rfl).mpr (interior_iff_roof.mpr ⟨i,by dsimp [a]; linarith⟩))).1
  rw [←inner]
  apply and_congr_right
  intro i
  obtain ⟨⟨a,ha,ax⟩,b,hb,bx⟩ := i
  let top : Point := (tip.1,roof (UpperChain V) tip.1)
  have old : Graph (edges (UpperChain V)) top := (graph_roof (upperChain_increasing V) top).mpr
    ⟨⟨⟨a,ha,ax.le⟩,b,hb,bx.le⟩,rfl⟩
  have equal := ((graph_roof (upperChain_increasing T) top).mp ((edit.outside_graph (p:=top) off).mp old)).2
  change roof (UpperChain V) tip.1=roof (UpperChain T) tip.1 at equal
  rw [equal]

theorem unchanged_sides {I J : Inputs} (dir : Bool) (oi : I.Legal) (oj : J.Legal) {S V T : Finset Point}
    (sameOld : (I.side (!dir)).toFinset=S) (sameNew : (J.side (!dir)).toFinset=S)
    (before : (I.side dir).toFinset=V) (after_ : (J.side dir).toFinset=T)
    {v : SpliceView} (edit : v.Valid V T) {l r : Point} (left : v.leftEnd=some l) (right : v.rightEnd=some r)
    {lo hi : ℝ} (inside : ∀ x∈Icc lo hi, InnerSpan (UpperChain S) x)
    (beyond : ∀ x∉Icc lo hi, v.Outside x) : I.sideSet=J.sideSet := by
  have member (K : Inputs) (z : Tagged) :
      z∈K.sideSet ↔ ∃ d : Bool, z.tag=(if d then .leftRay else .rightRay) ∧
        (SideAt (K.side (!dir)) (K.side dir) d z.point ∨ SideAt (K.side dir) (K.side (!dir)) d z.point) := by
    cases dir <;> simp only [Inputs.sideSet,List.mem_toFinset,sideEvents_spec,Inputs.side,Bool.not_false,Bool.not_true,
      Bool.false_eq_true,ite_true,ite_false,or_comm]
  have fixed (d : Bool) (q : Point) : SideAt (UpperChain S) (UpperChain V) d q ↔ SideAt (UpperChain S) (UpperChain T) d q := by
    unfold SideAt
    rw [same_ends edit left right]
  ext z
  rw [member I z,member J z,oi.side_canonical (!dir),oi.side_canonical dir,oj.side_canonical (!dir),oj.side_canonical dir,
    sameOld,before,sameNew,after_]
  exact exists_congr (fun d => and_congr_right (fun _ => or_congr (fixed d z.point) (at_unchanged_tip edit inside beyond d z.point)))

end DCH.Merger.CertificateEventDelta
