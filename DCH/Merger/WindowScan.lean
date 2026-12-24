module

public import DCH.Merger.Singleton
import Mathlib.Tactic

/-! # Exposing the old hidden interval when the singleton is replaced -/

@[expose] public section

namespace DCH.Merger

/-- Starting at a pointer to a surviving visible vertex or, when there is no
left anchor, at the first base vertex. The interval can be empty. -/
def LeftWindow (B : Finset Point) : Option Point → List Point → Prop
  | some u, H => Walk B u H
  | none, [] => True
  | none, v::tail => v ∈ upperVertices B ∧ (∀ q ∈ B, v.1 ≤ q.1) ∧ Walk B v tail

def RightWindow (B : Finset Point) : Option Point → List Point → Prop
  | some u, H => BackWalk B u H
  | none, [] => True
  | none, v::tail => v ∈ upperVertices B ∧ (∀ q ∈ B, q.1 ≤ v.1) ∧ BackWalk B v tail

noncomputable def startLeft (c : Point) : Option Point → List Point → List Point × ℕ
  | some u, H => tangentScan c u H
  | none, [] => ([],1)
  | none, v::tail =>
    if v.1 < c.1 then
      let (out,k) := tangentScan c v tail
      (v::out,k+1)
    else ([],1)

noncomputable def startRight (c : Point) : Option Point → List Point → List Point × ℕ
  | some u, H => tangentScanRight c u H
  | none, [] => ([],1)
  | none, v::tail =>
    if c.1 < v.1 then
      let (out,k) := tangentScanRight c v tail
      (v::out,k+1)
    else ([],1)

open Classical in
theorem startLeft_correct {B : Finset Point} (c : Point) {u : Option Point} {H : List Point}
    (h : LeftWindow B u H) : let result := startLeft c u H
    result.1 = H.filter (fun q => decide (q.1 < c.1 ∧ q ∈ upperVertices (insert c B : Finset Point))) ∧
    result.2 = result.1.length + 1 := by
  cases u with
  | some u => exact singletonTangentScan c u h
  | none =>
    cases H with
    | nil => exact ⟨rfl,rfl⟩
    | cons v tail =>
      obtain ⟨hv,hmin,hw⟩ := h
      obtain ⟨ht,hk⟩ := singletonTangentScan c v hw
      by_cases hvc : v.1 < c.1
      · have hnew : v ∈ upperVertices (insert c B : Finset Point) := by
          obtain ⟨hvB,hcol,_⟩ := upperVertex_iff_slopes.mp hv
          refine upperVertex_iff_slopes.mpr ⟨Finset.mem_insert_of_mem hvB,?_,?_⟩
          · intro x hx he hn
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact (hvc.ne' he).elim
            · exact hcol x hx he hn
          · intro l hl r _ hlv
            rcases Finset.mem_insert.mp hl with rfl | hl
            · exact (hvc.asymm hlv).elim
            · exact (hlv.not_ge (hmin l hl)).elim
        simp only [startLeft,hvc,List.filter_cons,hnew,true_and,decide_true,↓reduceIte,ht,hk,
          List.length_cons]
      · have hnil : tail.filter (fun q => decide (q.1 < c.1 ∧
              q ∈ upperVertices (insert c B : Finset Point))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro q hq
          simp only [decide_eq_true_eq]
          exact fun hq' => hvc ((hw.mem_after hq).2.trans hq'.1)
        simp only [startLeft,hvc,List.filter_cons,false_and,decide_false,↓reduceIte,hnil,
          Bool.false_eq_true,List.length_nil,Nat.zero_add,and_self]

theorem BackWalk.mem_before {B : Finset Point} {u q : Point} {tail : List Point}
    (h : BackWalk B u tail) (hq : q ∈ tail) : q ∈ upperVertices B ∧ q.1 < u.1 := by
  have hx := h.reflect.mem_after (List.mem_map_of_mem (f := reflectX) hq)
  exact ⟨reflect_upperVertex_iff.mp hx.1, neg_lt_neg_iff.mp hx.2⟩

open Classical in
theorem startRight_correct {B : Finset Point} (c : Point) {u : Option Point} {H : List Point}
    (h : RightWindow B u H) : let result := startRight c u H
    result.1 = H.filter (fun q => decide (c.1 < q.1 ∧ q ∈ upperVertices (insert c B : Finset Point))) ∧
    result.2 = result.1.length + 1 := by
  cases u with
  | some u => exact singletonTangentScanRight c u h
  | none =>
    cases H with
    | nil => exact ⟨rfl,rfl⟩
    | cons v tail =>
      obtain ⟨hv,hmax,hw⟩ := h
      obtain ⟨ht,hk⟩ := singletonTangentScanRight c v hw
      by_cases hcv : c.1 < v.1
      · have hnew : v ∈ upperVertices (insert c B : Finset Point) := by
          obtain ⟨hvB,hcol,_⟩ := upperVertex_iff_slopes.mp hv
          refine upperVertex_iff_slopes.mpr ⟨Finset.mem_insert_of_mem hvB,?_,?_⟩
          · intro x hx he hn
            rcases Finset.mem_insert.mp hx with rfl | hx
            · exact (hcv.ne he).elim
            · exact hcol x hx he hn
          · intro l _ r hr _ hvr
            rcases Finset.mem_insert.mp hr with rfl | hr
            · exact (hcv.asymm hvr).elim
            · exact (hvr.not_ge (hmax r hr)).elim
        simp only [startRight,hcv,List.filter_cons,hnew,true_and,decide_true,↓reduceIte,ht,hk,
          List.length_cons]
      · have hnil : tail.filter (fun q => decide (c.1 < q.1 ∧
              q ∈ upperVertices (insert c B : Finset Point))) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro q hq
          simp only [decide_eq_true_eq]
          exact fun hq' => hcv (hq'.1.trans (hw.mem_before hq).2)
        simp only [startRight,hcv,List.filter_cons,false_and,decide_false,↓reduceIte,hnil,
          Bool.false_eq_true,List.length_nil,Nat.zero_add,and_self]

/-- Read the newly exposed portion of a previously hidden base interval from
both ends. Its reverse view is supplied by the backward links in the base
chain. Reversing the reported right-hand suffix costs its output length. -/
noncomputable def scanHidden (H back : List Point) (l r c : Option Point) (bracket : Bracket) :
    List Point × ℕ :=
  match c with
  | none => (H,H.length+1)
  | some c =>
    if bracket.above c then
      let (outL,kL) := startLeft c l H
      let (outR,kR) := startRight c r back
      (outL ++ c::outR.reverse, kL+kR+outL.length+outR.length+1)
    else (H,H.length+1)

/-- Hidden base records while the old singleton is visible. The nearest
visible endpoints supply linked views from the two ends of the hidden list. -/
structure HiddenInterval (B : Finset Point) (a : Point) (H : List Point) (l r : Option Point) : Prop where
  missing : ∀ q, q ∈ H ↔ q ∈ B ∧ q ∉ upperVertices (insert a B : Finset Point)
  increasing : H.Pairwise (fun u v => u.1 < v.1)
  left : LeftWindow B l H
  right : RightWindow B r H.reverse

open Classical in
/-- Correct ordered difference for a replacement of the singleton itself by
a fresh visible point, including the case that some old hidden vertices stay
hidden. The cost of the two scans and output-list assembly is at most twice
the output length plus one. -/
theorem replace_visible_singleton {B : Finset Point} {a c : Point} {H : List Point}
    {l r : Option Point} (h : HiddenInterval B a H l r) (fresh : c ∉ insert a B)
    (he : Bracket) (hb : he.Valid B c) (hc : he.above c = true) :
    let S := insert a B
    let T := insert c B
    let result := scanHidden H H.reverse l r (some c) he
    result.1 = (UpperChain T).filter (fun q => decide (q ∉ UpperChain S)) ∧
    result.2 ≤ 2*result.1.length + 1 := by
  have hcV := (singleton_visible_iff (fun hB => fresh (Finset.mem_insert_of_mem hB)) hb).mpr hc
  have hcOld : c ∉ upperVertices (insert a B : Finset Point) :=
    fun hv => fresh (upperVertices_subset _ hv)
  let S := insert a B
  let T := insert c B
  let SL := startLeft c l H
  let SR := startRight c r H.reverse
  have ⟨hl,hkL⟩ := startLeft_correct c h.left
  have ⟨hr,hkR⟩ := startRight_correct c h.right
  change SL.1 = _ at hl
  change SR.1 = _ at hr
  change SL.2 = SL.1.length + 1 at hkL
  change SR.2 = SR.1.length + 1 at hkR
  have hleft (q : Point) : q ∈ SL.1 ↔ q ∈ H ∧ q.1 < c.1 ∧ q ∈ upperVertices T := by
    rw [hl]; simp [T]
  have hright (q : Point) : q ∈ SR.1.reverse ↔ q ∈ H ∧ c.1 < q.1 ∧ q ∈ upperVertices T := by
    rw [hr]; simp [T]
  have hsL : SL.1.Pairwise (fun u v => u.1 < v.1) := by rw [hl]; exact h.increasing.filter _
  have hsR : SR.1.reverse.Pairwise (fun u v => u.1 < v.1) := by
    rw [hr, List.filter_reverse, List.reverse_reverse]; exact h.increasing.filter _
  let out := SL.1 ++ c::SR.1.reverse
  have hsort : out.Pairwise (fun u v => u.1 < v.1) := by
    refine List.pairwise_append.mpr ⟨hsL, .cons (fun q hq => ((hright q).mp hq).2.1) hsR, ?_⟩
    intro p hp q hq
    have hpc := ((hleft p).mp hp).2.1
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hpc
    · exact hpc.trans (((hright q).mp hq).2.1)
  have hmem (q : Point) : q ∈ out ↔ q ∈ upperVertices T ∧ q ∉ upperVertices S := by
    change q ∈ SL.1 ++ c::SR.1.reverse ↔ _
    rw [List.mem_append,List.mem_cons,hleft,hright,h.missing]
    constructor
    · rintro (⟨⟨_,hn⟩,_,hv⟩ | rfl | ⟨⟨_,hn⟩,_,hv⟩)
      · exact ⟨hv,hn⟩
      · exact ⟨hcV,hcOld⟩
      · exact ⟨hv,hn⟩
    · rintro ⟨hv,hn⟩
      obtain hqc | hqB := Finset.mem_insert.mp (upperVertices_subset _ hv)
      · exact .inr (.inl hqc)
      · rcases lt_trichotomy q.1 c.1 with h₁ | h₂ | h₃
        · exact .inl ⟨⟨hqB,hn⟩,h₁,hv⟩
        · exact .inr (.inl (upperVertex_x_injective hv hcV h₂))
        · exact .inr (.inr ⟨⟨hqB,hn⟩,h₃,hv⟩)
  have sort' := (upperChain_increasing T).filter (fun q => decide (q ∉ UpperChain S))
  have hnd {K : List Point} (hs : K.Pairwise (fun u v => u.1 < v.1)) : K.Nodup :=
    hs.imp (fun hxy heq => (heq ▸ hxy).false)
  have perm := (List.perm_ext_iff_of_nodup (hnd hsort) (hnd sort')).mpr (fun q => by
    rw [hmem]; simp [mem_upperChain])
  have hout := perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (h₁.asymm h₂).elim) hsort sort'
  simp only [scanHidden,hc,↓reduceIte]
  refine ⟨hout,?_⟩
  change SL.2 + SR.2 + SL.1.length + SR.1.length + 1 ≤ 2*(SL.1 ++ c::SR.1.reverse).length + 1
  simp only [List.length_append,List.length_cons,List.length_reverse]
  omega

private theorem ordered_diff_of_all_base_visible {B T : Finset Point} {a : Point} {H : List Point}
    (hmem : ∀ q, q ∈ H ↔ q ∈ B ∧ q ∉ upperVertices (insert a B : Finset Point))
    (hinc : H.Pairwise (fun p q => p.1 < q.1)) (hT : upperVertices T = B) :
    H = (UpperChain T).filter (fun q => decide (q ∉ UpperChain (insert a B))) := by
  have hs := (upperChain_increasing T).filter (fun q => decide (q ∉ UpperChain (insert a B)))
  have hd {K : List Point} (h : K.Pairwise (fun p q => p.1 < q.1)) : K.Nodup :=
    h.imp (fun hxy he => (he ▸ hxy).false)
  have perm := (List.perm_ext_iff_of_nodup (hd hinc) (hd hs)).mpr (fun q => by
    rw [hmem]
    simp only [List.mem_filter,mem_upperChain,decide_eq_true_eq,hT]
    rfl)
  exact perm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => (h₁.asymm h₂).elim) hinc hs

/-- Complete report for replacing the singleton itself by the empty list or a
fresh singleton. The incoming bracketing fingers refer to the fixed partner.
The old hidden interval is available through linked end views. -/
theorem replace_singleton_side {B : Finset Point} {a : Point} {H : List Point}
    {l r : Option Point} (h : HiddenInterval B a H l r) (base : upperVertices B = B)
    (newPoint : Option Point) (e : Bracket)
    (fresh : ∀ c ∈ newPoint, c ∉ insert a B)
    (bracket : ∀ c ∈ newPoint, e.Valid B c) :
    let T := match newPoint with | none => B | some c => insert c B
    let result := scanHidden H H.reverse l r newPoint e
    result.1 = (UpperChain T).filter (fun q => decide (q ∉ UpperChain (insert a B))) ∧
    result.2 ≤ 2*result.1.length+1 := by
  cases newPoint with
  | none =>
    refine ⟨ordered_diff_of_all_base_visible h.missing h.increasing base,?_⟩
    simp [scanHidden]
    omega
  | some c =>
    have hb := bracket c rfl
    by_cases hv : e.above c = true
    · exact replace_visible_singleton h (fresh c rfl) e hb hv
    · have hc : c ∈ upperClosure B := not_not.mp (fun hn => hv ((Bracket.above_iff hb).mpr hn))
      have hT : upperVertices (insert c B : Finset Point) = B :=
        (congrArg (Set.extremePoints ℝ) (hidden_singleton_closure hc)).trans base
      simp only [scanHidden,hv,Bool.false_eq_true,↓reduceIte]
      refine ⟨ordered_diff_of_all_base_visible h.missing h.increasing hT,?_⟩
      omega

end DCH.Merger
