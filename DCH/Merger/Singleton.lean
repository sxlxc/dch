module

public import DCH.Merger.SingletonScan
public import DCH.Merger.Report
public import DCH.Merger.Rays
import Mathlib.Tactic

/-! # Direct empty-side updates in the singleton merger -/

@[expose] public section

namespace DCH.Merger

theorem splice_at_finger (p : Point) (fresh before after : List Point) (hn : p ∉ before) :
    splice p fresh (before ++ p::after) = before ++ fresh ++ after := by
  induction before with
  | nil => simp [splice]
  | cons a before ih =>
    have ha : a ≠ p := by intro he; exact hn (by simp [he])
    simp [splice,ha,ih (fun h => hn (List.mem_cons_of_mem _ h))]

private theorem empty_side_report {before after L : List Point} {p : Point}
    (fresh : ∀ q ∈ L, q ∉ before ++ p::after) :
    (before ++ L ++ after).filter (fun q => decide (q ∉ before ++ p::after)) = L := by
  simp only [List.filter_append]
  have hb : before.filter (fun q => decide (q ∉ before ++ p::after)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    simp [hq]
  have ha : after.filter (fun q => decide (q ∉ before ++ p::after)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro q hq
    simp [hq]
  have hl : L.filter (fun q => decide (q ∉ before ++ p::after)) = L := by
    apply List.filter_eq_self.mpr
    intro q hq
    simpa using fresh q hq
  rw [hb,ha,hl]; simp

/-- If the opposite chain is empty, splicing at the supplied input finger
outputs the entire fresh list, exactly in its given order. This applies at
every step of a sequence of legal updates on that side. -/
theorem replace_with_empty_partner {I : Inputs} {d : Bool} {p : Point} {L : List Point}
    (leg : I.Legal) (h : LegalReplace I d p L) (hempty : I.side (!d) = [])
    (fresh : Disjoint L.toFinset I.points) :
    I.report (I.replace d p L) = L := by
  have hv : I.visible = I.side d := by
    cases d with
    | false => simpa [Inputs.visible,Inputs.points,Inputs.side,show I.right = [] from hempty] using leg.1.symm
    | true => simpa [Inputs.visible,Inputs.points,Inputs.side,show I.left = [] from hempty] using leg.2.symm
  have hp : (I.replace d p L).side (!d) = [] := by
    cases d <;> exact hempty
  have hv' : (I.replace d p L).visible = (I.replace d p L).side d := by
    cases d with
    | false =>
      simpa [Inputs.visible,Inputs.points,Inputs.side,show (I.replace false p L).right = [] from hp]
        using h.result.1.symm
    | true =>
      simpa [Inputs.visible,Inputs.points,Inputs.side,show (I.replace true p L).left = [] from hp]
        using h.result.2.symm
  have he : (I.replace d p L).side d = splice p L (I.side d) := by cases d <;> rfl
  obtain ⟨before,after,hs⟩ := List.append_of_mem h.present
  have hsort := upperChain_increasing I.points
  change List.Pairwise _ I.visible at hsort
  rw [hv,hs] at hsort
  have hd : p ∉ before := by
    intro hmem
    exact (lt_irrefl p.1) ((List.pairwise_append.mp hsort).2.2 p hmem p (by simp))
  unfold Inputs.report
  rw [hv',hv,he,hs,splice_at_finger _ _ _ _ hd]
  apply empty_side_report
  intro q hq hbad
  rw [← hs] at hbad
  have hqI : q ∈ I.points := by
    cases d
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr hbad)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hbad)
  exact Finset.disjoint_left.mp fresh (List.mem_toFinset.mpr hq) hqI

/-- Bracketing fingers around the singleton's column. An exact match is
stored separately, since the partner chain contains at most one vertex per
abscissa. -/
inductive Bracket where
  | empty
  | before (first : Point)
  | after (last : Point)
  | exact (p : Point)
  | between (l r : Point)

def Bracket.Valid (e : Bracket) (B : Finset Point) (c : Point) : Prop := match e with
  | .empty => B = ∅
  | .before p => p ∈ B ∧ c.1 < p.1 ∧ ∀ q ∈ B, p.1 ≤ q.1
  | .after p => p ∈ B ∧ p.1 < c.1 ∧ ∀ q ∈ B, q.1 ≤ p.1
  | .exact p => p ∈ upperVertices B ∧ c.1 = p.1
  | .between l r => Adjacent (upperVertices B) l r ∧ l.1 < c.1 ∧ c.1 < r.1

/-- Constant-size visibility test for the singleton. -/
noncomputable def Bracket.above (e : Bracket) (c : Point) : Bool := match e with
  | .empty | .before _ | .after _ => true
  | .exact p => decide (p.2 < c.2)
  | .between l r => decide (edgeHeight l r c.1 < c.2)

theorem Bracket.above_iff {e : Bracket} {B : Finset Point} {c : Point} (h : e.Valid B c) :
    e.above c = true ↔ c ∉ upperClosure B := by
  cases e with
  | empty => simp [Bracket.above,show B = ∅ from h]
  | before p =>
    obtain ⟨_,hl,hmin⟩ := h
    simp only [Bracket.above, true_iff]
    exact fun hc => hl.not_ge (VertexRays.closure_x_ge hmin hc)
  | after p =>
    obtain ⟨_,hr,hmax⟩ := h
    simp only [Bracket.above, true_iff]
    exact fun hc => hr.not_ge (VertexRays.closure_x_le hmax hc)
  | exact p =>
    obtain ⟨hv,he⟩ := h
    simp only [Bracket.above,decide_eq_true_eq]
    constructor
    · intro hy hc
      have hz : (p.1,c.2) ∈ upperClosure B := by rw [← he]; exact hc
      exact hy.not_ge (upperVertex_top hv hz)
    · intro hn
      apply lt_of_not_ge
      intro hy
      exact hn ⟨p.2,hy,by rw [he]; exact subset_convexHull ℝ _ (upperVertices_subset _ hv)⟩
  | between l r =>
    obtain ⟨hadj,h₁,h₂⟩ := h
    simp only [Bracket.above,decide_eq_true_eq,← not_le]
    exact not_congr (mem_upperClosure_over_edge hadj ⟨h₁.le,h₂.le⟩).symm

/-- The bracket test recognizes precisely the visible singleton of a disjoint
merger, including collinear contacts, repeated abscissas, and extreme columns. -/
theorem singleton_visible_iff {B : Finset Point} {c : Point} (hc : c ∉ B) {e : Bracket}
    (he : e.Valid B c) :
    c ∈ upperVertices (insert c B : Finset Point) ↔ e.above c = true := by
  rw [Bracket.above_iff he, upperVertex_iff_erase (Finset.mem_insert_self _ _), Finset.erase_insert hc]

/-- When the visibility test fails, the union has exactly the partner's old
upper closure and upper vertices. -/
theorem hidden_singleton_closure {B : Finset Point} {c : Point} (hc : c ∈ upperClosure B) :
    upperClosure (insert c B : Finset Point) = upperClosure B := by
  refine (upperClosure_min ?_).antisymm (upperClosure_mono (Finset.subset_insert c B))
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl | hq
  · exact hc
  · exact subset_upperClosure _ hq

end DCH.Merger

namespace DCH.Merger

/-- The nearest base vertex on each side of the singleton column. Maintaining
these two optional candidates also handles an empty partner or an exact tie. -/
structure Fingers where
  left : Option Point
  right : Option Point
  deriving Inhabited

def Fingers.Valid (f : Fingers) (B : Finset Point) (α : ℝ) : Prop :=
  (match f.left with
    | none => ∀ q ∈ B, α < q.1
    | some l => l ∈ B ∧ l.1 ≤ α ∧ ∀ q ∈ B, q.1 ≤ α → q.1 ≤ l.1) ∧
  (match f.right with
    | none => ∀ q ∈ B, q.1 < α
    | some r => r ∈ B ∧ α ≤ r.1 ∧ ∀ q ∈ B, α ≤ q.1 → r.1 ≤ q.1)

noncomputable def Fingers.observe (f : Fingers) (α : ℝ) (p : Point) : Fingers :=
  let left := if p.1 ≤ α then
    match f.left with
    | none => some p
    | some l => if l.1 ≤ p.1 then some p else some l
    else f.left
  let right := if α ≤ p.1 then
    match f.right with
    | none => some p
    | some r => if p.1 ≤ r.1 then some p else some r
    else f.right
  ⟨left,right⟩

private theorem Fingers.observe_valid {f : Fingers} {B : Finset Point} {α : ℝ} (h : f.Valid B α)
    (p : Point) : (f.observe α p).Valid (insert p B) α := by
  obtain ⟨hL,hR⟩ := h
  constructor
  · cases he : f.left <;> simp [he] at hL
    all_goals simp [Fingers.observe,he]
    all_goals split_ifs <;> simp_all <;> grind
  · cases he : f.right <;> simp [he] at hR
    all_goals simp [Fingers.observe,he]
    all_goals split_ifs <;> simp_all <;> grind

noncomputable def Fingers.observeList (f : Fingers) (α : ℝ) : List Point → Fingers × ℕ
  | [] => (f,0)
  | p::tail =>
    let (result, visits) := (f.observe α p).observeList α tail
    (result,visits+1)

theorem Fingers.observeList_spec {f : Fingers} {B : Finset Point} {α : ℝ} (h : f.Valid B α)
    (L : List Point) : ((f.observeList α L).1).Valid (B ∪ L.toFinset) α ∧
    (f.observeList α L).2 = L.length := by
  induction L generalizing f B with
  | nil => simpa [observeList] using h
  | cons p tail ih =>
    obtain ⟨hf,hk⟩ := ih (Fingers.observe_valid h p)
    simpa [observeList,hk] using hf

/-- Turn the maintained bracketing pair into the local visibility test. -/
noncomputable def Fingers.bracket (f : Fingers) (α : ℝ) : Bracket :=
  match f.left, f.right with
  | none, none => .empty
  | none, some r => .before r
  | some l, none => .after l
  | some l, some r => if l.1 = α then .exact l else .between l r

theorem Fingers.bracket_valid {f : Fingers} {B : Finset Point} {c : Point} (h : f.Valid B c.1)
    (chain : (B : Set Point) = upperVertices B) : (f.bracket c.1).Valid B c := by
  obtain ⟨hL,hR⟩ := h
  cases hl : f.left <;> cases hr : f.right <;> simp only [hl,hr] at hL hR
  · simp [bracket,hl,hr,Bracket.Valid,Finset.eq_empty_iff_forall_notMem]
    exact fun a b hq => (hL (a,b) hq).asymm (hR (a,b) hq)
  · rename_i r
    simp only [bracket,hl,hr,Bracket.Valid]
    refine ⟨hR.1, hL r hR.1, ?_⟩
    exact fun q hq => hR.2.2 q hq (hL q hq).le
  · rename_i l
    simp only [bracket,hl,hr,Bracket.Valid]
    refine ⟨hL.1, hR l hL.1, ?_⟩
    exact fun q hq => hL.2.2 q hq (hR q hq).le
  · rename_i l r
    by_cases he : l.1 = c.1
    · simp only [bracket,hl,hr,he,↓reduceIte,Bracket.Valid]
      exact ⟨chain ▸ hL.1,True.intro⟩
    · have hlc := lt_of_le_of_ne hL.2.1 he
      have hcr : c.1 < r.1 := by
        apply lt_of_le_of_ne hR.2.1
        intro heq
        exact hlc.not_ge (heq.le.trans (hL.2.2 r hR.1 heq.ge))
      simp only [bracket,hl,hr,he,↓reduceIte,Bracket.Valid]
      refine ⟨⟨chain ▸ hL.1, chain ▸ hR.1,hlc.trans hcr,?_⟩,hlc,hcr⟩
      intro q hq hlq
      have hqB := upperVertices_subset _ hq
      apply hR.2.2 _ hqB
      exact le_of_not_gt (fun hlt => hlq.not_ge (hL.2.2 q hqB hlt.le))

end DCH.Merger

namespace DCH.Merger

/-- Neighbor links of the removed base record, including an absent link at
the start or end of the input chain. -/
structure Siblings where
  prev : Option Point
  next : Option Point

def Siblings.Valid (s : Siblings) (B : Finset Point) (p : Point) : Prop :=
  (match s.prev with
    | none => ∀ q ∈ B, q ≠ p → p.1 < q.1
    | some l => l ∈ B ∧ l.1 < p.1 ∧ ∀ q ∈ B, q.1 < p.1 → q.1 ≤ l.1) ∧
  (match s.next with
    | none => ∀ q ∈ B, q ≠ p → q.1 < p.1
    | some r => r ∈ B ∧ p.1 < r.1 ∧ ∀ q ∈ B, p.1 < q.1 → r.1 ≤ q.1)

noncomputable def Fingers.remove (f : Fingers) (s : Siblings) (p : Point) : Fingers :=
  ⟨if f.left = some p then s.prev else f.left,
   if f.right = some p then s.next else f.right⟩

/-- Removing one input uses its two stored neighbors to repair both fingers,
without searching even if the removed vertex coincides with the test column. -/
theorem Fingers.remove_valid {f : Fingers} {siblings : Siblings} {B : Finset Point}
    {α : ℝ} {p : Point} (hf : f.Valid B α) (hn : siblings.Valid B p)
    (distinct : Set.InjOn Prod.fst (↑B : Set Point)) (hp : p ∈ B) :
    (f.remove siblings p).Valid (B.erase p) α := by
  have unique (q : Point) (hq : q ∈ B) (he : q.1 = p.1) : q = p := distinct hq hp he
  obtain ⟨hL,hR⟩ := hf
  obtain ⟨hprev,hnext⟩ := hn
  constructor
  · by_cases h : f.left = some p
    · rw [h] at hL
      simp only [Fingers.remove,h,↓reduceIte]
      cases hs : siblings.prev <;> rw [hs] at hprev
      · intro q hq
        obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
        exact lt_of_not_ge fun hqα => ((hprev q hq hne).not_ge (hL.2.2 q hq hqα))
      · rename_i l
        obtain ⟨hl,hlp,hm⟩ := hprev
        refine ⟨Finset.mem_erase.mpr ⟨fun he => hlp.ne (congrArg Prod.fst he),hl⟩,hlp.le.trans hL.2.1,?_⟩
        intro q hq hqα
        obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
        exact hm _ hq (lt_of_le_of_ne (hL.2.2 _ hq hqα) (fun he => hne (unique _ hq he)))
    · simp only [Fingers.remove,h,↓reduceIte]
      cases he : f.left <;> rw [he] at hL h
      · exact fun q hq => hL q (Finset.mem_of_mem_erase hq)
      · rename_i l
        exact ⟨Finset.mem_erase.mpr ⟨fun e => h (congrArg some e),hL.1⟩,hL.2.1,
          fun q hq => hL.2.2 q (Finset.mem_of_mem_erase hq)⟩
  · by_cases h : f.right = some p
    · rw [h] at hR
      simp only [Fingers.remove,h,↓reduceIte]
      cases hs : siblings.next <;> rw [hs] at hnext
      · intro q hq
        obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
        exact lt_of_not_ge fun hαq => (hnext q hq hne).not_ge (hR.2.2 q hq hαq)
      · rename_i r
        obtain ⟨hr,hpr,hm⟩ := hnext
        refine ⟨Finset.mem_erase.mpr ⟨fun he => hpr.ne' (congrArg Prod.fst he),hr⟩,hR.2.1.trans hpr.le,?_⟩
        intro q hq hαq
        obtain ⟨hne,hq⟩ := Finset.mem_erase.mp hq
        exact hm _ hq (lt_of_le_of_ne (hR.2.2 _ hq hαq) (fun he => hne (unique _ hq he.symm)))
    · simp only [Fingers.remove,h,↓reduceIte]
      cases he : f.right <;> rw [he] at hR h
      · exact fun q hq => hR q (Finset.mem_of_mem_erase hq)
      · rename_i r
        exact ⟨Finset.mem_erase.mpr ⟨fun e => h (congrArg some e),hR.1⟩,hR.2.1,
          fun q hq => hR.2.2 q (Finset.mem_of_mem_erase hq)⟩

/-- Complete update of the singleton's bracketing fingers at a base-chain
splice. The scan counts one visit per fresh input irrespective of the number
of old inputs retained in the partner. -/
theorem update_bracket {B : Finset Point} {f : Fingers} {s : Siblings}
    {α : ℝ} {p : Point} (hf : f.Valid B α) (hs : s.Valid B p)
    (distinct : Set.InjOn Prod.fst (↑B : Set Point)) (hp : p ∈ B) (L : List Point) :
    let result := (f.remove s p).observeList α L
    result.1.Valid (B.erase p ∪ L.toFinset) α ∧ result.2 = L.length :=
  Fingers.observeList_spec (Fingers.remove_valid hf hs distinct hp) L

end DCH.Merger
