module

public import DCH.Kinetic.Promote
public import DCH.Geometry.Edges

/-! A linked upper-chain predecessor gives the successor on the dual lower
envelope. Strict upper vertices skip point-only events caused by collinear
records. The next line is active just to the right even at an exact tie. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Envelope

theorem RightActive.vertex {B t p} (h : RightActive B p t) (hp : p ∈ B) :
    p ∈ upperVertices B := by
  obtain ⟨ht,u,hu,hau⟩ := h
  apply (upperVertices_dual hp).mpr
  refine ⟨t,u,hu,fun v hv => (active_iff_eq hp v).mp (activity_between ht hau hv.1.le hv.2.le)⟩

theorem activity_edge {B : Finset Point} {p r : Point} (h : Adjacent (upperVertices B) p r) :
    edgeSlope p r ∈ activity B p ∧ edgeSlope p r ∈ activity B r := by
  have hp : edgeSlope p r ∈ activity B p := fun a ha =>
    (le_edgeHeight_iff p r a).mp (upperEdge_support h a (subset_upperClosure _ ha))
  exact ⟨hp,fun a ha => (dual_eq_slope h.2.2.1).symm.trans_le (hp a ha)⟩

/-- At its crossing with the next larger slope, a strict vertex occupies
a segment of positive width to the right. -/
theorem rightActive_edge {B : Finset Point} {p r : Point} (h : Adjacent (upperVertices B) p r) :
    RightActive B p (edgeSlope p r) := by
  obtain ⟨lo,hi,hl,hstrict⟩ := upperVertex_exposed_interval h.1
  obtain ⟨t,ht,hhi⟩ := exists_between hl
  have hlt := hstrict t ⟨ht,hhi⟩ r (upperVertices_subset _ h.2.1) (fun he => h.2.2.1.ne (congrArg Prod.fst he.symm))
  refine ⟨(activity_edge h).1,t,(dual_lt_right h.2.2.1 _).mp hlt,?_⟩
  intro a ha
  rcases eq_or_ne a p with rfl|hn
  · rfl
  · exact (hstrict _ ⟨ht,hhi⟩ _ ha hn).le

/-- The right endpoint of a vertex activity interval, from the adjacent
smaller-slope vertex. -/
theorem expires_edge {B : Finset Point} {p r : Point} (h : Adjacent (upperVertices B) p r)
    {s : ℝ} (a : RightAnswer B s) (hline : a.line = r) : a.expires = ↑(edgeSlope p r) := by
  have hsp : s ≤ edgeSlope p r := (dual_le_left h.2.2.1 _).mp (hline ▸ a.active _ (upperVertices_subset _ h.1))
  have active : edgeSlope p r ∈ activity B a.line := hline ▸ (activity_edge h).2
  have le := (a.future _ hsp).mp active
  apply le.antisymm'
  by_contra! hh
  obtain ⟨v,hv₁,hv₂⟩ : ∃ v : ℝ, edgeSlope p r < v ∧ ↑v ≤ a.expires := by
    cases he : a.expires with
    | top => exact ⟨_,lt_add_one _,le_top⟩
    | coe e =>
      rw [he,WithTop.coe_lt_coe] at hh
      exact ⟨e,hh,le_rfl⟩
  have hact := (a.future v (hsp.trans hv₁.le)).mpr hv₂
  rw [hline] at hact
  exact hv₁.not_ge ((dual_le_left h.2.2.1 v).mp (hact p (upperVertices_subset _ h.1)))

theorem forever_of_first {B : Finset Point} {s : ℝ} (a : RightAnswer B s)
    (first : ∀ p ∈ upperVertices B, a.line.1 ≤ p.1) : a.expires = ⊤ := by
  have hall (u : ℝ) (hu : s ≤ u) : u ∈ activity B a.line := by
    have hv (p : Point) (hp : p ∈ upperVertices B) : dual a.line u ≤ dual p u := by
      have he := a.active p (upperVertices_subset _ hp)
      dsimp [dual] at he ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr (first _ hp)) (sub_nonneg.mpr hu)]
    intro p hp
    have hcl : p ∈ upperClosure (upperVertices B) := by rw [upperClosure_upperVertices]; exact subset_upperClosure _ hp
    exact dual_le_on_upperClosure hv _ hcl
  cases he : a.expires with
  | top => rfl
  | coe e =>
    have ht := a.later
    rw [he,WithTop.coe_lt_coe] at ht
    have invalid := (a.future (e+1) (by linarith)).mp (hall _ (by linarith))
    rw [he,WithTop.coe_le_coe] at invalid
    linarith

/-- A linked-chain access returns the previous stored vertex, or indicates
the physical beginning. Its two cases certify finite versus infinite expiration. -/
inductive Previous (B : Finset Point) (r : Point)
  | first (least : ∀ p ∈ upperVertices B, r.1 ≤ p.1)
  | edge (p : Point) (adjacent : Adjacent (upperVertices B) p r)

theorem Previous.exists {B : Finset Point} {r : Point} (hr : r ∈ upperVertices B) :
    Nonempty (Previous B r) := by
  classical
  by_cases h : ∃ p ∈ upperVertices B, p.1 < r.1
  · let C := (vertexFinset B).filter (fun p => p.1 < r.1)
    have hn : C.Nonempty := Finset.filter_nonempty_iff.mpr (by simpa using h)
    obtain ⟨p,hp,hm⟩ := C.exists_max_image Prod.fst hn
    obtain ⟨hm',hl⟩ := Finset.mem_filter.mp hp
    refine ⟨.edge p ⟨mem_vertexFinset.mp hm',hr,hl,?_⟩⟩
    intro q hq hpq
    by_contra! hqr
    exact hpq.not_ge (hm _ (Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr hq,hqr⟩))
  · exact ⟨.first (fun p hp => le_of_not_gt (fun hh => h ⟨p,hp,hh⟩))⟩

end DCH.Kinetic

namespace DCH.Kinetic

open Envelope

/-- Package the computed neighbor endpoint as an answer record. A witness
from geometric existence identifies the line uniquely and is used only in
the proof fields. -/
def fromNeighbor {B : Finset Point} {t : ℝ} (p : Point) (hp : p ∈ B)
    (ha : RightActive B p t) (prev : Previous B p) : RightAnswer B t := by
  let a := (rightAnswer_exists B ⟨_,hp⟩ t).some
  have he := a.rightActive.unique a.stored hp ha
  let e : WithTop ℝ := match prev with | .first _ => ⊤ | .edge q _ => ↑(edgeSlope q p)
  have he' : a.expires = e := by
    cases prev with
    | first h => exact forever_of_first a (he ▸ h)
    | edge q h => exact expires_edge h a he
  exact ⟨⟨p,hp,ha.1,e,fun u hu => by simpa only [he,he'] using a.future u hu⟩,he' ▸ a.later⟩

def leftCount (B : Finset Point) (p : Point) : ℕ :=
  ((vertexFinset B).filter (fun q => q.1 < p.1)).card

theorem leftCount_lt {B : Finset Point} {p q : Point} (h : Adjacent (upperVertices B) p q) :
    leftCount B p < leftCount B q := by
  classical
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · refine ⟨p,Finset.mem_filter.mpr ⟨mem_vertexFinset.mpr h.1,h.2.2.1⟩,?_⟩
    simp
  · intro a ha; obtain ⟨hm,hl⟩ := Finset.mem_filter.mp ha
    exact Finset.mem_filter.mpr ⟨hm,hl.trans h.2.2.1⟩

@[simp] theorem fromNeighbor_line {B : Finset Point} {t : ℝ} (p : Point) (hp : p ∈ B)
    (ha : RightActive B p t) (prev : Previous B p) : (fromNeighbor p hp ha prev).line = p := rfl

structure Walk (B : Finset Point) (old : Point) (t : ℝ) where
  answer : RightAnswer B t
  arrivals : List (Point × ℝ)
  ordered : arrivals.Pairwise (fun x y => y.1.1 < x.1.1)
  begins : ∀ r ∈ arrivals, r.1.1 < old.1
  times : ∀ r ∈ arrivals, r.2 ≤ t
  evidence : ∀ r ∈ arrivals, r.1 ∈ B ∧ RightActive B r.1 r.2
  spent : arrivals.length + leftCount B answer.line ≤ leftCount B old

def Walk.step {B : Finset Point} {q p : Point} {t : ℝ} (adj : Adjacent (upperVertices B) q p)
    (tle : edgeSlope q p ≤ t) (tail : Walk B q t) : Walk B p t := by
  refine ⟨tail.answer,(q,edgeSlope q p)::tail.arrivals,
    List.pairwise_cons.mpr ⟨fun r hr => tail.begins r hr,tail.ordered⟩,?_,?_,?_,?_⟩
  · intro x hx
    rcases List.mem_cons.mp hx with rfl|h
    · exact adj.2.2.1
    · exact (tail.begins _ h).trans adj.2.2.1
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact tle
    · exact tail.times _ hr
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact ⟨upperVertices_subset _ adj.1,rightActive_edge adj⟩
    · exact tail.evidence _ hr
  · have := tail.spent
    have := leftCount_lt adj
    simp only [List.length_cons]; omega

/-- Run through the physical predecessor links of the current block's
upper chain. Each crossed edge consumes one hop; reaching the target
advances the current-time answer with no further links. -/
def walk {B : Finset Point} (prev : ∀ p ∈ upperVertices B, Previous B p)
    {s : ℝ} (a : RightAnswer B s) (t : ℝ) (forward : s ≤ t) : Walk B a.line t :=
  if h : ↑t < a.expires then ⟨a.reuse forward h,[],.nil,by simp,by simp,by simp,by simp [RightAnswer.reuse]⟩
  else match prev a.line (a.rightActive.vertex a.stored) with
  | .first least => False.elim (h (by simp [forever_of_first a least]))
  | .edge q adj =>
    let e := edgeSlope q a.line
    let hv := rightActive_edge adj
    let b := fromNeighbor q (upperVertices_subset _ adj.1) hv (prev q adj.1)
    have hb : e ≤ t := WithTop.coe_le_coe.mp
      (show (e:WithTop ℝ) ≤ ↑t by rw [← expires_edge adj a rfl]; exact le_of_not_gt h)
    Walk.step adj hb (walk prev b t hb)
termination_by leftCount B a.line
decreasing_by exact leftCount_lt adj

end DCH.Kinetic

namespace DCH.Kinetic

open Envelope

/-- Compatibility between one recorded finger hop and the lifetime scan
account. An intermediate line entered after the start is scanned entirely
before the target, except when its endpoint is exactly the target. That
final endpoint hop is the ordinary answer-change event. -/
theorem crossed_activity {B : Finset Point} {a b c : Point} {s u : ℝ}
    (incoming : Adjacent (upperVertices B) b a) (outgoing : Adjacent (upperVertices B) c b)
    (start : s < edgeSlope b a) (finish : edgeSlope c b < u) :
    (activity B b).Nonempty ∧ activity B b ⊆ Set.Ioo s u := by
  refine ⟨⟨_,(activity_edge incoming).1⟩,?_⟩
  intro t ht
  have hmin := (dual_le_right incoming.2.2.1 _).mp (ht a (upperVertices_subset _ incoming.2.1))
  have hmax := (dual_le_left outgoing.2.2.1 _).mp (ht c (upperVertices_subset _ outgoing.1))
  exact ⟨start.trans_le hmin,hmax.trans_lt finish⟩

end DCH.Kinetic
