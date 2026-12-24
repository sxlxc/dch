module

public import DCH.KLevel.Contact
public import DCH.KLevel.Init

/-! Enumeration to the unbounded rightmost segment. A finite set of
potential crossing times is used exclusively as a termination proof. -/

@[expose] public section

noncomputable section

namespace DCH.KLevel

def remaining (S : Finset Point) (l : Option ℝ) : Finset ℝ := by
  classical
  exact ((S ×ˢ S).image (fun p => edgeSlope p.1 p.2)).filter (Past l)

theorem fewer {S rank} {s : Partition S rank} {t : ℝ} (hit : s.Hit t) :
    (remaining S (some t)).card < (remaining S s.start).card := by
  classical
  apply Finset.card_lt_card
  apply (Finset.ssubset_iff_of_subset ?_).mpr
  · refine ⟨t,?_,by simp [remaining,Past]⟩
    obtain ⟨a,ha,b,hb,he⟩ := hit.stored
    exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨ha,hb⟩,he⟩,hit.progress⟩
  · intro x hx
    obtain ⟨hm,hx⟩ := Finset.mem_filter.mp hx
    apply Finset.mem_filter.mpr ⟨hm,?_⟩
    have hp := hit.progress
    cases hstart : s.start with
    | none => trivial
    | some v =>
      rw [hstart] at hp
      exact (show v<t from hp).trans hx

structure Segment where
  line : Point
  left : Option ℝ
  right : WithTop ℝ

def Segment.contains (p : Segment) (t : ℝ) : Prop := ClosedPast p.left t ∧ ↑t ≤ p.right

/-- Each invocation reads the two heap contacts. The emitted piece is one
maximal interval and a crossing changes precisely one of the two heaps. -/
def sweep {S rank} (simple : Simple S) (oracle : (s : Partition S rank) → Contacts s)
    (s : Partition S rank) : List Segment :=
  match chooseEvent s (oracle s) with
  | .last _ => [⟨s.mid,s.start,⊤⟩]
  | .cross t ht hit => ⟨s.mid,s.start,↑t⟩ :: sweep simple oracle (s.next simple t ht hit)
termination_by (remaining S s.start).card
decreasing_by simp only [Partition.next_start]; apply fewer; assumption

/-- Consecutive records have distinct support lines and contiguous domains.
Every recorded line has the required rank throughout its closed segment. -/
inductive Enumeration (S : Finset Point) (rank : ℕ) : Option ℝ → Point → List Segment → Prop where
  | last (l p) (valid : ∀ t, ClosedPast l t → Partition.AtRank S rank p t) :
      Enumeration S rank l p [⟨p,l,⊤⟩]
  | cross (l p t q tail) (later : Past l t) (change : p ≠ q)
      (valid : ∀ x, ClosedPast l x → x ≤ t → Partition.AtRank S rank p x)
      (more : Enumeration S rank (some t) q tail) :
      Enumeration S rank l p (⟨p,l,↑t⟩::tail)

theorem sweep_correct {S rank} (simple : Simple S) (oracle : (s : Partition S rank) → Contacts s)
    (s : Partition S rank) : Enumeration S rank s.start s.mid (sweep simple oracle s) := by
  rw [sweep]
  split
  next h _ =>
    apply Enumeration.last
    intro t hl
    exact s.atRank t hl (by simp [h])
  next t ht hit _ =>
    apply Enumeration.cross _ _ _ _ _ hit.progress (s.next_line_ne simple t ht hit).symm
    · intro x hl hx
      exact s.atRank x hl (by simpa [ht] using hx)
    · simpa using sweep_correct simple oracle (s.next simple t ht hit)
termination_by (remaining S s.start).card
decreasing_by simp only [Partition.next_start]; apply fewer; assumption

theorem Enumeration.covers {S rank l p ps} (h : Enumeration S rank l p ps) {t} (ht : ClosedPast l t) :
    ∃ seg ∈ ps, seg.contains t ∧ Partition.AtRank S rank seg.line t := by
  induction h with
  | last l p valid => exact ⟨⟨p,l,⊤⟩,by simp,⟨ht,le_top⟩,valid _ ht⟩
  | cross l p z q tail later change valid more ih =>
    by_cases htz : t ≤ z
    · exact ⟨_,List.mem_cons_self,⟨ht,WithTop.coe_le_coe.mpr htz⟩,valid _ ht htz⟩
    · obtain ⟨seg,hm,hs,hr⟩ := ih (le_of_not_ge htz)
      exact ⟨seg,List.mem_cons_of_mem _ hm,hs,hr⟩

end DCH.KLevel
