module

public import DCH.KLevel.Heap

/-! Concrete operation trace of the two-heap sweep. Queries may change the
heap representation, and all following updates use the post-query states. -/

@[expose] public section

noncomputable section

namespace DCH.KLevel

open Cslib.Algorithms.Lean IntervalTree Envelope

def Heap.unitCost {H n} (A : Heap H n) := A.factor * logBudget n

structure Probe {H n S rank} (A : Heap H n) (s : Partition S rank) (p : State A s) where
  contacts : Contacts s
  after : State A s
  time : ℕ
  budget : time + after.potential ≤ p.potential + 2*A.unitCost

def probe {H S rank} (A : Heap H S.card) (s : Partition S rank) (p : State A s) : Probe A s p := by
  let L := A.contact p.lower (mirror s.mid)
  let U := A.contact p.upper s.mid
  have hf : (activity (s.low.image mirror) (mirror s.mid)).Nonempty :=
    (feasible_time s).imp fun _ h => h.1
  have hg : (activity s.high s.mid).Nonempty := (feasible_time s).imp fun _ h => h.2
  have hsize := s.size_groups
  have hl := A.contact_ok p.low_ok _ hf (by rw [Finset.card_image_of_injective _ group_mirror_injective]; omega)
  have hu := A.contact_ok p.high_ok _ hg (by omega)
  refine ⟨⟨L.ret.2,U.ret.2,hl.2.1,hu.2.1⟩,⟨L.ret.1,U.ret.1,hl.1,hu.1⟩,L.time+U.time,?_⟩
  change L.time + U.time + (A.potential L.ret.1 + A.potential U.ret.1) ≤ _ + _
  have hc₁ : L.time + A.potential L.ret.1 ≤ A.potential p.lower + A.unitCost := hl.2.2
  have hc₂ : U.time + A.potential U.ret.1 ≤ A.potential p.upper + A.unitCost := hu.2.2
  unfold State.potential; omega

structure Exchange {H n S rank} (A : Heap H n) (s s' : Partition S rank) (p : State A s) where
  after : State A s'
  time : ℕ
  budget : time + after.potential ≤ p.potential + 2*A.unitCost

theorem image_mirror_erase (B : Finset Point) (a : Point) :
    (B.erase a).image mirror = (B.image mirror).erase (mirror a) := by
  ext p
  simp only [Finset.mem_image,Finset.mem_erase]
  constructor
  · rintro ⟨q,⟨hne,hm⟩,rfl⟩
    exact ⟨fun e => hne (group_mirror_injective e),q,hm,rfl⟩
  · rintro ⟨hne,q,hm,rfl⟩
    exact ⟨q,⟨fun e => hne (congrArg mirror e),hm⟩,rfl⟩

def exchange {H S rank} (A : Heap H S.card) (s : Partition S rank) (g : Simple S) (t : ℝ)
    (he : s.expires = ↑t) (hit : s.Hit t) (p : State A s) : Exchange A s (s.next g t he hit) p := by
  have hsize := s.size_groups
  cases hit with
  | below a ha he' =>
    let D := A.del p.lower (mirror a)
    let I := A.add D.ret (mirror s.mid)
    have hs : (s.low.image mirror).card = s.low.card := Finset.card_image_of_injective _ group_mirror_injective
    have hm := Finset.mem_image_of_mem mirror ha
    obtain ⟨hr,hc⟩ := A.del_ok p.low_ok _ hm (by omega)
    have hn : mirror s.mid ∉ (s.low.image mirror).erase (mirror a) := by
      intro h
      obtain ⟨b,hb,hb'⟩ := Finset.mem_image.mp (Finset.mem_erase.mp h).2
      exact s.mid_not_low (group_mirror_injective hb' ▸ hb)
    obtain ⟨hi,ht⟩ := A.add_ok hr _ hn (by rw [Finset.card_erase_of_mem hm,hs]; omega)
    refine ⟨⟨I.ret,p.upper,?_,p.high_ok⟩,D.time+I.time,?_⟩
    · change A.rep I.ret ((insert s.mid (s.low.erase a)).image mirror)
      simpa only [Finset.image_insert,image_mirror_erase] using hi
    · change D.time+I.time+(A.potential I.ret+A.potential p.upper) ≤
        A.potential p.lower+A.potential p.upper+2*A.unitCost
      change D.time+A.potential D.ret ≤ A.potential p.lower+A.unitCost at hc
      change I.time+A.potential I.ret ≤ A.potential D.ret+A.unitCost at ht
      omega
  | above a ha he' =>
    let D := A.del p.upper a
    let I := A.add D.ret s.mid
    obtain ⟨hr,hc⟩ := A.del_ok p.high_ok a ha (by omega)
    obtain ⟨hi,ht⟩ := A.add_ok hr _ (fun h => s.mid_not_high (Finset.mem_erase.mp h).2)
      (by rw [Finset.card_erase_of_mem ha]; omega)
    refine ⟨⟨p.lower,I.ret,p.low_ok,hi⟩,D.time+I.time,?_⟩
    change D.time+I.time+(A.potential p.lower+A.potential I.ret) ≤
      A.potential p.lower+A.potential p.upper+2*A.unitCost
    change D.time+A.potential D.ret ≤ A.potential p.upper+A.unitCost at hc
    change I.time+A.potential I.ret ≤ A.potential D.ret+A.unitCost at ht
    omega

/-- Direct work outside the two heaps consists of reflecting endpoints,
computing at most two intersections, comparing times and emitting the piece. -/
def sweepUnit {H n} (A : Heap H n) := 4*A.unitCost+32

structure Output {H n S rank} (A : Heap H n) (s : Partition S rank) (p : State A s) where
  pieces : List Segment
  time : ℕ
  valid : Enumeration S rank s.start s.mid pieces
  budget : time ≤ p.potential + pieces.length * sweepUnit A

def lastOutput {H S rank} {A : Heap H S.card} {s : Partition S rank} {p : State A s}
    (Q : Probe A s p) (ht : s.expires = ⊤) : Output A s p :=
  ⟨[⟨s.mid,s.start,⊤⟩],Q.time+32,.last s.start s.mid (fun t hl => s.atRank t hl (by simp [ht])),by
    have hc := Q.budget
    simp [sweepUnit]
    omega⟩

def crossOutput {H S rank} {A : Heap H S.card} {s : Partition S rank} {p : State A s}
    (simple : Simple S) (Q : Probe A s p) (t : ℝ) (ht : s.expires = ↑t) (hit : s.Hit t)
    (E : Exchange A s (s.next simple t ht hit) Q.after)
    (tail : Output A (s.next simple t ht hit) E.after) : Output A s p :=
  ⟨⟨s.mid,s.start,↑t⟩::tail.pieces,Q.time+E.time+32+tail.time,by
    apply Enumeration.cross _ _ _ _ _ hit.progress (s.next_line_ne simple t ht hit).symm
    · exact fun x hl hx => s.atRank x hl (by simpa [ht] using hx)
    · simpa using tail.valid,
   by
    have h₁ := Q.budget
    have h₂ := E.budget
    have h₃ := tail.budget
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    unfold sweepUnit at h₃ ⊢
    omega⟩

def run {H S rank} (A : Heap H S.card) (simple : Simple S) (s : Partition S rank) (p : State A s) :
    Output A s p :=
  let Q := probe A s p
  match chooseEvent s Q.contacts with
  | .last ht => lastOutput Q ht
  | .cross t ht hit =>
    let E := exchange A s simple t ht hit Q.after
    crossOutput simple Q t ht hit E (run A simple (s.next simple t ht hit) E.after)
termination_by (remaining S s.start).card
decreasing_by simp only [Partition.next_start]; apply fewer; assumption

end DCH.KLevel
