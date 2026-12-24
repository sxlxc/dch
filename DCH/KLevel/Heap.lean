module

public import DCH.KLevel.Sweep

/-! The event sweep on persistent dynamic envelope states. Capacities bound
both heaps throughout. Contact and update costs carry actual time plus
the change of a common nonnegative potential. -/

@[expose] public section

noncomputable section

namespace DCH.KLevel

open Cslib.Algorithms.Lean IntervalTree Envelope

theorem group_mirror_injective : Function.Injective mirror := Function.LeftInverse.injective mirror_mirror

theorem mirror_dual (p : Point) (t : ℝ) : dual (mirror p) t = -dual p t := by
  dsimp [dual,mirror]; ring

theorem feasible_time {S rank} (s : Partition S rank) :
    ∃ t, t ∈ activity (s.low.image mirror) (mirror s.mid) ∧ t ∈ activity s.high s.mid := by
  have realize {a b : Point} (h : RightOrder s.start a b) :
      ∀ᶠ t : ℝ in (match s.start with | none => Filter.atBot | some x => nhdsWithin x (Set.Ioi x)),
        dual a t ≤ dual b t := by
    cases hl : s.start with
    | none =>
      rw [hl] at h
      rcases h with h | ⟨hs,h⟩
      · exact (Filter.eventually_le_atBot (edgeSlope b a)).mono (fun t ht => (dual_le_left h t).mpr ht)
      · apply Filter.Eventually.of_forall
        intro t; dsimp [dual]; rw [hs]; linarith
    | some u =>
      rw [hl] at h
      rcases h with lt | ⟨he,hs⟩
      · have hopen : IsOpen {t | dual a t < dual b t} := isOpen_lt (by unfold dual; fun_prop) (by unfold dual; fun_prop)
        exact (Filter.Eventually.filter_mono nhdsWithin_le_nhds (hopen.mem_nhds lt)).mono (fun _ ht => ht.le)
      · apply Filter.Eventually.mono self_mem_nhdsWithin
        intro t ht
        change u < t at ht
        dsimp [dual] at he ⊢
        nlinarith [mul_nonneg (sub_nonneg.mpr hs.le) (sub_nonneg.mpr ht.le)]
  let f : Filter ℝ := match s.start with | none => Filter.atBot | some x => nhdsWithin x (Set.Ioi x)
  have : f.NeBot := by dsimp [f]; split <;> infer_instance
  have hh : ∀ᶠ t in f, (∀ a ∈ s.low, dual a t ≤ dual s.mid t) ∧ ∀ a ∈ s.high, dual s.mid t ≤ dual a t :=
    (s.low.eventually_all.mpr (fun a ha => realize (s.before a ha))).and
      (s.high.eventually_all.mpr (fun a ha => realize (s.after a ha)))
  obtain ⟨t,lo,hi⟩ := hh.exists
  refine ⟨t,?_,hi⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp ha
  simpa [mirror_dual] using lo b hb

/-- Potential-based form of the dynamic structure's operation contract.
Contact queries need correctness only at a feasible point of the envelope. -/
structure Heap (H : Type) (n : ℕ) where
  rep : H → Finset Point → Prop
  potential : H → ℕ
  empty : H
  empty_ok : rep empty ∅
  factor : ℕ
  add : H → Point → TimeM ℕ H
  del : H → Point → TimeM ℕ H
  contact : H → Point → TimeM ℕ (H × Option Point)
  add_ok : ∀ {h B}, rep h B → ∀ p, p ∉ B → B.card < n →
    rep (add h p).ret (insert p B) ∧
      (add h p).time + potential (add h p).ret ≤ potential h + factor*logBudget n
  del_ok : ∀ {h B}, rep h B → ∀ p ∈ B, B.card ≤ n →
    rep (del h p).ret (B.erase p) ∧
      (del h p).time + potential (del h p).ret ≤ potential h + factor*logBudget n
  contact_ok : ∀ {h B}, rep h B → ∀ p, (activity B p).Nonempty → B.card ≤ n →
    let a := contact h p
    rep a.ret.1 B ∧ BoundAnswer B p a.ret.2 ∧
      a.time + potential a.ret.1 ≤ potential h + factor*logBudget n

def Heap.build {H n} (A : Heap H n) (h : H) : List Point → TimeM ℕ H
  | [] => pure h
  | p::ps => do let h' ← A.add h p; A.build h' ps

theorem Heap.build_ok {H n} (A : Heap H n) (l : List Point) {h B}
    (ok : A.rep h B) (nd : l.Nodup) (fresh : ∀ p ∈ l, p ∉ B) (cap : B.card + l.length ≤ n) :
    A.rep (A.build h l).ret (B ∪ l.toFinset) ∧
    (A.build h l).time + A.potential (A.build h l).ret ≤ A.potential h + l.length*(A.factor*logBudget n) := by
  induction l generalizing h B with
  | nil => simpa [build] using ok
  | cons p ps ih =>
    obtain ⟨hnd,hrest⟩ := List.nodup_cons.mp nd
    have hp := fresh p (by simp)
    simp only [List.length_cons] at cap
    obtain ⟨hi,hc⟩ := A.add_ok ok p hp (by omega)
    obtain ⟨hr,ht⟩ := ih hi hrest (by
      intro x hx; simp only [Finset.mem_insert,not_or]
      exact ⟨fun e => hnd (e ▸ hx),fresh x (by simp [hx])⟩) (by rw [Finset.card_insert_of_notMem hp]; omega)
    refine ⟨by simpa [build,Finset.union_insert] using hr,?_⟩
    simp only [build,TimeM.time_bind,TimeM.ret_bind,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

structure State {H n S rank} (A : Heap H n) (s : Partition S rank) where
  lower : H
  upper : H
  low_ok : A.rep lower (s.low.image mirror)
  high_ok : A.rep upper s.high

def State.potential {H n S rank} {A : Heap H n} {s : Partition S rank} (p : State A s) :=
  A.potential p.lower + A.potential p.upper

theorem Partition.size_groups {S rank} (s : Partition S rank) : s.low.card + s.high.card + 1 = S.card := by
  have hs : S = insert s.mid (s.low ∪ s.high) := by
    ext p
    rw [s.cover]
    simp only [Finset.mem_insert,Finset.mem_union]
    tauto
  have hn : s.mid ∉ s.low ∪ s.high := by simpa using And.intro s.mid_not_low s.mid_not_high
  simpa [Finset.card_insert_of_notMem hn,Finset.card_union_of_disjoint s.apart] using (congrArg Finset.card hs).symm

end DCH.KLevel
