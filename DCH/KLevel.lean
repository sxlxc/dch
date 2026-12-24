module

public import DCH.KLevel.Run

/-! Section 2.3's output-sensitive k-level computation. The rank parameter
is zero-based, so rank zero produces the lower envelope. -/

@[expose] public section

noncomputable section

namespace DCH.KLevel

open Cslib.Algorithms.Lean

def initialLow (S : Finset Point) (rank : ℕ) := ((leftList S).take rank).map mirror
def initialHigh (S : Finset Point) (rank : ℕ) := (leftList S).drop (rank+1)

structure Start {H : Type} {S : Finset Point} {rank : ℕ} (A : Heap H S.card) (hr : rank < S.card) where
  state : State A (initial S rank hr)
  time : ℕ
  budget : time + state.potential ≤ 2*A.potential A.empty + S.card*A.unitCost

def buildInitial {H : Type} {S : Finset Point} {rank : ℕ} (A : Heap H S.card) (hr : rank < S.card) : Start A hr := by
  let lower := initialLow S rank
  let upper := initialHigh S rank
  obtain ⟨hperm,_,_⟩ := leftList_spec S
  have hl : (leftList S).length = S.card := by simpa using hperm.length_eq
  have hn := hperm.nodup_iff.mpr S.nodup_toList
  have lowlen : lower.length = rank := by simp [lower,initialLow,hl,min_eq_left hr.le]
  have highlen : upper.length = S.card-(rank+1) := by simp [upper,initialHigh,hl]
  have hsum : lower.length+upper.length ≤ S.card := by omega
  let L := A.build A.empty lower
  let U := A.build A.empty upper
  obtain ⟨hlr,hlc⟩ := A.build_ok lower A.empty_ok (List.Nodup.map group_mirror_injective hn.take)
    (by simp) (by simp; omega)
  obtain ⟨hur,huc⟩ := A.build_ok upper A.empty_ok hn.drop (by simp) (by simp; omega)
  refine ⟨⟨L.ret,U.ret,?_,?_⟩,L.time+U.time,?_⟩
  · change A.rep L.ret (((leftList S).take rank).toFinset.image mirror)
    have he : lower.toFinset = ((leftList S).take rank).toFinset.image mirror := by
      ext p
      simp only [lower,initialLow,List.mem_toFinset,List.mem_map,Finset.mem_image]
    rw [←he]; exact Finset.empty_union lower.toFinset ▸ hlr
  · change A.rep U.ret ((leftList S).drop (rank+1)).toFinset
    exact Finset.empty_union upper.toFinset ▸ hur
  · change L.time+A.potential L.ret ≤ A.potential A.empty+lower.length*A.unitCost at hlc
    change U.time+A.potential U.ret ≤ A.potential A.empty+upper.length*A.unitCost at huc
    change L.time+U.time+(A.potential L.ret + A.potential U.ret) ≤ _
    have hm := Nat.mul_le_mul_right A.unitCost hsum
    rw [Nat.add_mul] at hm
    omega

/-- Initial sorting compares lexicographic slope/intercept keys. The input
and sorted output are traversed to split the lists and populate both heaps. -/
def compute {H : Type} (S : Finset Point) (rank : ℕ) (hr : rank < S.card)
    (simple : Simple S) (A : Heap H S.card) : TimeM ℕ (List Segment) :=
  let B := buildInitial A hr
  let R := run A simple (initial S rank hr) B.state
  ⟨R.pieces,8*(sortedKeys S).time+12*S.card+B.time+R.time⟩

theorem compute_spec {H : Type} (S : Finset Point) (rank : ℕ) (hr : rank < S.card)
    (simple : Simple S) (A : Heap H S.card) :
    let result := compute S rank hr simple A
    (∃ p, Enumeration S rank none p result.ret) ∧
    result.time ≤ 2*A.potential A.empty + (4*A.factor+32)*(S.card+result.ret.length)*logBudget S.card := by
  let B := buildInitial A hr
  let R := run A simple (initial S rank hr) B.state
  refine ⟨⟨_,by simpa [compute,R,B] using R.valid⟩,?_⟩
  change 8*(sortedKeys S).time+12*S.card+B.time+R.time ≤ _ + _*(S.card+R.pieces.length)*_
  have hs := (leftList_spec S).2.2
  have hb := B.budget
  have hrun := R.budget
  have hlog : Nat.clog 2 S.card ≤ logBudget S.card :=
    (Nat.clog_mono_right 2 (Nat.le_succ S.card)).trans (Nat.le_add_left _ 1)
  have hsort := hs.trans (Nat.mul_le_mul_left S.card hlog)
  have hpos : 1 ≤ logBudget S.card := by unfold logBudget; omega
  have h₁ := Nat.mul_le_mul_left S.card hpos
  have h₂ := Nat.mul_le_mul_left R.pieces.length hpos
  simp only [Nat.mul_one] at h₁ h₂
  unfold sweepUnit Heap.unitCost at hrun
  unfold Heap.unitCost at hb
  nlinarith [Nat.zero_le (A.factor*S.card*logBudget S.card)]

end DCH.KLevel

namespace DCH

open KLevel

/-- Section 2.3. Every nonvertical arrangement without triple crossings is
enumerated in output-sensitive time using logarithmic amortized insert,
delete, and right-contact queries. The bound includes both initial heaps,
sorting, the unbounded rays, and all m output pieces. -/
theorem kLevel_sweep {H : Type} (S : Finset Point) (k : ℕ) (hk : 1 ≤ k) (hkn : k ≤ S.card)
    (simple : Simple S) (A : Heap H S.card) :
    let result := compute S (k-1) (by omega) simple A
    (∃ p, Enumeration S (k-1) none p result.ret) ∧
    (∀ t : ℝ, ∃ segment ∈ result.ret, segment.contains t ∧ Partition.AtRank S (k-1) segment.line t) ∧
    result.time ≤ 2*A.potential A.empty + (4*A.factor+32)*(S.card+result.ret.length)*logBudget S.card := by
  obtain ⟨⟨p,hp⟩,ht⟩ := compute_spec S (k-1) (by omega) simple A
  exact ⟨⟨p,hp⟩,fun _ => hp.covers trivial,ht⟩

end DCH
