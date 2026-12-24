module

public import DCH.Merger.CandidateTable
import Mathlib.Tactic

/-! Absolute edge ranks from the protected splitter itself. An inclusive
candidate slice records the exact earlier and later columns. Trimming
preserves these guards and the pivot index locates both incident edges. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set Overlay OracleArray
variable {S : Finset Point}
local notation "L" => UpperChain S
local notation "Row" => SiteInput S

/-- The physical offset in the shared candidate table and its two
horizontal guards. Neither guard depends on a numerical rank search. -/
structure CandidateFrame (t : CandidateTable S) (p q : Point) (s : Slice (SiteInput S)) : Prop where
  backing : s.data = t.data
  earlier : ∀ i (hi : i < (UpperChain S).length), i < s.first → L[i].1 < p.1
  later : ∀ i (hi : i < (UpperChain S).length), s.past ≤ i → q.1 < L[i].1

namespace CandidateFrame
variable {t : CandidateTable S} {p q : Point} {s : Slice (SiteInput S)}
set_option autoImplicit false

theorem start (t : CandidateTable S) (arr : ColumnArray L) (p q : Point) (width : p.1 ≤ q.1)
    (lo : arr.Valid p.1) (hi : arr.Valid q.1) : CandidateFrame t p q (t.interval arr p q).handle := by
  refine ⟨rfl,fun i h before => (CandidateTable.firstInclusive_before arr lo i h).mpr before,?_⟩
  intro i h after
  exact lt_of_not_ge (fun bad => after.not_gt (((arr.right p.1).before_after (arr.valid_right lo hi width) i h).mp bad))

theorem at_point {t : CandidateTable S} {s : Slice (SiteInput S)} (eq : s.data = t.data) (i : ℕ) (hi : i < s.size) :
    ∃ h : s.first+i < (UpperChain S).length, (s.get i hi).p = L[s.first+i] := by
  have bound : s.first+i < s.data.size := by have := s.bound; unfold Slice.size at hi; omega
  have idx : s.first+i < t.data.size := eq ▸ bound
  refine ⟨t.size ▸ idx,?_⟩
  unfold Slice.get
  simp only [eq]
  exact t.point _ idx

theorem ssplit (frame : CandidateFrame t p q s) (i : ℕ) (hi : i < s.size) :
    let v := (s.get i hi).p
    CandidateFrame t p v (s.left (i+1) hi) ∧ CandidateFrame t v q (s.right (i+1) hi) := by
  obtain ⟨idx,eq⟩ := at_point frame.backing i hi
  dsimp only
  constructor
  · refine ⟨frame.backing,?_,?_⟩
    · intro j hj h; exact frame.earlier j hj (by simpa [Slice.left,Slice.sub] using h)
    · intro j hj h
      change s.first+(i+1) ≤ j at h
      exact eq ▸ (upperChain_increasing S).rel_getElem_of_lt idx hj (by omega)
  · refine ⟨frame.backing,?_,?_⟩
    · intro j hj h
      change j < s.first+(i+1-1) at h
      exact eq ▸ (upperChain_increasing S).rel_getElem_of_lt hj idx (by omega)
    · intro j hj h
      change s.first+s.size ≤ j at h
      have ord := s.order
      unfold Slice.size at h
      exact frame.later j hj (by omega)

private theorem upperAux (s : Slice (SiteInput S)) (p : Point) (x : ℝ) (backing : s.data = t.data)
    (before : ∀ i (hi : i < (UpperChain S).length), i < s.first → L[i].1 < p.1)
    (after : ∀ i (hi : i < (UpperChain S).length), s.past ≤ i → x < L[i].1) :
    CandidateFrame t p (x,0) (trimSlice .high x s).1 := by
  rw [trimSlice]
  split
  next ne =>
    split
    next ok => exact ⟨backing,before,after⟩
    next bad =>
      let small := TrimSide.shorten .high s ne
      apply upperAux small p x backing
      · intro i hi h
        exact before i hi (by simpa [small,TrimSide.shorten,Slice.sub] using h)
      · intro i hi h
        obtain ⟨idx,eq⟩ := at_point backing (s.size-1) (by omega)
        have lo : x < (L[s.first+(s.size-1)]'idx).1 := by
          rw [←eq]; exact lt_of_not_ge bad
        have cut : s.first+(s.size-1) ≤ i := h
        rcases cut.lt_or_eq with lt|same
        · exact lo.trans ((upperChain_increasing S).rel_getElem_of_lt idx hi lt)
        · subst i; exact lo
  next => exact ⟨backing,before,after⟩
termination_by s.size
decreasing_by have := TrimSide.shorten_size .high s (by assumption); omega

private theorem lowerAux (s : Slice (SiteInput S)) (x : ℝ) (q : Point) (backing : s.data = t.data)
    (before : ∀ i (hi : i < (UpperChain S).length), i < s.first → L[i].1 < x)
    (after : ∀ i (hi : i < (UpperChain S).length), s.past ≤ i → q.1 < L[i].1) :
    CandidateFrame t (x,0) q (trimSlice .low x s).1 := by
  rw [trimSlice]
  split
  next ne =>
    split
    next ok => exact ⟨backing,before,after⟩
    next bad =>
      let small := TrimSide.shorten .low s ne
      apply lowerAux small x q backing
      · intro i hi h
        obtain ⟨idx,eq⟩ := at_point backing 0 ne
        have lo : L[s.first+0].1 < x := by rw [←eq]; exact lt_of_not_ge bad
        have cut : i < s.first+1 := h
        rcases lt_or_eq_of_le (show i ≤ s.first+0 by omega) with lt|same
        · exact ((upperChain_increasing S).rel_getElem_of_lt hi idx lt).trans lo
        · subst i; exact lo
      · intro i hi h
        change s.first+s.size ≤ i at h
        have ord := s.order
        unfold Slice.size at h
        exact after i hi (by omega)
  next => exact ⟨backing,before,after⟩
termination_by s.size
decreasing_by have := TrimSide.shorten_size .low s (by assumption); omega

theorem trimHigh {s : Slice (SiteInput S)} (frame : CandidateFrame t p q s) (x : Point) (h : x.1 ≤ q.1) :
    CandidateFrame t p x (trimSlice .high x.1 s).1 :=
  let f := upperAux s p x.1 frame.backing frame.earlier (fun i hi k => h.trans_lt (frame.later i hi k))
  ⟨f.backing,f.earlier,f.later⟩

theorem trimLow {s : Slice (SiteInput S)} (frame : CandidateFrame t p q s) (x : Point) (h : p.1 ≤ x.1) :
    CandidateFrame t x q (trimSlice .low x.1 s).1 :=
  let f := lowerAux s x.1 q frame.backing (fun i hi k => (frame.earlier i hi k).trans_le h) frame.later
  ⟨f.backing,f.earlier,f.later⟩

theorem between (frame : CandidateFrame t p q s) (rows : SliceRows p q s)
    (i : ℕ) (h : s.first ≤ i) (k : i < s.past) : ∃ hi : i < (UpperChain S).length, L[i].1 ∈ Icc p.1 q.1 := by
  have bound : i-s.first < s.size := by unfold Slice.size; omega
  obtain ⟨hi,eq⟩ := at_point frame.backing (i-s.first) bound
  have mem := rows.contained (s.get (i-s.first) bound) (by rw [←s.atIndex]; apply List.getElem_mem)
  rw [eq] at mem
  simpa only [Nat.add_sub_of_le h] using (show ∃ hi : s.first+(i-s.first) < (UpperChain S).length,
    L[s.first+(i-s.first)].1 ∈ Icc p.1 q.1 from ⟨hi,mem⟩)

private theorem rank_unique (a : ColumnArray L) (x : ℝ) (valid : a.Valid x) (j : ℕ) (bound : j ≤ (UpperChain S).length)
    (spec : ∀ i (hi : i < (UpperChain S).length), i < j ↔ L[i].1 ≤ x) : j = a.index x := by
  have lim := (a.index_bounds x).2.trans a.keys.bounded
  have bn : a.index x ≤ (UpperChain S).length := by simpa [a.keys_eq] using lim
  rcases lt_trichotomy j (a.index x) with lt|eq|gt
  · exact ((lt_irrefl j) ((spec j (lt.trans_le bn)).mpr ((a.before_after valid j _).mpr lt))).elim
  · exact eq
  · exact ((lt_irrefl _) ((a.before_after valid _ (gt.trans_le bound)).mp ((spec _ _).mp gt))).elim

theorem past_rank (frame : CandidateFrame t p q s) (rows : SliceRows p q s) (width : p.1 ≤ q.1)
    (a : ColumnArray L) (valid : a.Valid q.1) : s.past = a.index q.1 := by
  apply rank_unique a _ valid _ (t.size ▸ frame.backing ▸ s.bound)
  intro i hi
  constructor
  · intro lt
    rcases lt_or_ge i s.first with h|h
    · exact (frame.earlier i hi h).le.trans width
    · exact (frame.between rows i h lt).choose_spec.2
  · exact fun le => lt_of_not_ge (fun h => (frame.later i hi h).not_ge le)

theorem first_rank (frame : CandidateFrame t p q s) (rows : SliceRows p q s) (width : p.1 ≤ q.1)
    (a : ColumnArray L) (valid : a.Valid p.1) (no : ∀ v ∈ upperVertices S, v.1 ≠ p.1) :
    s.first = a.index p.1 := by
  apply rank_unique a _ valid _ (t.size ▸ frame.backing ▸ s.order.trans s.bound)
  intro i hi
  constructor
  · exact fun lt => (frame.earlier i hi lt).le
  · intro le
    by_contra! h
    rcases lt_or_ge i s.past with k|k
    · have lower := (frame.between rows i h k).choose_spec.1
      exact no _ (mem_upperChain.mp (List.getElem_mem hi)) (le.antisymm lower)
    · exact (width.trans_lt (frame.later i hi k)).not_ge le

end CandidateFrame
end DCH.Merger
