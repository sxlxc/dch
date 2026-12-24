module

public import DCH.Merger.StoredCandidates
import Mathlib.Tactic

/-! Inclusive split and endpoint trimming of a shared inner-chain array. -/

@[expose] public section
noncomputable section
namespace DCH.Merger
open Set OracleArray
open scoped Classical

variable {S : Finset Point}
local notation "Row" => SiteInput S

namespace SliceRows

theorem split {p q : Point} {s : Slice Row} (h : SliceRows p q s) {i : ℕ} (hi : i < s.size) :
    let v := (s.get i hi).p
    SliceRows p v (s.left (i+1) hi) ∧ SliceRows v q (s.right (i+1) hi) := by
  let K := s.items.map (fun a => a.p.1)
  have ord : K.Pairwise (· < ·) := List.pairwise_map.mpr h.ordered
  have idx : i < K.length := by simpa [K] using hi
  have key : K[i]=(s.get i hi).p.1 := by simp only [K,List.getElem_map,s.atIndex i hi]
  have mem : s.get i hi ∈ s.items := by rw [←s.atIndex i hi]; apply List.getElem_mem
  have extent := h.contained _ mem
  have left (w : Row) : w ∈ s.items.take (i+1) ↔ w ∈ s.items ∧ w.p.1 ≤ (s.get i hi).p.1 := by
    constructor
    · intro hv
      have hk : w.p.1 ∈ K.take (i+1) := by
        rw [←List.map_take]; exact List.mem_map_of_mem hv
      exact ⟨List.mem_of_mem_take hv,key ▸ ((take_through ord idx _).mp hk).2⟩
    · rintro ⟨hw,le⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hw
      apply List.mem_take_iff_getElem.mpr
      have bound : j ≤ i := by
        by_contra! bad
        have := h.ordered.rel_getElem_of_lt (by simpa using hi) hj bad
        rw [s.atIndex i hi] at this
        exact this.not_ge le
      exact ⟨j,by omega,rfl⟩
  have right (w : Row) : w ∈ s.items.drop i ↔ w ∈ s.items ∧ (s.get i hi).p.1 ≤ w.p.1 := by
    constructor
    · intro hv
      have hk : w.p.1 ∈ K.drop i := by
        rw [←List.map_drop]; exact List.mem_map_of_mem hv
      exact ⟨(List.drop_sublist ..).subset hv,key ▸ ((drop_from ord idx _).mp hk).2⟩
    · rintro ⟨hw,le⟩
      obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hw
      have bound : i ≤ j := by
        by_contra! bad
        have := h.ordered.rel_getElem_of_lt hj (by simpa using hi) bad
        rw [s.atIndex i hi] at this
        exact this.not_ge le
      exact List.mem_drop_iff_getElem.mpr ⟨j-i,by omega,by simp [Nat.add_sub_of_le bound]⟩
  dsimp only
  constructor
  · refine ⟨?_,?_,?_⟩
    · simpa using h.ordered.sublist (List.take_sublist (i+1) s.items)
    · intro v hv
      obtain ⟨mem,le⟩ := (left v).mp (by simpa using hv)
      exact ⟨(h.contained _ mem).1,le⟩
    · intro z hz range
      obtain ⟨w,hw,eq⟩ := h.complete _ hz ⟨range.1,range.2.trans extent.2⟩
      exact ⟨w,by simpa using (left _).mpr ⟨hw,eq ▸ range.2⟩,eq⟩
  · refine ⟨?_,?_,?_⟩
    · simpa using h.ordered.sublist (List.drop_sublist i s.items)
    · intro v hv
      obtain ⟨mem,le⟩ := (right v).mp (by simpa using hv)
      exact ⟨le,(h.contained _ mem).2⟩
    · intro z hz range
      obtain ⟨w,hw,eq⟩ := h.complete _ hz ⟨extent.1.trans range.1,range.2⟩
      exact ⟨w,by simpa using (right _).mpr ⟨hw,eq ▸ range.1⟩,eq⟩

end SliceRows

namespace TrimSide

def endpoint (dir : TrimSide) (s : Slice Row) (nonempty : 0 < s.size) : Row :=
  match dir with
  | .low => s.get 0 nonempty
  | .high => s.get (s.size-1) (by omega)

def shorten (dir : TrimSide) (s : Slice Row) (nonempty : 0 < s.size) : Slice Row :=
  match dir with
  | .low => s.sub 1 s.size nonempty le_rfl
  | .high => s.sub 0 (s.size-1) (by omega) (by omega)

theorem shorten_size (dir : TrimSide) (s : Slice Row) (ne : 0 < s.size) :
    (dir.shorten s ne).size + 1 = s.size := by cases dir <;> simp [shorten] <;> omega

theorem decompose (dir : TrimSide) (s : Slice Row) (ne : 0 < s.size) :
    s.items = match dir with
      | .low => dir.endpoint s ne :: (dir.shorten s ne).items
      | .high => (dir.shorten s ne).items ++ [dir.endpoint s ne] := by
  cases dir with
  | low =>
    simp only [endpoint,shorten,Slice.sub_items]
    have idx : 0 < s.items.length := by simpa using ne
    rw [List.take_of_length_le (by simp),←s.atIndex 0 ne]
    exact (show s.items = s.items.drop 0 by simp).trans (s.items.drop_eq_getElem_cons idx)
  | high =>
    simp only [endpoint,shorten,Slice.sub_items,List.drop_zero,Nat.sub_zero]
    have hi : s.size-1 < s.items.length := by simp; omega
    rw [←s.atIndex (s.size-1) (by omega),←List.take_succ_eq_append_getElem hi]
    simp [Nat.sub_add_cancel ne]

end TrimSide

def trimSlice (dir : TrimSide) (cut : ℝ) (s : Slice Row) : Slice Row × ℕ :=
  if ne : 0 < s.size then
    if dir.ok cut (dir.endpoint s ne).p.1 then (s,1) else
      let next := trimSlice dir cut (dir.shorten s ne)
      (next.1,next.2+1)
  else (s,1)
termination_by s.size
decreasing_by have := dir.shorten_size s ne; omega

theorem trimSlice_spec (dir : TrimSide) (cut : ℝ) (s : Slice Row)
    (ord : s.items.Pairwise (fun a b => a.p.1 < b.p.1)) :
    let t := (trimSlice dir cut s).1
    let k := (trimSlice dir cut s).2
    k+t.size=s.size+1 ∧ t.items.Sublist s.items ∧
      ∀ v, v ∈ t.items ↔ v ∈ s.items ∧ dir.ok cut v.p.1 := by
  rw [trimSlice]
  split
  next ne =>
    have dec := dir.decompose s ne
    have sub : (dir.shorten s ne).items.Sublist s.items := by
      conv_rhs => rw [dec]
      cases dir <;> simp
    split
    next good =>
      dsimp only
      refine ⟨by omega,.refl _,fun v => ⟨fun hv => ⟨hv,?_⟩,And.left⟩⟩
      rw [dec] at hv ord
      cases dir with
      | low =>
        rcases List.mem_cons.mp hv with eq|mem
        · exact eq ▸ good
        · exact good.trans (((List.pairwise_cons.mp ord).1 _ mem).le)
      | high =>
        rcases List.mem_append.mp hv with mem|eq
        · exact ((List.pairwise_append.mp ord).2.2 v mem _ (by simp)).le.trans good
        · exact List.mem_singleton.mp eq ▸ good
    next bad =>
      dsimp only
      have ⟨count,sub',spec⟩ := trimSlice_spec dir cut (dir.shorten s ne) (ord.sublist sub)
      have num := dir.shorten_size s ne
      refine ⟨by omega,sub'.trans sub,fun v => ?_⟩
      rw [spec]
      constructor
      · exact fun a => ⟨sub.subset a.1,a.2⟩
      · rintro ⟨mem,ok⟩
        refine ⟨?_,ok⟩
        rw [dec] at mem
        cases dir with
        | low => exact (List.mem_cons.mp mem).resolve_left (fun eq => bad (eq ▸ ok))
        | high => exact (List.mem_append.mp mem).resolve_right (fun eq => bad (List.mem_singleton.mp eq ▸ ok))
  next empty =>
    have none : s.items=[] := List.length_eq_zero_iff.mp (by simp; omega)
    simp [none,Nat.add_comm]
termination_by s.size
decreasing_by have := dir.shorten_size s (by assumption); omega

theorem SliceRows.trimHigh {p q : Point} {s : Slice Row} (rows : SliceRows p q s) (u : Point) (bound : u.1 ≤ q.1) :
    SliceRows p u (trimSlice .high u.1 s).1 := by
  obtain ⟨_,sub,members⟩ := trimSlice_spec .high u.1 s rows.ordered
  refine ⟨rows.ordered.sublist sub,fun v hv => ⟨(rows.contained _ (sub.subset hv)).1,((members v).mp hv).2⟩,?_⟩
  intro z hz h
  obtain ⟨w,hw,eq⟩ := rows.complete z hz ⟨h.1,h.2.trans bound⟩
  exact ⟨w,(members _).mpr ⟨hw,eq ▸ h.2⟩,eq⟩

theorem SliceRows.trimLow {p q : Point} {s : Slice Row} (rows : SliceRows p q s) (u : Point) (bound : p.1 ≤ u.1) :
    SliceRows u q (trimSlice .low u.1 s).1 := by
  obtain ⟨_,sub,members⟩ := trimSlice_spec .low u.1 s rows.ordered
  refine ⟨rows.ordered.sublist sub,fun v hv => ⟨((members v).mp hv).2,(rows.contained _ (sub.subset hv)).2⟩,?_⟩
  intro z hz h
  obtain ⟨w,hw,eq⟩ := rows.complete z hz ⟨bound.trans h.1,h.2⟩
  exact ⟨w,(members _).mpr ⟨hw,eq ▸ h.1⟩,eq⟩

end DCH.Merger
