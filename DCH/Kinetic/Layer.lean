module

public import DCH.Kinetic.Insert

/-! Common invariant of the geometry, the slot allocator and the secondary
heap during a fixed epoch. Empty live blocks keep their historical weight. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild

def Layer.live {K H D h} {A : Instance H D} {t} (P : Primary K) (s : Layer K A t h) :=
  blockUnion P (rankData s.blocks.get s.ranks).flatten

structure Layer.OK {K H D h} {A : Instance H D} {t} (P : Primary K) (s : Layer K A t h) : Prop where
  distinct : (s.ranks.flatten++s.free).Nodup
  complete : ∀ i : Route h, i ∈ s.ranks.flatten++s.free
  apart : Apart P (rankData s.blocks.get s.ranks).flatten
  positive : ∀ k ∈ (rankData s.blocks.get s.ranks).flatten, 1 ≤ P.weight k
  unused : ∀ i ∉ s.ranks.flatten, s.blocks.get i = P.empty
  answers : ∀ i, SeekOK (P.lines (s.blocks.get i)) t (s.secondary.records.get i)
  keys : ∀ i, read s.secondary.events i = endpoint (s.secondary.records.get i)
  active : s.secondary.metadata.active = entriesAt s.secondary.records s.ranks.flatten
  held : s.secondary.metadata.held ⊆ s.live P
  located : ∀ i, SlotCursor P (s.blocks.get i) (s.secondary.records.get i) (s.refs.get i)

@[simp] theorem flatten_rank {ι K} (get : ι → K) (bs : Buckets ι) :
    (rankData get bs).flatten = bs.flatten.map get := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [rankData,List.map_cons,List.flatten_cons,List.map_append]; rw [←ih]; rfl

theorem entries_append {h} (c : Cache (Option Record) h) (a b : List (Route h)) :
    entriesAt c (a++b) = entriesAt c a ∪ entriesAt c b := by
  induction a with
  | nil => simp [entriesAt]
  | cons i a ih => change _ ∪ entriesAt c (a++b) = (_ ∪ _) ∪ _; rw [ih,Finset.union_assoc]; rfl

theorem mem_entries {h} (c : Cache (Option Record) h) (rs : List (Route h)) (p : Point) :
    p ∈ entriesAt c rs ↔ ∃ i ∈ rs, p ∈ entrySet (c.get i) := by
  induction rs with
  | nil => simp [entriesAt]
  | cons i rs ih => change p ∈ entrySet (c.get i) ∪ entriesAt c rs ↔ _; simp [ih]

theorem entries_count {h} (c : Cache (Option Record) h) (rs : List (Route h)) : (entriesAt c rs).card ≤ rs.length := by
  induction rs with
  | nil => simp [entriesAt]
  | cons i rs ih =>
    have one : (entrySet (c.get i)).card ≤ 1 := by cases c.get i <;> simp [entrySet]
    have add := Finset.card_union_le (entrySet (c.get i)) (entriesAt c rs)
    change (entrySet (c.get i) ∪ entriesAt c rs).card ≤ rs.length+1; omega

theorem entries_supported {K h} (P : Primary K) (blocks : Cache K h) (c : Cache (Option Record) h)
    (t : ℝ) (ok : ∀ i, SeekOK (P.lines (blocks.get i)) t (c.get i)) (rs : List (Route h)) :
    entriesAt c rs ⊆ blockUnion P (rs.map blocks.get) := by
  intro p hp
  obtain ⟨i,hi,hm⟩ := (mem_entries ..).1 hp
  exact (mem_blockUnion ..).2 ⟨blocks.get i,List.mem_map_of_mem hi,(ok i).stored hm⟩

theorem entries_disjoint {K h} (P : Primary K) (blocks : Cache K h) (c : Cache (Option Record) h)
    (t : ℝ) (ok : ∀ i, SeekOK (P.lines (blocks.get i)) t (c.get i)) (xs ys : List (Route h))
    (apart : Apart P ((xs++ys).map blocks.get)) : Disjoint (entriesAt c xs) (entriesAt c ys) := by
  have cross := List.pairwise_append.mp (show Apart P (xs.map blocks.get ++ ys.map blocks.get) by
    simpa only [List.map_append] using apart)
  apply Finset.disjoint_left.mpr
  intro p hx hy
  obtain ⟨x,hx,mx⟩ := (mem_entries ..).1 hx
  obtain ⟨y,hy,my⟩ := (mem_entries ..).1 hy
  exact Finset.disjoint_left.mp (cross.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy))
    ((ok x).stored mx) ((ok y).stored my)

end DCH.Kinetic
