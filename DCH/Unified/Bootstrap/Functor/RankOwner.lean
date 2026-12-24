module

public import DCH.Unified.Bootstrap.Functor.RankPlan
import Mathlib.Tactic

/-! Each live point has a unique slot, and the rank read from that
slot agrees with membership in the prefix chosen for promotion. -/
@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.Functor
open PointerMachine HeapFrame Parametric Kinetic Outer.Catalog Primal.Physical
open PrimaryCatalog PrimaryTicket PolyNav Cabinet FunctorQuery
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D}
  {X : ChartIndex.Index hp} {M : PhysMerger} {J : PhysJoinDelete M} {S : PhysSecondary hp X}
  {j cp amount : ℕ} {u : Phase M hp j} {x : Image S j}


theorem rank_field {m : Rows 12} {vs : List (Slot j)} {v : Slot j} {k : ℕ}
    (links : BucketLinks m k vs) (mem : v ∈ vs) :
    ∃ row, m.lookup v.addr = some row ∧ row 6 = .scalar k := by
  induction vs with
  | nil => contradiction
  | cons w ws ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨r, rd, rank, _⟩ := links.1
      exact ⟨r, rd, rank⟩
    · exact ih links.2 tail

theorem rank_read {m : Rows 12} {rs : List (List (Slot j))} {k i : ℕ} {buckets : List ℕ}
    (table : BucketTable m rs k buckets) (lo : k ≤ i) (hi : i < k + buckets.length) :
    BucketLinks m i (rs[i]?.getD []) := by
  induction buckets generalizing k with
  | nil => simp at hi; omega
  | cons a bs ih =>
    by_cases eq : k = i
    · subst k; exact table.2.1
    · apply ih table.2.2 (by omega)
      simp only [List.length_cons] at hi; omega

theorem slot_routes (ok : Valid J cp u x amount) :
    (x.layout.ranks.flatten.map Slot.route).Nodup := by
  have nd := (List.nodup_append.mp u.data.frame.epoch.valid.1.distinct).1
  change u.data.frame.epoch.head.ranks.flatten.Nodup at nd
  rw [← ok.primary.routes] at nd
  rwa [List.map_flatten]

theorem unique_owner (ok : Valid J cp u x amount) {p : Point} (live : p ∈ u.data.live)
    {v w : Slot j} (mv : v ∈ x.layout.ranks.flatten) (mw : w ∈ x.layout.ranks.flatten)
    (pv : p ∈ v.live) (pw : p ∈ w.live) : v = w := by
  obtain ⟨⟨i, c⟩, _, hit, alive, eq⟩ := u.data.actual_hit p live
  change c.line = p at eq
  subst p
  have vr := (ok.primary.matchesFrame v mv).owner hit alive pv
  have wr := (ok.primary.matchesFrame w mw).owner hit alive pw
  exact (List.inj_on_of_nodup_map (slot_routes ok)) mv mw (vr.trans wr.symm)

theorem rank_index {rs : List (List (Slot j))} {v : Slot j}
    (nd : rs.flatten.Nodup) (m : v ∈ rs.flatten) (n : ℕ) :
    ∃ i, ∃ hi : i < rs.length, v ∈ rs[i] ∧ (i < n ↔ v ∈ (rs.take n).flatten) := by
  obtain ⟨vs, hv, mem⟩ := List.mem_flatten.mp m
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hv
  subst vs
  refine ⟨i, hi, mem, ?_⟩
  constructor
  · intro lt
    exact List.mem_flatten.mpr ⟨_, List.mem_iff_getElem.mpr ⟨i,
      by rw [List.length_take]; omega, by rw [List.getElem_take]⟩, mem⟩
  · intro inFirst
    by_contra! ge
    have inLast : v ∈ (rs.drop n).flatten := by
      apply List.mem_flatten.mpr
      refine ⟨rs[i], List.mem_iff_getElem.mpr ⟨i-n, by rw [List.length_drop]; omega, ?_⟩, mem⟩
      rw [List.getElem_drop]; congr; omega
    rw [← List.take_append_drop n rs, List.flatten_append] at nd
    exact (List.nodup_append.mp nd).2.2 v inFirst v inLast rfl

theorem owner_field (ok : Valid J cp u x amount) {p : Point} (live : p ∈ u.data.live)
    {v : Slot j} (mem : v ∈ x.layout.ranks.flatten) (pv : p ∈ v.live) :
    ∃ k : ℕ, ∃ r, x.layout.metadata.lookup v.addr = some r ∧ r 6 = .scalar k ∧
      (k < (consumed x.layout.ranks).length ↔ p ∈ rankLive (consumed x.layout.ranks)) := by
  have nd := (slot_routes ok).of_map
  obtain ⟨i, hi, hv, cut⟩ := rank_index nd mem (Kinetic.plan (degree j) x.layout.ranks).levels
  have read := rank_read ok.primary.table (Nat.zero_le i) (by rw [zero_add]; exact hi.trans_le ok.primary.fit)
  rw [List.getElem?_eq_getElem hi, Option.getD_some] at read
  obtain ⟨r, rd, rank⟩ := rank_field read hv
  refine ⟨i, r, rd, rank, ?_⟩
  rw [(cut_plan x.layout.ranks ok.primary.schedule.2).1, cut, rankLive_mem]
  refine ⟨fun m => ⟨v, m, pv⟩, ?_⟩
  rintro ⟨w, mw, pw⟩
  have all : w ∈ x.layout.ranks.flatten := by
    rw [cut_ranks x.layout.ranks, List.flatten_append]
    exact List.mem_append_left _ mw
  exact (unique_owner ok live mem all pv pw).symm ▸ mw

end DCH.Unified.Bootstrap.Functor
