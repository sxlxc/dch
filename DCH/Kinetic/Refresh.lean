module

public import DCH.Kinetic.WalkTrace

/-! Incremental replacement of secondary representatives for exactly the
popped block handles, preserving lazy live entries throughout. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Rebuild Envelope

structure UpdateList where
  after : Secondary Point
  reclaimWork : ℕ

def refresh {ι : Type} (old new : ι → Point) (s : Secondary Point) : List ι → UpdateList
  | [] => ⟨s,0⟩
  | i::is =>
    let removed := s.deactivate (old i) false
    let added := removed.activate (new i)
    let tail := refresh old new added is
    let h := if new i ∈ removed.held then removed.history else removed.history+1
    ⟨tail.after,Secondary.reclaim (s.active.erase (old i)) s.history +
      Secondary.reclaim (insert (new i) removed.active) h + tail.reclaimWork⟩

theorem refresh_cost {ι : Type} (old new : ι → Point) (s : Secondary Point) (is : List ι) :
    let r := refresh old new s is
    r.reclaimWork+r.after.potential ≤ s.potential+4*is.length := by
  induction is generalizing s with
  | nil => simp [refresh]
  | cons i is ih =>
    simp only [refresh,List.length_cons,Nat.mul_add,Nat.mul_one]
    have hr := s.deactivate_credit (old i) false
    have ha := (s.deactivate (old i) false).activate_credit (new i)
    have ht := ih ((s.deactivate (old i) false).activate (new i))
    omega

theorem refresh_live {ι : Type} (old new : ι → Point) (live : Finset Point) (s : Secondary Point)
    (safe : s.held ⊆ live) (is : List ι) (good : ∀ i ∈ is, new i ∈ live) :
    (refresh old new s is).after.held ⊆ live := by
  induction is generalizing s with
  | nil => exact safe
  | cons i is ih =>
    apply ih _ _ (fun i hi => good i (by simp [hi]))
    intro p hp
    rcases Finset.mem_insert.mp (((s.deactivate (old i) false).activate_semantics (new i)).2 hp) with rfl|hp
    · exact good i (by simp)
    · exact safe ((s.deactivate_semantics (old i) false).2 hp)

/-- Active-set exactness; intermediate states contain the old answers of
pending blocks and the new answers of all already refreshed blocks. -/
theorem refresh_active {ι : Type} [Fintype ι] [DecidableEq ι] (old new : ι → Point) (is : List ι)
    (nd : is.Nodup) (apart : ∀ i j, old i = new j → i = j) (oi : Function.Injective old)
    (s : Secondary Point)
    (before : ∀ p, p ∈ s.active ↔ ∃ i, p = (if i ∈ is then old i else new i)) :
    (refresh old new s is).after.active = Finset.univ.image new := by
  induction is generalizing s with
  | nil =>
    ext p
    simpa [refresh,eq_comm] using before p
  | cons i is ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp nd
    apply ih hn _
    intro p
    rw [((s.deactivate (old i) false).activate_semantics (new i)).1,(s.deactivate_semantics (old i) false).1]
    simp only [Finset.mem_insert,Finset.mem_erase,before]
    constructor
    · rintro (rfl|⟨hne,j,hp⟩)
      · exact ⟨i,by simp [hi]⟩
      · have hji : j ≠ i := by rintro rfl; simp_all
        exact ⟨j,by simpa [hji] using hp⟩
    · rintro ⟨j,hp⟩
      by_cases hji : j = i
      · subst j; exact Or.inl (by simpa [hi] using hp)
      · right
        refine ⟨?_,j,by simpa [hji] using hp⟩
        intro he
        by_cases hmem : j ∈ is
        · rw [ite_eq_left hmem] at hp
          exact hji (oi (hp.symm.trans he))
        · rw [ite_eq_right hmem] at hp
          exact hji (apart i j (he.symm.trans hp)).symm

/-- Run a monotone query from a block partition: expired handles are the
only edits to the lazy secondary. Every returned secondary minimizer remains
a minimizer of the union, including ties. -/
theorem refreshed_minimum_keys {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Finset Point)
    (independent : Pairwise (fun i j => Disjoint (B i) (B j))) {t u} (Q : Queue B t) (forward : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (B i), Previous (B i) p)
    (s : Secondary Point) (active : s.active = Finset.univ.image (fun i => (Q.answers i).line))
    (live : s.held ⊆ Finset.univ.biUnion B) (keys : List ι) (nd : keys.Nodup)
    (mem : ∀ i, i ∈ keys ↔ (Q.answers i).expires ≤ ↑u) :
    let get i := (walk (prev i) (Q.answers i) u forward).answer
    let updated := Q.advance u forward get
    let r := refresh (fun i => (Q.answers i).line) (fun i => (updated i).line) s keys
    r.after.active = Finset.univ.image (fun i => (updated i).line) ∧
      r.after.held ⊆ Finset.univ.biUnion B ∧
      (∀ p ∈ r.after.held, u ∈ activity r.after.held p →
        p ∈ Finset.univ.biUnion B ∧ u ∈ activity (Finset.univ.biUnion B) p) ∧
      r.reclaimWork+r.after.potential ≤ s.potential+4*keys.length := by
  dsimp only
  let old (i : ι) := (Q.answers i).line
  let get (i : ι) := (walk (prev i) (Q.answers i) u forward).answer
  let new (i : ι) := (Q.advance u forward get i).line
  have own {i j : ι} {p : Point} (hi : p ∈ B i) (hj : p ∈ B j) : i = j := by
    by_contra! hne; exact Finset.disjoint_left.mp (independent hne) hi hj
  have hact : (refresh old new s keys).after.active = Finset.univ.image new := by
    apply refresh_active old new keys nd
    · intro i j he
      exact own (p := old i) ((Q.answers i).stored) (he ▸ (show new j ∈ B j from (Q.advance u forward get j).stored))
    · intro i j he
      exact own (p := old i) ((Q.answers i).stored) (he ▸ (show old j ∈ B j from (Q.answers j).stored))
    · intro p
      rw [active]
      have hall (i : ι) : (if i ∈ keys then old i else new i) = old i := by
        split
        · rfl
        next h => exact not_ne_iff.mp (fun e => h ((mem i).2 (((Q.popped u).2.2 i).1 ((Q.advance_changed _ forward get i).1 e))))
      simp only [Finset.mem_image,Finset.mem_univ,true_and,hall]
      exact exists_congr fun i => eq_comm
  have safe := refresh_live old new _ s live keys
    (fun i _ => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,(Q.advance u forward get i).stored⟩)
  refine ⟨hact,safe,?_,refresh_cost old new s keys⟩
  intro p hp hm
  refine ⟨safe hp,fun a ha => ?_⟩
  obtain ⟨i,_,ha⟩ := Finset.mem_biUnion.mp ha
  have hr : new i ∈ (refresh old new s keys).after.active :=
    hact ▸ Finset.mem_image_of_mem new (Finset.mem_univ _)
  exact (hm _ ((refresh old new s keys).after.included hr)).trans ((Q.advance u forward get i).active _ ha)

theorem refreshed_minimum {ι : Type} [Fintype ι] [DecidableEq ι] (B : ι → Finset Point)
    (independent : Pairwise (fun i j => Disjoint (B i) (B j))) {t u} (Q : Queue B t) (forward : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (B i), Previous (B i) p)
    (s : Secondary Point) (active : s.active = Finset.univ.image (fun i => (Q.answers i).line))
    (live : s.held ⊆ Finset.univ.biUnion B) :
    let get i := (walk (prev i) (Q.answers i) u forward).answer
    let updated := Q.advance u forward get
    let keys := (popUntil u Q.entries).blocks
    let r := refresh (fun i => (Q.answers i).line) (fun i => (updated i).line) s keys
    r.after.active = Finset.univ.image (fun i => (updated i).line) ∧
      r.after.held ⊆ Finset.univ.biUnion B ∧
      (∀ p ∈ r.after.held, u ∈ activity r.after.held p →
        p ∈ Finset.univ.biUnion B ∧ u ∈ activity (Finset.univ.biUnion B) p) ∧
      r.reclaimWork+r.after.potential ≤ s.potential+4*keys.length :=
  refreshed_minimum_keys B independent Q forward prev s active live _ (Q.popped u).2.1 (Q.popped u).2.2

end DCH.Kinetic
