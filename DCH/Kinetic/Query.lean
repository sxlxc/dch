module

public import DCH.Kinetic.Store

/-! Carry the physical secondary through all popped handles and execute its
monotone minimum query, including the inner heap's query potential. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild Envelope

def refreshData {ι H D} {A : Instance H D} {t} (old new : ι → Point) {s : Secondary Point}
    (st : Store A t s) : (is : List ι) → TimeM ℕ (Store A t (refresh old new s is).after)
  | [] => pure st
  | i::is => do
    let removed ← st.deactivate (old i) false
    let added ← removed.activate (new i)
    refreshData old new added is

theorem owner_step {ι} [DecidableEq ι] (f : ι → Point) (s : Secondary Point) (i : ι)
    (old new : Point) (eq : (s.active : Set Point) = Set.range f) (before : f i = old)
    (inj : Function.Injective f) :
    let after := (s.deactivate old false).activate new
    let next := Function.update f i new
    (after.active : Set Point) = Set.range next := by
  classical
  dsimp only
  rw [((s.deactivate old false).activate_semantics new).1,(s.deactivate_semantics old false).1]
  ext p
  change p ∈ insert new (s.active.erase old) ↔ ∃ j, Function.update f i new j = p
  simp only [Finset.mem_insert,Finset.mem_erase]
  have hm : p ∈ s.active ↔ ∃ j, f j = p := Set.ext_iff.mp eq p
  rw [hm]
  constructor
  · rintro (rfl|⟨hne,j,rfl⟩)
    · exact ⟨i,Function.update_self ..⟩
    · exact ⟨j,Function.update_of_ne (fun (e : j = i) => hne ((congrArg f e).trans before)) ..⟩
  · rintro ⟨j,hj⟩
    by_cases hji : j = i
    · subst j; exact Or.inl (by simpa using hj.symm)
    · rw [Function.update_of_ne hji] at hj
      exact Or.inr ⟨fun e => hji (inj (hj.trans (e.trans before.symm))),j,hj⟩

theorem refreshData_cost {ι H D} [Fintype ι] [DecidableEq ι] (A : Instance H D) {t}
    (old new : ι → Point) (is : List ι) (nd : is.Nodup) (B : ℕ) (bound : Fintype.card ι ≤ B)
    (blocks : ι → Finset Point) (apart : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    (fresh : ∀ i, new i ∈ blocks i)
    {s : Secondary Point} (st : Store A t s) (f : ι → Point) (ours : ∀ i, f i ∈ blocks i)
    (eq : (s.active : Set Point) = Set.range f) (before : ∀ i ∈ is, f i = old i) :
    let out := refreshData old new st is
    out.time + storeCredit A (2*B) (refresh old new s is).after out.ret.data ≤
      storeCredit A (2*B) s st.data + (9*storeCharge A (2*B)+2)*is.length := by
  induction is generalizing s f with
  | nil => simp [refreshData,refresh]
  | cons i is ih =>
    obtain ⟨hn,hnd⟩ := List.nodup_cons.mp nd
    let removed := st.deactivate (old i) false
    let added := removed.ret.activate (new i)
    let g := Function.update f i (new i)
    have hi : Function.Injective f := by
      intro a b he
      by_contra! hab; exact Finset.disjoint_left.mp (apart hab) (ours a) (he ▸ ours b)
    have hag := owner_step f s i (old i) (new i) eq (before i (by simp)) hi
    have cardBound {a : Finset Point} {v : ι → Point} (ha : (a : Set Point) = Set.range v) : a.card ≤ B := by
      have hx : a = Finset.univ.image v := by ext p; simpa [eq_comm] using Set.ext_iff.mp ha p
      exact hx ▸ ((Finset.card_image_le).trans (by simpa using bound))
    have cap₁ := cardBound eq
    have cap₂ := cardBound hag
    rw [((s.deactivate (old i) false).activate_semantics (new i)).1] at cap₂
    have hrem := (deactivateData_ok A st (old i) false B cap₁).2
    have hadd := (activateData_ok A removed.ret (new i) B cap₂).2
    have htail := ih hnd added.ret g (fun j => by
      by_cases hj : j = i
      · subst j; simpa [g] using fresh i
      · simpa [g,hj] using ours j) hag (fun j hj => by
        have hji : j ≠ i := by rintro rfl; exact hn hj
        simpa [g,hji] using before j (by simp [hj]))
    change removed.time + (added.time + (refreshData old new added.ret is).time) + _ ≤ _
    change removed.time + storeCredit _ _ _ removed.ret.data ≤ _ at hrem
    change added.time + storeCredit _ _ _ added.ret.data ≤ _ at hadd
    simp only [deletionCharge,Bool.false_eq_true,ite_false,add_zero] at hrem
    simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
    change _ + storeCredit _ _ (refresh old new _ is).after (refreshData old new added.ret is).ret.data ≤ _
    omega

/-- Querying at a later time updates the secondary's last-time register. -/
def Store.minimum {H D} {A : Instance H D} {t s} (st : Store A t s) (u : ℝ) (forward : MonotoneTime t u) :
    TimeM ℕ (Store A (some u) s × Option Point) :=
  let out := A.query st.data u
  ⟨(⟨out.ret.1,(A.query_ok st.correct u forward).1⟩,out.ret.2),out.time⟩

/-- Run every physical secondary edit and then its actual minimum operation.
All previous and newly chosen answers belong to their own current block. -/
theorem queryData_keys {ι H D} [Fintype ι] [DecidableEq ι] (A : Instance H D)
    (blocks : ι → Finset Point) (apart : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    {t u} (Q : Queue blocks t) (hu : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (blocks i), Previous (blocks i) p)
    {s : Secondary Point} (st : Store A (some t) s)
    (act : s.active = Finset.univ.image (fun i => (Q.answers i).line))
    (live : s.held ⊆ Finset.univ.biUnion blocks) (B : ℕ) (bound : Fintype.card ι ≤ B)
    (keys : List ι) (nd : keys.Nodup) (mem : ∀ i, i ∈ keys ↔ (Q.answers i).expires ≤ ↑u) :
    let old i := (Q.answers i).line
    let get i := (walk (prev i) (Q.answers i) u hu).answer
    let new i := (Q.advance u hu get i).line
    let ns := (refresh old new s keys).after
    let edited := refreshData old new st keys
    let ans := A.query edited.ret.data u
    A.rep ans.ret.1 ns.held (some u) ns.history ∧ Minimum (Finset.univ.biUnion blocks) u ans.ret.2 ∧
      edited.time + ans.time + storeCredit A (2*B) ns ans.ret.1 ≤
        storeCredit A (2*B) s st.data + (9*storeCharge A (2*B)+2)*keys.length + A.factor := by
  dsimp only
  let old (i : ι) := (Q.answers i).line
  let get (i : ι) := (walk (prev i) (Q.answers i) u hu).answer
  let new (i : ι) := (Q.advance u hu get i).line
  let edited := refreshData old new st keys
  let ns := (refresh old new s keys).after
  obtain ⟨ha,_,hmin,_⟩ := refreshed_minimum_keys blocks apart Q hu prev s act live keys nd mem
  have heq : (s.active : Set Point) = Set.range old := by rw [act]; ext; simp [old]
  have hcost := refreshData_cost A old new keys nd B bound blocks apart
    (fun i => (Q.advance u hu get i).stored) st old (fun i => (Q.answers i).stored) heq (by simp)
  obtain ⟨hr,hm,hq⟩ := A.query_ok edited.ret.correct u (by simpa [MonotoneTime] using hu)
  refine ⟨hr,?_,?_⟩
  · change Minimum (Finset.univ.biUnion blocks) u (A.query edited.ret.data u).ret.2
    cases he : (A.query edited.ret.data u).ret.2 with
    | none =>
      rw [he] at hm
      change ns.held = ∅ at hm
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨i,_,_⟩ := Finset.mem_biUnion.mp hp
      have h : new i ∈ ns.active := ha ▸ Finset.mem_image_of_mem new (Finset.mem_univ _)
      simpa [hm] using ns.included h
    | some p => rw [he] at hm; exact hmin p hm.1 hm.2
  · change edited.time + (A.query edited.ret.data u).time +
      storeCredit A (2*B) ns (A.query edited.ret.data u).ret.1 ≤
      storeCredit A (2*B) s st.data + (9*storeCharge A (2*B)+2)*keys.length + A.factor
    change edited.time + storeCredit _ _ ns edited.ret.data ≤ _ at hcost
    unfold storeCredit at *
    omega

theorem queryData_ok {ι H D} [Fintype ι] [DecidableEq ι] (A : Instance H D)
    (blocks : ι → Finset Point) (apart : Pairwise (fun i j => Disjoint (blocks i) (blocks j)))
    {t u} (Q : Queue blocks t) (hu : t ≤ u)
    (prev : ∀ i, ∀ p ∈ upperVertices (blocks i), Previous (blocks i) p)
    {s : Secondary Point} (st : Store A (some t) s)
    (act : s.active = Finset.univ.image (fun i => (Q.answers i).line))
    (live : s.held ⊆ Finset.univ.biUnion blocks) (B : ℕ) (bound : Fintype.card ι ≤ B) :
    let old i := (Q.answers i).line
    let get i := (walk (prev i) (Q.answers i) u hu).answer
    let new i := (Q.advance u hu get i).line
    let keys := (popUntil u Q.entries).blocks
    let ns := (refresh old new s keys).after
    let edited := refreshData old new st keys
    let ans := A.query edited.ret.data u
    A.rep ans.ret.1 ns.held (some u) ns.history ∧ Minimum (Finset.univ.biUnion blocks) u ans.ret.2 ∧
      edited.time + ans.time + storeCredit A (2*B) ns ans.ret.1 ≤
        storeCredit A (2*B) s st.data + (9*storeCharge A (2*B)+2)*keys.length + A.factor :=
  queryData_keys A blocks apart Q hu prev st act live B bound _ (Q.popped u).2.1 (Q.popped u).2.2

end DCH.Kinetic
