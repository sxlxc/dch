module

public import DCH.Kinetic.CarryCost

/-! Batch retirement of the old representatives on a promotion. Each edit
takes its old cache entry from the slot and threads the physical secondary. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Cslib.Algorithms.Lean Rebuild Tournament

structure Snapshot {H D} (A : Instance H D) (t : Option ℝ) (h : ℕ) where
  events : Tournament.Tree h
  valid : Valid events
  records : Cache (Option Record) h
  metadata : Secondary Point
  heap : Store A t metadata

def Snapshot.write {H D h} {A : Instance H D} {t} (s : Snapshot A t h)
    (r : Route h) (entry : Option Record) : TimeM ℕ (Snapshot A t h) :=
  let old := s.records.get r
  let rem := dropEntry s.heap old
  let add := addEntry rem.ret entry
  let ev := edit s.events r (endpoint entry)
  let stored := s.records.put r entry
  ⟨⟨ev.ret,edit_valid s.events s.valid r _,stored.ret,addMeta (dropMeta s.metadata old) entry,add.ret⟩,
    rem.time+add.time+ev.time+stored.time+(h+1)⟩

theorem Snapshot.write_spec {H D h} {A : Instance H D} {t} (s : Snapshot A t h)
    (r : Route h) (entry : Option Record) (B : ℕ) (cap : s.metadata.active.card ≤ B)
    (fit : (entrySet entry ∪ (s.metadata.active \ entrySet (s.records.get r))).card ≤ B) :
    let v := s.write r entry
    (∀ j, read v.ret.events j = if j = r then endpoint entry else read s.events j) ∧
      (∀ j, v.ret.records.get j = if j = r then entry else s.records.get j) ∧
      v.ret.metadata.active = entrySet entry ∪ (s.metadata.active \ entrySet (s.records.get r)) ∧
      v.ret.metadata.held ⊆ entrySet entry ∪ s.metadata.held ∧
      v.time + storeCredit A (2*B) v.ret.metadata v.ret.heap.data ≤
        storeCredit A (2*B) s.metadata s.heap.data + 9*storeCharge A (2*B)+10*h+5 := by
  obtain ⟨_,ev,ca,_,ac,hd,wk⟩ := swapSlot_ok A s.heap s.events s.records r entry s.valid B cap fit
  exact ⟨ev,ca,ac,hd,wk⟩

def Snapshot.retire {H D h} {A : Instance H D} {t} (s : Snapshot A t h) :
    List (Route h) → TimeM ℕ (Snapshot A t h)
  | [] => pure s
  | r::rs => do let a ← s.write r none; a.retire rs

def entriesAt {h} (c : Cache (Option Record) h) (rs : List (Route h)) : Finset Point :=
  rs.foldr (fun i v => entrySet (c.get i) ∪ v) ∅

theorem entries_congr {h} (c d : Cache (Option Record) h) (rs : List (Route h))
    (eq : ∀ i ∈ rs, c.get i = d.get i) : entriesAt c rs = entriesAt d rs := by
  induction rs with
  | nil => rfl
  | cons j rs ih =>
    change entrySet (c.get j) ∪ entriesAt c rs = entrySet (d.get j) ∪ entriesAt d rs
    rw [eq j (by simp),ih (fun i hi => eq i (by simp [hi]))]

theorem Snapshot.retire_spec {H D h} {A : Instance H D} {t} (s : Snapshot A t h)
    (rs : List (Route h)) (nd : rs.Nodup) (B : ℕ) (cap : s.metadata.active.card ≤ B) :
    let out := s.retire rs
    (∀ j, read out.ret.events j = if j ∈ rs then ⊤ else read s.events j) ∧
      (∀ j, out.ret.records.get j = if j ∈ rs then none else s.records.get j) ∧
      out.ret.metadata.active = s.metadata.active \ entriesAt s.records rs ∧ out.ret.metadata.held ⊆ s.metadata.held ∧
      out.time + storeCredit A (2*B) out.ret.metadata out.ret.heap.data ≤ storeCredit A (2*B) s.metadata s.heap.data +
        (9*storeCharge A (2*B)+10*h+5)*rs.length := by
  induction rs generalizing s with
  | nil => simp [retire,entriesAt]
  | cons i rs ih =>
    obtain ⟨ni,nr⟩ := List.nodup_cons.mp nd
    let x := s.write i none
    have fit : (entrySet none ∪ (s.metadata.active \ entrySet (s.records.get i))).card ≤ B := by
      simp only [entrySet,Option.map_none,Option.toFinset_none,Finset.empty_union]
      exact (Finset.card_le_card Finset.sdiff_subset).trans cap
    obtain ⟨ev,ca,ac,held,wk⟩ := s.write_spec i none B cap fit
    change x.ret.metadata.active = _ at ac
    simp only [entrySet,Option.map_none,Option.toFinset_none,Finset.empty_union] at ac held
    obtain ⟨er,cr,ar,hr,cost⟩ := ih x.ret nr (ac ▸ (Finset.card_le_card Finset.sdiff_subset).trans cap)
    refine ⟨?_,?_,?_,hr.trans held,?_⟩
    · intro j; rw [show (s.retire (i::rs)).ret = (x.ret.retire rs).ret from rfl,er]
      by_cases e : j=i <;> simp [ev,e,x,endpoint]
    · intro j; rw [show (s.retire (i::rs)).ret = (x.ret.retire rs).ret from rfl,cr]
      by_cases e : j=i <;> simp [ca,e,x]
    · have same := entries_congr x.ret.records s.records rs (fun j hj => by
        have ne : j ≠ i := by rintro rfl; exact ni hj
        exact (ca j).trans (ite_eq_right ne))
      change (x.ret.retire rs).ret.metadata.active = s.metadata.active \ (entrySet (s.records.get i) ∪ entriesAt s.records rs)
      rw [ar,ac,same]; ext p; simp [and_assoc,entrySet]
    · change x.time + (x.ret.retire rs).time +
        storeCredit A (2*B) (x.ret.retire rs).ret.metadata (x.ret.retire rs).ret.heap.data ≤ _
      change x.time + storeCredit A (2*B) x.ret.metadata x.ret.heap.data ≤ _ at wk
      simp only [List.length_cons,Nat.mul_add,Nat.mul_one]
      omega

end DCH.Kinetic
