module

public import DCH.Kinetic.Parameters

/-! Queue-driven forward advances. Only the sorted prefix of expired events
is inspected. New events strictly after the query are excluded from that pass. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

variable {ι : Type}

structure Pop (ι : Type) where
  blocks : List ι
  later : List (ℝ × ι)
  comparisons : ℕ

def popUntil (t : ℝ) : List (ℝ × ι) → Pop ι
  | [] => ⟨[],[],1⟩
  | (time,i)::rest =>
    if time ≤ t then
      let more := popUntil t rest
      ⟨i::more.blocks,more.later,more.comparisons+1⟩
    else ⟨[],(time,i)::rest,1⟩

theorem popUntil_spec (t : ℝ) (entries : List (ℝ × ι))
    (order : entries.Pairwise (fun a b => a.1 ≤ b.1)) :
    let r := popUntil t entries
    r.comparisons = r.blocks.length+1 ∧
    (∀ i, i ∈ r.blocks ↔ ∃ e ≤ t, (e,i) ∈ entries) ∧
    r.later = entries.filter (fun e => t < e.1) ∧
    ((entries.map Prod.snd).Nodup → r.blocks.Nodup) := by
  induction entries with
  | nil => simp [popUntil]
  | cons a es ih =>
    rcases a with ⟨a,i⟩
    obtain ⟨hl,hr⟩ := List.pairwise_cons.mp order
    obtain ⟨hc,hm,ht,hn⟩ := ih hr
    by_cases hp : a ≤ t
    · simp only [popUntil,hp,ite_true,List.filter_cons,decide_eq_true_eq,not_lt.mpr hp,
        ite_false,List.length_cons,List.map_cons,List.nodup_cons,hc,ht,true_and]
      refine ⟨?_,?_⟩
      · intro j
        simp only [List.mem_cons,Prod.mk.injEq,hm]
        constructor
        · rintro (rfl|⟨e,he,hmem⟩)
          · exact ⟨a,hp,Or.inl ⟨rfl,rfl⟩⟩
          · exact ⟨e,he,Or.inr hmem⟩
        · rintro ⟨e,he,⟨_,he'⟩|hmem⟩
          · exact Or.inl he'
          · exact Or.inr ⟨_,he,hmem⟩
      · rintro ⟨hi,hnd⟩
        refine ⟨?_,hn hnd⟩
        intro hh
        obtain ⟨e,_,hmem⟩ := (hm i).mp hh
        exact hi (List.mem_map.mpr ⟨(e,i),hmem,rfl⟩)
    · have hlater (x : ℝ × ι) (hx : x ∈ es) : t < x.1 := (lt_of_not_ge hp).trans_le (hl _ hx)
      have hf : es.filter (fun x => decide (t < x.1)) = es := List.filter_eq_self.mpr (by simpa using hlater)
      simp only [popUntil,hp,ite_false,List.length_nil,List.filter_cons,decide_eq_true_eq,
        lt_of_not_ge hp,ite_true,hf,List.nodup_nil,implies_true,and_true,zero_add,true_and]
      intro j
      constructor
      · intro hv; cases hv
      · rintro ⟨e,he,hm⟩
        rcases List.mem_cons.mp hm with hh|hh
        · exact False.elim (hp ((Prod.mk.inj hh).1 ▸ he))
        · exact False.elim ((hlater (e,j) hh).not_ge he)

/-- A finite queue entry is paired with the current handle for that block.
Handles with infinite activity have no entry. -/
structure Queue (B : ι → Finset Point) (t : ℝ) where
  answers : ∀ i, RightAnswer (B i) t
  entries : List (ℝ × ι)
  sorted : entries.Pairwise (fun a b => a.1 ≤ b.1)
  nodup : (entries.map Prod.snd).Nodup
  represents : ∀ i e, (e,i) ∈ entries ↔ (answers i).expires = ↑e

theorem Queue.popped {B : ι → Finset Point} {t : ℝ} (Q : Queue B t) (u : ℝ) :
    let r := popUntil u Q.entries
    r.comparisons = r.blocks.length+1 ∧ r.blocks.Nodup ∧
      (∀ i, i ∈ r.blocks ↔ (Q.answers i).expires ≤ ↑u) := by
  obtain ⟨hc,hm,_,hn⟩ := popUntil_spec u _ Q.sorted
  refine ⟨hc,hn Q.nodup,fun i => ?_⟩
  rw [hm i]
  cases he : (Q.answers i).expires with
  | top => simp [Q.represents,he]
  | coe e => simp [Q.represents,he]

def RightAnswer.reuse {B t u} (old : RightAnswer B t) (forward : t ≤ u) (valid : ↑u < old.expires) :
    RightAnswer B u :=
  ⟨⟨old.line,old.stored,(old.future u forward).2 valid.le,old.expires,
    fun z hz => old.future z (forward.trans hz)⟩,valid⟩

/-- A refreshed block returns a different right-active line even at exact
expiration. The old line can still tie the new one at that instant. -/
theorem RightAnswer.changed_at_expiry {B t u} (old : RightAnswer B t) (new : RightAnswer B u)
    (expired : old.expires ≤ ↑u) (forward : t ≤ u) : old.line ≠ new.line := by
  intro he
  obtain ⟨_,v,hv,hactive⟩ := new.rightActive
  rw [←he] at hactive
  exact (not_le_of_gt hv) (WithTop.coe_le_coe.mp (((old.future _ (forward.trans hv.le)).1 hactive).trans expired))

def Queue.advance {B : ι → Finset Point} {t : ℝ} (Q : Queue B t) (u : ℝ) (forward : t ≤ u)
    (get : ∀ i, RightAnswer (B i) u) (i : ι) : RightAnswer (B i) u :=
  if h : ↑u < (Q.answers i).expires then (Q.answers i).reuse forward h else get i

theorem Queue.advance_changed {B : ι → Finset Point} {t : ℝ} (Q : Queue B t) (u : ℝ) (forward : t ≤ u)
    (get : ∀ i, RightAnswer (B i) u) (i : ι) :
    (Q.advance u forward get i).line ≠ (Q.answers i).line ↔ i ∈ (popUntil u Q.entries).blocks := by
  rw [(Q.popped u).2.2 i]
  unfold advance
  split
  next h => simp [RightAnswer.reuse,h.not_ge]
  next h => exact iff_of_true (Ne.symm ((Q.answers i).changed_at_expiry _ (le_of_not_gt h) forward)) (le_of_not_gt h)

end DCH.Kinetic
