module

public import DCH.Kinetic.Tournament

/-! Drain all expired handles and install their next expiration, without
walking any unaffected branch beyond the cached comparisons on winning paths. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic.Tournament

open Cslib.Algorithms.Lean

structure Drained (h : ℕ) where
  after : Tree h
  popped : List (Route h)
  steps : ℕ

def drain {h} (u : ℝ) (next : Route h → WithTop ℝ) (future : ∀ i, ↑u < next i)
    (q : Tree h) (v : Valid q) : Drained h :=
  if live : key q ≤ ↑u then
    let w := winner q
    let e := edit q w.ret (next w.ret)
    let rest := drain u next future e.ret (edit_valid q v ..)
    ⟨rest.after,w.ret :: rest.popped,1+w.time+e.time+rest.steps⟩
  else ⟨q,[],1⟩
termination_by due u q
decreasing_by
  have hw := (winner_spec q v).1
  have hd := due_edit u q (winner q).ret (next (winner q).ret) (hw.trans_le live) (future (winner q).ret)
  omega

theorem drain_spec {h} (u : ℝ) (next : Route h → WithTop ℝ) (future : ∀ i, ↑u < next i)
    (q : Tree h) (v : Valid q) :
    let r := drain u next future q v
    Valid r.after ∧ r.popped.Nodup ∧ (∀ i, i ∈ r.popped ↔ read q i ≤ ↑u) ∧
      (∀ i, read r.after i = if read q i ≤ ↑u then next i else read q i) ∧
      r.steps = (10*h+3)*r.popped.length + 1 := by
  rw [drain]
  split
  next live =>
    let w := (winner q).ret
    let changed := edit q w (next w)
    have cv : Valid changed.ret := edit_valid q v w _
    have hw : read q w ≤ ↑u := ((winner_spec q v).1).trans_le live
    have hd := due_edit u q w (next w) hw (future w)
    change due u changed.ret + 1 = due u q at hd
    have less : due u changed.ret < due u q := by omega
    obtain ⟨va,nd,mem,rep,cost⟩ := drain_spec u next future changed.ret cv
    have untouched (i : Route h) (ne : i ≠ w) : read changed.ret i = read q i := by
      simp only [changed,read_edit,ite_eq_right ne]
    have updated : read changed.ret w = next w := by simp [changed,read_edit]
    have hn : w ∉ (drain u next future changed.ret cv).popped := fun hm =>
      (future w).not_ge (updated ▸ (mem w).mp hm)
    refine ⟨va,List.nodup_cons.mpr ⟨hn,nd⟩,?_,?_,?_⟩
    · intro i
      change i ∈ w :: (drain u next future changed.ret cv).popped ↔ _
      by_cases he : i = w
      · subst i; simp [hw]
      · simp [he,mem,untouched i he]
    · intro i
      rw [rep]
      by_cases he : i = w
      · subst i; rw [updated,ite_eq_right (future w).not_ge,ite_eq_left hw]
      · rw [untouched i he]
    · change 1 + (winner q).time + changed.time + (drain u next future changed.ret cv).steps =
        (10*h+3)*((drain u next future changed.ret cv).popped.length+1)+1
      rw [cost,(winner_spec q v).2,Nat.mul_add,Nat.mul_one]
      have ec : changed.time = 6*h+1 := edit_time ..
      omega
  next live =>
    have none (i : Route h) : ¬read q i ≤ ↑u := fun hh => live ((key_le q v i).trans hh)
    simp [none,v]
termination_by due u q

theorem drain_updates {h} (u : ℝ) (next : Route h → WithTop ℝ) (future : ∀ i, ↑u < next i)
    (q : Tree h) (v : Valid q) : ↑u < key (drain u next future q v).after := by
  let r := drain u next future q v
  obtain ⟨ha,_,_,hm,_⟩ := drain_spec u next future q v
  rw [←(winner_spec r.after ha).1,hm]
  split
  · apply future
  next hn => exact lt_of_not_ge hn

end DCH.Kinetic.Tournament
