module

public import DCH.Kinetic.Drain

/-! Assignment of block handles to tournament leaves, including vacant
leaves, and validation of all events installed after a forward query. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic.Tournament

structure Slots (ι : Type) (h : ℕ) where
  locate : ι → Route h
  owner : Route h → Option ι
  names : ∀ r i, owner r = some i ↔ r = locate i

def Slots.atSlot {ι h} (s : Slots ι h) (f : ι → WithTop ℝ) (r : Route h) : WithTop ℝ :=
  match s.owner r with | none => ⊤ | some i => f i

theorem Slots.at_locate {ι h} (s : Slots ι h) (f : ι → WithTop ℝ) (i : ι) :
    s.atSlot f (s.locate i) = f i := by simp [Slots.atSlot,(s.names _ i).2 rfl]

def register {ι h} (s : Slots ι h) (new : ι → WithTop ℝ) (q : Tree h)
    (v : Valid q) (u : ℝ) (later : ∀ i, ↑u < new i) : Drained h :=
  drain u (s.atSlot new) (fun r => by
    unfold Slots.atSlot
    split
    · simp
    · apply later) q v

theorem register_spec {ι h} (s : Slots ι h) (old new : ι → WithTop ℝ) (q : Tree h)
    (v : Valid q) (u : ℝ) (later : ∀ i, ↑u < new i)
    (was : ∀ r, read q r = s.atSlot old r)
    (keep : ∀ i, ↑u < old i → new i = old i) :
    let r := register s new q v u later
    let keys := r.popped.filterMap s.owner
    Valid r.after ∧ keys.Nodup ∧ (∀ i, i ∈ keys ↔ old i ≤ ↑u) ∧
      (∀ i, read r.after i = s.atSlot new i) ∧
      r.steps = (10*h+3)*keys.length+1 ∧ r.popped.length = keys.length := by
  unfold register
  dsimp only
  generalize_proofs fut
  let run := drain u (s.atSlot new) fut q v
  obtain ⟨va,nd,hm,hr,hc⟩ := drain_spec u (s.atSlot new) fut q v
  have occupied (r : Route h) (hh : r ∈ run.popped) : ∃ i, s.owner r = some i := by
    cases ho : s.owner r with
    | none =>
      have bad := (hm r).1 hh
      simp [was,Slots.atSlot,ho] at bad
    | some i => exact ⟨i,rfl⟩
  have nlen (rs : List (Route h)) (valid : ∀ r ∈ rs, ∃ i, s.owner r = some i) :
      (rs.filterMap s.owner).length = rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih =>
      obtain ⟨i,he⟩ := valid r (by simp)
      simp [he,ih (fun x hx => valid x (by simp [hx]))]
  refine ⟨va,nd.filterMap (fun a b i ha hb => ((s.names _ _).1 ha).trans ((s.names _ _).1 hb).symm),?_,?_,?_,?_⟩
  · intro i
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨r,he,ho⟩
      have hr := (s.names _ i).1 ho
      have seen := (hm r).1 he
      rw [was,hr,s.at_locate] at seen
      exact seen
    · intro hh
      exact ⟨s.locate i,(hm _).2 (by simpa [was,s.at_locate] using hh),(s.names _ _).2 rfl⟩
  · intro r
    rw [hr,was]
    cases ho : s.owner r with
    | none => simp [Slots.atSlot,ho]
    | some i =>
      simp only [Slots.atSlot,ho]
      split
      · rfl
      next hn => exact (keep i (lt_of_not_ge hn)).symm
  · rw [nlen _ occupied,hc]
  · exact (nlen _ occupied).symm

theorem register_routes {ι h} (s : Slots ι h) (new : ι → WithTop ℝ) (q : Tree h)
    (v : Valid q) (u : ℝ) (later : ∀ i, ↑u < new i) (r : Route h) :
    r ∈ (register s new q v u later).popped ↔ read q r ≤ ↑u := by
  unfold register
  apply (drain_spec ..).2.2.1

end DCH.Kinetic.Tournament
