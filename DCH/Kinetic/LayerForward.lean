module

public import DCH.Kinetic.LayerQuery

/-! Public layer queries preserve the full invariant and update the time
of the internal store. Empty slots and empty live blocks stay vacant. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild Cslib.Algorithms.Lean

def Layer.nextName {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (u : ℝ) (r : Route h) :=
  ((ownerSlots s.secondary.records).owner r).map (fun i => P.name (s.scanSlot P u i).loc)

theorem Layer.forward_handles {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h)
    (ok : s.OK P) (u : ℝ) (hu : t ≤ u) (r : Route h) :
    r ∈ (s.forward P ok u hu).handles ↔ read s.secondary.events r ≤ ↑u := by
  rw [Layer.forward_eq]
  exact register_routes ..

def Layer.advance {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P)
    (u : ℝ) (hu : t ≤ u) : TimeM ℕ (Layer K A u h × Option Point) :=
  let raw := s.forward P ok u hu
  let spec := (s.forward_correct P ok u hu _ (le_refl _)).1
  let snap : Snapshot A (some u) h := ⟨raw.events,spec.1,raw.records,raw.metadata,
    ⟨raw.secondary,spec.2.2.2.1⟩⟩
  let refs := (s.refs.install (s.nextName P u) raw.handles).ret
  ⟨(⟨s.ranks,s.free,s.blocks,snap,refs⟩,raw.answer),raw.steps⟩

theorem advance_valid {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P)
    (u : ℝ) (hu : t ≤ u) :
    let out := s.advance P ok u hu
    out.ret.1.OK P ∧ Minimum (s.live P) u out.ret.2 := by
  let src := s.secondary.records
  let r := s.forward P ok u hu
  let Q := Queue.model (s.answers P ok)
  let prev (i : Occupied src) := P.prev (s.blocks.get i.val)
  let a := ForwardAnswer Q hu prev
  obtain ⟨rep,minim,_⟩ := s.forward_correct P ok u hu _ le_rfl
  obtain ⟨_,ev,entry,_,active,held⟩ := rep
  change ∀ i, read r.events i = (ownerSlots src).atSlot (fun j => (a j).expires) i at ev
  change ∀ i, r.records.get i = (ownerSlots src).payload (fun j => record (a j)) i at entry
  have present (j : Route h) (hh : (src.get j).isSome) :
      r.records.get j = some (record (a ⟨j,hh⟩)) := by simp [entry,Slots.payload,ownerSlots,hh]
  have absent (j : Route h) (hh : ¬(src.get j).isSome) : r.records.get j = none := by
    simp [entry,Slots.payload,ownerSlots,hh]
  refine ⟨⟨ok.distinct,ok.complete,ok.apart,ok.positive,ok.unused,?_,?_,?_,?_,?_⟩,minim⟩
  · intro j
    change SeekOK (P.lines (s.blocks.get j)) u (r.records.get j)
    by_cases hh : (src.get j).isSome
    · let i : Occupied src := ⟨j,hh⟩
      rw [present j hh]
      exact ⟨by simp; exact Finset.nonempty_iff_ne_empty.mp ⟨_,(a i).stored⟩,
        fun v eq => ⟨a i,Option.some.inj eq⟩⟩
    · rw [absent j hh]
      exact ⟨by simp [(ok.answers j).vacant.1 (Option.not_isSome_iff_eq_none.mp hh)],by simp⟩
  · intro j
    change read r.events j = endpoint (r.records.get j)
    rw [ev,entry]; unfold Slots.atSlot Slots.payload
    cases (ownerSlots src).owner j <;> rfl
  · change r.metadata.active = entriesAt r.records s.ranks.flatten
    change r.metadata.active = Finset.univ.image (fun i => (a i).line) at active
    rw [active]; ext q
    simp only [Finset.mem_image,Finset.mem_univ,true_and,mem_entries]
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨i.val,s.occupied_mem P ok i,?_⟩
      rw [present _ i.property]; simp [entrySet,record]
    · rintro ⟨j,_,hm⟩
      by_cases hh : (src.get j).isSome
      · let i : Occupied src := ⟨j,hh⟩
        refine ⟨i,?_⟩; simpa [present j hh,entrySet,record,eq_comm,i] using hm
      · simp [absent j hh,entrySet] at hm
  · exact (s.family_live P ok) ▸ held
  · intro j
    change SlotCursor P (s.blocks.get j) (r.records.get j) ((s.refs.install (s.nextName P u) r.handles).ret.get j)
    rw [(s.refs.install_spec ..).1]
    by_cases touched : j ∈ r.handles
    · rw [ite_eq_left touched]
      by_cases hh : (src.get j).isSome
      · let i : Occupied src := ⟨j,hh⟩
        have nxt := s.scanSlot_ok P ok u hu i
        have output : record (a i) = (P.point (s.scanSlot P u i).loc,(s.scanSlot P u i).expires) := by
          rw [show a i = _ from forward_walk_eq Q hu prev i]
          exact nxt.2.1.symm
        have name : s.nextName P u j = some (P.name (s.scanSlot P u i).loc) := by
          simp [Layer.nextName,ownerSlots,i,show (s.secondary.records.get j).isSome from hh]
        rw [present j hh,show record (a ⟨j,hh⟩) = _ from output,name]
        simp only [SlotCursor,P.restore_name,and_true]
        exact nxt.1
      · rw [absent j hh]
        have none : s.nextName P u j = none := by
          simp [Layer.nextName,ownerSlots,show ¬(s.secondary.records.get j).isSome from hh]
        rw [none]; trivial
    · rw [ite_eq_right touched]
      have future := lt_of_not_ge (fun expired => touched ((s.forward_handles P ok u hu j).2 expired))
      by_cases hh : (src.get j).isSome
      · let i : Occupied src := ⟨j,hh⟩
        have old : src.get j = some (record (Q.answers i)) := (Option.some_get hh).symm
        have exp : ↑u < (Q.answers i).expires := by
          rw [ok.keys] at future
          change ↑u < endpoint (src.get j) at future
          simpa [old,endpoint,record] using future
        rw [present j hh,show record (a ⟨j,hh⟩) = _ from forward_keep Q hu prev i exp,←old]
        exact ok.located j
      · have empty := Option.not_isSome_iff_eq_none.mp hh
        rw [absent j hh,←empty]
        exact ok.located j

end DCH.Kinetic
