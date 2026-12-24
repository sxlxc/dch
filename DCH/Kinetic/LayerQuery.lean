module

public import DCH.Kinetic.LayerCursor

/-! Bind the physical forward operation to its layer; the slots and their
cached records determine both the input queue certificate and the output. -/

@[expose] public section

noncomputable section

namespace DCH.Kinetic

open Tournament Rebuild Envelope

def Layer.engine {K H D t h} {A : Instance H D} (s : Layer K A t h) : Engine H h :=
  ⟨s.secondary.events,s.secondary.records,s.secondary.heap.data⟩

theorem Layer.engine_ok {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P) :
    EngineRep A (ownerSlots s.secondary.records) (s.answers P ok) s.secondary.metadata s.engine := by
  let c := s.secondary.records
  have pay (j : Route h) : c.get j = (ownerSlots c).payload (fun i => record (s.answers P ok i)) j := by
    unfold Slots.payload ownerSlots
    by_cases hh : (c.get j).isSome
    · simp only [hh,dite_true,Option.map_some]
      exact (Option.some_get hh).symm
    · simp only [hh]; exact Option.not_isSome_iff_eq_none.mp hh
  refine ⟨s.secondary.valid,?_,pay,s.secondary.heap.correct,?_,(s.family_live P ok) ▸ ok.held⟩
  · intro j
    rw [show read s.engine.events j = endpoint (c.get j) from ok.keys j]
    change endpoint (c.get j) = (ownerSlots c).atSlot _ j
    apply (congrArg endpoint (pay j)).trans
    unfold Slots.payload Slots.atSlot
    cases (ownerSlots c).owner j <;> rfl
  · rw [ok.active]
    ext p
    rw [mem_entries,Finset.mem_image]
    constructor
    · rintro ⟨j,_,hp⟩
      have hh : (c.get j).isSome := by
        by_contra! hn
        have none := Option.not_isSome_iff_eq_none.mp hn
        change p ∈ entrySet (c.get j) at hp
        simp [none,entrySet] at hp
      let i : Occupied c := ⟨j,hh⟩
      have val : c.get j = some (record (s.answers P ok i)) := (Option.some_get hh).symm
      refine ⟨i,Finset.mem_univ _,?_⟩
      change p ∈ entrySet (c.get j) at hp
      simpa [val,entrySet,record,eq_comm] using hp
    · rintro ⟨i,_,rfl⟩
      refine ⟨i.val,s.occupied_mem P ok i,?_⟩
      have val : c.get i.val = some (record (s.answers P ok i)) := (Option.some_get i.property).symm
      change _ ∈ entrySet (c.get i.val); simp [val,entrySet,record]

def Layer.modelForward {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P)
    (u : ℝ) (hu : t ≤ u) :=
  let Q := Queue.model (s.answers P ok)
  let prev (i : Occupied s.secondary.records) := P.prev (s.blocks.get i.val)
  forwardData A (ownerSlots s.secondary.records) Q hu prev s.secondary.metadata s.engine (s.engine_ok P ok)

/-- Run the physical cursor scans for the event, cache and secondary
callbacks. A slot also retains the address returned by its scan. -/
def Layer.forward {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P)
    (u : ℝ) (hu : t ≤ u) : Advanced H h :=
  let scan := s.scanSlot P u
  let old (i : Occupied s.secondary.records) := ((s.secondary.records.get i.val).get i.property).1
  let next (i : Occupied s.secondary.records) : Record := (P.point (scan i).loc,(scan i).expires)
  have later (i) : ↑u < (next i).2 := by
    rw [show next i = _ from (s.scanSlot_ok P ok u hu i).2.1]
    exact (walk _ _ _ _).answer.later
  processForward A (ownerSlots s.secondary.records) u old next later (fun i => (scan i).hops)
    s.secondary.metadata s.engine s.secondary.valid s.secondary.heap.correct

theorem Layer.forward_eq {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P)
    (u : ℝ) (hu : t ≤ u) : s.forward P ok u hu = s.modelForward P ok u hu := by
  let Q := Queue.model (s.answers P ok)
  let slots := ownerSlots s.secondary.records
  let valid := s.engine_ok P ok
  let physical := physicalQueue slots Q s.engine.records valid.2.2.1
  let prev (i : Occupied s.secondary.records) :
      ∀ p ∈ upperVertices (s.family P i), Previous (s.family P i) p := P.prev (s.blocks.get i.val)
  have back (i) : physical.answers i = s.answers P ok i := getAnswer_eq slots Q.answers s.engine.records valid.2.2.1 i
  have next : (fun i => (P.point (s.scanSlot P u i).loc,(s.scanSlot P u i).expires)) =
      fun i => record (ForwardAnswer physical hu prev i) := by
    funext i
    rw [forward_walk_eq physical hu prev i,back]
    exact (s.scanSlot_ok P ok u hu i).2.1
  have hops : (fun i => (s.scanSlot P u i).hops) =
      fun i => (walk (prev i) (physical.answers i) u hu).arrivals.length := by
    funext i; rw [back]; exact (s.scanSlot_ok P ok u hu i).2.2.1
  have old : (fun i : Occupied s.secondary.records => ((s.secondary.records.get i.val).get i.property).1) =
      fun i => (physical.answers i).line := by funext i; rw [back]; rfl
  unfold forward modelForward forwardData
  dsimp only
  generalize_proofs
  congr 1

theorem Layer.forward_correct {K H D t h} {A : Instance H D} (P : Primary K) (s : Layer K A t h) (ok : s.OK P)
    (u : ℝ) (hu : t ≤ u) (B : ℕ) (cap : s.ranks.flatten.length ≤ B) :
    let raw := s.forward P ok u hu
    let Q := Queue.model (s.answers P ok)
    let prev (i : Occupied s.secondary.records) := P.prev (s.blocks.get i.val)
    let after := ForwardAnswer Q hu prev
    EngineRep A (ownerSlots s.secondary.records) after raw.metadata raw.toEngine ∧
      Minimum (s.live P) u raw.answer ∧
      raw.steps + (storeCredit A (2*B) raw.metadata raw.secondary + scanUnit A B h*scanBank (s.family P) u) ≤
        (storeCredit A (2*B) s.secondary.metadata s.secondary.heap.data + scanUnit A B h*scanBank (s.family P) t) +
        (A.factor+1) := by
  let Q := Queue.model (s.answers P ok)
  let prev (i : Occupied s.secondary.records) := P.prev (s.blocks.get i.val)
  have bound := (s.occupied_cap P ok).trans cap
  obtain ⟨rep,act,_⟩ := forwardData_ok A (ownerSlots _) (s.family_apart P ok) Q hu prev s.secondary.metadata
    s.engine (s.engine_ok P ok) B bound
  rw [Layer.forward_eq]
  exact ⟨rep,(s.family_live P ok) ▸ act,forward_amortized A (ownerSlots _) (s.family_apart P ok)
    Q hu prev s.secondary.metadata s.engine (s.engine_ok P ok) B bound⟩

end DCH.Kinetic
