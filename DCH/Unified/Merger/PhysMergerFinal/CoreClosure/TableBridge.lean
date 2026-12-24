module
public import DCH.Unified.Merger.PhysMergerFinal.CoreClosure.PlacementBridge
import Mathlib.Tactic

@[expose] public section
namespace DCH.Unified.Merger.PhysMergerFinal.CoreClosure
open DisjointCore DisjointCoreFront
open DCH.Unified.JoinDelete SpineCore SpineCore.Init SpineBack
open TieBookWrapper (Heap)
open scoped Classical

variable {old y : Data} {oldTab tab : IncidentTable}

/-- Reuse retained owner slots when the contact and source owners match. -/
theorem ownerSlots_of_local {retained : Finset Loc}
    (prior : ∀ v ∈ old.all, OwnerSlots old v (oldTab v))
    (keep : ∀ v ∈ y.all, v ∈ retained → v ∈ old.all ∧ tab v = oldTab v ∧
      (∀ d, byContact y v d = byContact old v d) ∧
      (∀ d, bySource y v d = bySource old v d))
    (updated : ∀ v ∈ y.all, v ∉ retained → OwnerSlots y v (tab v)) :
    ∀ v ∈ y.all, OwnerSlots y v (tab v) := by
  intro v m
  by_cases retainedV : v ∈ retained
  · obtain ⟨oldV, entry, contact, source⟩ := keep v m retainedV
    obtain ⟨left, right, before, after⟩ := prior v oldV
    exact ⟨by rw [entry, contact]; exact left, by rw [entry, contact]; exact right,
      by rw [entry, source]; exact before, by rw [entry, source]; exact after⟩
  · exact updated v m retainedV

/-- A retained origin port keeps its value and the archive witnesses for its
side. The archive may change at sites that do not witness this origin. -/
theorem originsExact_of_local {retained : Finset Loc}
    (prior : Origins.Exact old oldTab)
    (keep : ∀ v ∈ y.all, v ∈ retained → v ∈ old.all ∧
      (∀ b, Origins.get (tab v) b = Origins.get (oldTab v) b) ∧
      ∀ b s, OriginAt s b v → (s ∈ y.both ↔ s ∈ old.both))
    (updated : ∀ v ∈ y.all, v ∉ retained → ∀ b i,
      Origins.get (tab v) b = some i ↔ ∃ s ∈ y.both, OriginAt s b v ∧ i = s.addr) :
    Origins.Exact y tab := by
  intro v m b i
  by_cases retainedV : v ∈ retained
  · obtain ⟨oldV, entry, sites⟩ := keep v m retainedV
    rw [entry, prior v oldV b i]
    constructor
    · rintro ⟨s, ms, origin, addr⟩
      exact ⟨s, (sites b s origin).mpr ms, origin, addr⟩
    · rintro ⟨s, ms, origin, addr⟩
      exact ⟨s, (sites b s origin).mp ms, origin, addr⟩
  · exact updated v m retainedV b i

/-- Reuse a retained slot when both the stored hits and the expected hits
agree. For shortcuts, a retained slot may carry a different cut record. -/
theorem hitIndex_of_local {retainedLane : Bool → Finset Loc} {retainedCut : Bool → Finset Cut}
    (prior : HitIndex old oldTab)
    (keepLane : ∀ d, ∀ v ∈ y.lane d, v ∈ retainedLane d → v ∈ old.lane d ∧
      (tab v).hitSites.read = (oldTab v).hitSites.read ∧
      hitList (y.archive (!d)) (y.segment d v) = hitList (old.archive (!d)) (old.segment d v))
    (keepCut : ∀ d, ∀ c ∈ y.cuts d, c ∈ retainedCut d → ∃ a ∈ old.cuts d,
      c.hitSites.read = a.hitSites.read ∧
      hitList (y.archive (!d)) c.edge = hitList (old.archive (!d)) a.edge)
    (updateLane : ∀ d, ∀ v ∈ y.lane d, v ∉ retainedLane d →
      (tab v).hitSites.read.Perm (hitList (y.archive (!d)) (y.segment d v)))
    (updateCut : ∀ d, ∀ c ∈ y.cuts d, c ∉ retainedCut d →
      c.hitSites.read.Perm (hitList (y.archive (!d)) c.edge)) :
    HitIndex y tab := by
  constructor
  · intro d v m
    by_cases retainedV : v ∈ retainedLane d
    · obtain ⟨oldV, stored, expected⟩ := keepLane d v m retainedV
      rw [stored, expected]
      exact prior.segment d v oldV
    · exact updateLane d v m retainedV
  · intro d c m
    by_cases retainedC : c ∈ retainedCut d
    · obtain ⟨a, oldC, stored, expected⟩ := keepCut d c m retainedC
      rw [stored, expected]
      exact prior.shortcut d a oldC
    · exact updateCut d c m retainedC

/-- Each touched cache uses the lane patch for field 8. Clearing that field
restores the nil port of the placed row and preserves the remaining mask. -/
theorem mask_clean_of_local {w : SpineBack.Window} {g placed h : Heap}
    (placement : Placement g placed y.all.toFinset tab)
    (mask : Mask placed h (schedule y)) (touched : w.touched ⊆ y.all) :
    Mask placed (w.clean h) (schedule y) := by
  have permit {v : Loc} (mv : v ∈ y.all) : Allowed placed (schedule y) v.cache 8 := by
    obtain ⟨d, md⟩ : ∃ d, v ∈ y.lane d :=
      (List.mem_append.mp mv).elim (fun m => ⟨false, m⟩) (fun m => ⟨true, m⟩)
    have patch : (⟨v.cache, 8, 8⟩ : Patch) ∈ (jobs y d .lane).map Phase.lane.patch :=
      List.mem_map.mpr ⟨laneEntry v, List.mem_map_of_mem md, rfl⟩
    refine ⟨by decide, ⟨_, placement.cache v (List.mem_toFinset.mpr mv), rfl⟩,
      ⟨v.cache, 8, 8⟩, ?_, rfl, .inl rfl⟩
    cases d <;> simp only [schedule, List.mem_append] <;> tauto
  have clear (vs : List Loc) (sub : vs ⊆ y.all) (heap : Heap)
      (current : Mask placed heap (schedule y)) : Mask placed (Wipe.wipe heap vs) (schedule y) := by
    induction vs generalizing heap with
    | nil => exact current
    | cons v vs ih =>
      have next : Mask placed (updField heap (some v.cache) 8 .nil) (schedule y) :=
        install (q := none) current
          (fun _ eq => Option.some.inj eq ▸ permit (sub List.mem_cons_self)) (by simp [Valid])
      exact ih (fun _ m => sub (.tail _ m)) _ next
  exact clear w.touched touched h mask

end DCH.Unified.Merger.PhysMergerFinal.CoreClosure
