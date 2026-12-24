module

public import DCH.Unified.Bootstrap.CostShadow
public import DCH.Parametric.RegistryRegister
public import DCH.Parametric.RegistryEdit
public import DCH.Parametric.RegistryEnumerate
public import DCH.IntervalTree.BucketErase
public import DCH.IntervalTree.LineRepair
import Mathlib.Tactic

/-! Polymorphic 12-field secondary fleet (`FleetRep S`), widened 12-field
incidence registry (`Registry12`), and polymorphic bucket operations
(`polyPlace`, `polyClear`, `polyReplenish`, `polyClean`, `polyRepair`,
`polyErase`) parameterized over ANY `S : PhysSecondary hp X`.

Every operation:
- invokes `S.create`, `S.insert`, `S.delete`, `S.clear` directly at `F = 12`
  via `RegisterMap.program`;
- widens `Registry.Native.allocation`, `edit`, and `enumerate` from `F = 6` to
  `F = 12` via `Barrier.widen_framed` (preserving all extra fields `6..11` and
  arbitrary outer frames);
- uses `CostShadow.mergeSort12` on `SecondaryStore.erase` half-density rebuilds
  so `S.model` agrees literally with `(db.heaps u).heap` without per-bucket
  RB-trees;
- hardware-`.release`s every temporary enumeration packet cell;
- bounds physical work + `fleetCredit` by a fixed multiple of the corresponding
  `CostShadow.costHeap D` step time. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyFleet
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open Merger.Physical.BridgeCode (Script Atom ops assign)
open CostShadow
open scoped Classical

/-! ### 1. Exact Subheap Subtraction Helper (`remRows`) -/

/-- Remove all keys in `A` from a 12-field heap `h`. -/
def dropKeys (h : Rows 12) (A : Finset ℕ) : Rows 12 :=
  Arena.clearedRows h A.toList

theorem dropKeys_lookup (h : Rows 12) (A : Finset ℕ) (i : ℕ) :
    (dropKeys h A).lookup i = if i ∈ A then none else h.lookup i := by
  simp [dropKeys, Arena.clearedRows_lookup]

theorem dropKeys_keys (h : Rows 12) (A : Finset ℕ) :
    (dropKeys h A).keys = h.keys \ A := by
  ext i
  simp only [dropKeys, Arena.clearedRows_keys, Finset.mem_sdiff, List.mem_toFinset, Finset.mem_toList]

theorem split_union {h own : Rows 12}
    (hsub : ∀ i row, own.lookup i = some row → h.lookup i = some row) :
    h = own ∪ dropKeys h own.keys ∧ own.Disjoint (dropKeys h own.keys) := by
  constructor
  · apply Finmap.ext_lookup
    intro i
    by_cases hi : i ∈ own
    · obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hi
      rw [Finmap.lookup_union_left hi, rd, hsub i row rd]
    · have hk : i ∉ own.keys := fun m => hi (Finmap.mem_keys.mp m)
      rw [Finmap.lookup_union_right hi, dropKeys_lookup, ite_eq_right hk]
  · intro i h1 h2
    have hk : i ∈ own.keys := Finmap.mem_keys.mpr h1
    have h2' : i ∈ (dropKeys h own.keys).keys := Finmap.mem_keys.mpr h2
    rw [dropKeys_keys, Finset.mem_sdiff] at h2'
    exact h2'.2 hk

theorem split_card {h own : Rows 12}
    (hsub : ∀ i row, own.lookup i = some row → h.lookup i = some row) :
    own.keys.card + (dropKeys h own.keys).keys.card = h.keys.card := by
  have hk : own.keys ⊆ h.keys := by
    intro i hi
    obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hi)
    exact Finmap.mem_of_lookup_eq_some (hsub i row rd)
  rw [dropKeys_keys, Finset.card_sdiff_of_subset hk]
  have hle := Finset.card_le_card hk
  omega

/-! ### 2. Polymorphic 12-Field Resident Fleet (`FleetRep S`) -/

section Fleet
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

structure Slot (S : PhysSecondary hp X) where
  header : ℕ
  state : S.State
  owned : Rows 12

def fleetKeys {S : PhysSecondary hp X} (resSet : Finset ℕ) (m : ℕ → Slot S) : Finset ℕ :=
  resSet.biUnion (fun r => (m r).owned.keys)

def fleetCredit {S : PhysSecondary hp X} (resSet : Finset ℕ) (m : ℕ → Slot S) : ℕ :=
  ∑ r ∈ resSet, S.credit (m r).state

def fleetCap {S : PhysSecondary hp X} (resSet : Finset ℕ) (m : ℕ → Slot S) : ℕ :=
  ∑ r ∈ resSet, S.spaceC * (1 + S.history (m r).state)

structure FleetRep (S : PhysSecondary hp X) (h : Rows 12) (resSet : Finset ℕ)
    (m : ℕ → Slot S) : Prop where
  slots : ∀ r ∈ resSet, S.At h r (m r).header (m r).state (m r).owned
  sub : ∀ r ∈ resSet, ∀ i row, (m r).owned.lookup i = some row → h.lookup i = some row
  disj : ∀ r ∈ resSet, ∀ s ∈ resSet, r ≠ s → (m r).owned.Disjoint (m s).owned
  noDir : ∀ r ∈ resSet, ∀ s ∈ resSet, s ∉ (m r).owned.keys
  blankOuter : ∀ r ∈ resSet, ∀ aRow, (m r).owned.lookup (m r).header = some aRow →
    aRow 3 = .nil ∧ aRow 5 = .nil ∧ aRow 10 = .nil ∧ aRow 11 = .nil

theorem FleetRep.empty (S : PhysSecondary hp X) (h : Rows 12) (m : ℕ → Slot S) :
    FleetRep S h ∅ m :=
  ⟨by simp, by simp, by simp, by simp, by simp⟩

theorem FleetRep.keys_sub {S : PhysSecondary hp X} {h resSet m} (f : FleetRep S h resSet m) :
    fleetKeys resSet m ⊆ h.keys := by
  intro i hi
  obtain ⟨r, hr, hri⟩ := Finset.mem_biUnion.mp hi
  obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hri)
  exact Finmap.mem_of_lookup_eq_some (f.sub r hr i row rd)

theorem FleetRep.card_eq {S : PhysSecondary hp X} {h resSet m} (f : FleetRep S h resSet m) :
    (fleetKeys resSet m).card = ∑ r ∈ resSet, (m r).owned.keys.card := by
  unfold fleetKeys
  refine Finset.card_biUnion (fun r hr s hs hne => ?_)
  dsimp [Function.onFun]
  rw [Finset.disjoint_left]
  intro i h1 h2
  exact f.disj r hr s hs hne i (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)

theorem FleetRep.live_space {S : PhysSecondary hp X} {h resSet m} (f : FleetRep S h resSet m) :
    (fleetKeys resSet m).card ≤ fleetCap resSet m := by
  rw [f.card_eq]
  exact Finset.sum_le_sum (fun r hr => S.live_space (f.slots r hr))

theorem FleetRep.other_space {S : PhysSecondary hp X} {h resSet m r}
    (f : FleetRep S h resSet m) (hr : r ∈ resSet) :
    (fleetKeys resSet m).card - (m r).owned.keys.card ≤
      ∑ s ∈ resSet.erase r, S.spaceC * (1 + S.history (m s).state) := by
  rw [f.card_eq, ← Finset.sum_erase_add _ _ hr, Nat.add_sub_cancel]
  exact Finset.sum_le_sum (fun s hs => S.live_space (f.slots s (Finset.mem_of_mem_erase hs)))

theorem fleetCap_update {S : PhysSecondary hp X} {resSet m r} (hr : r ∈ resSet) (slot' : Slot S) :
    fleetCap resSet (Function.update m r slot') + S.spaceC * (1 + S.history (m r).state) =
      fleetCap resSet m + S.spaceC * (1 + S.history slot'.state) := by
  unfold fleetCap
  rw [← Finset.sum_erase_add resSet (fun s => S.spaceC * (1 + S.history (Function.update m r slot' s).state)) hr,
      ← Finset.sum_erase_add resSet (fun s => S.spaceC * (1 + S.history (m s).state)) hr]
  have hsame : ∑ s ∈ resSet.erase r, S.spaceC * (1 + S.history (Function.update m r slot' s).state) =
      ∑ s ∈ resSet.erase r, S.spaceC * (1 + S.history (m s).state) :=
    Finset.sum_congr rfl (fun s hs => by simp [(Finset.mem_erase.mp hs).1])
  rw [hsame, Function.update_self]; omega

theorem fleetCap_update_ge {S : PhysSecondary hp X} {resSet m r} (hr : r ∈ resSet) (slot' : Slot S)
    (hle : S.history (m r).state ≤ S.history slot'.state) :
    fleetCap resSet m ≤ fleetCap resSet (Function.update m r slot') := by
  have h := fleetCap_update (m := m) hr slot'
  have hmul : S.spaceC * (1 + S.history (m r).state) ≤ S.spaceC * (1 + S.history slot'.state) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

theorem FleetRep.congr_outside {S : PhysSecondary hp X} {h h' resSet m}
    (f : FleetRep S h resSet m)
    (hdir : ∀ r ∈ resSet, ∀ rRow, h.lookup r = some rRow →
      ∃ rRow', h'.lookup r = some rRow' ∧ rRow' 1 = rRow 1 ∧ rRow' 2 = rRow 2)
    (hkeep : ∀ i ∈ fleetKeys resSet m, h'.lookup i = h.lookup i) :
    FleetRep S h' resSet m := by
  refine ⟨?_, ?_, f.disj, f.noDir, f.blankOuter⟩
  · intro r hr
    obtain ⟨_, _, ⟨rRow, rRd, r1, r2⟩, _⟩ := S.header_mem (f.slots r hr)
    obtain ⟨rRow', rRd', h1, h2⟩ := hdir r hr rRow rRd
    exact S.at_congr (f.slots r hr) ⟨rRow', rRd', h1.trans r1, h2.trans r2⟩
      (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
  · intro r hr i row rd
    have hi : i ∈ fleetKeys resSet m :=
      Finset.mem_biUnion.mpr ⟨r, hr, Finmap.mem_of_lookup_eq_some rd⟩
    exact (hkeep i hi).trans (f.sub r hr i row rd)

theorem FleetRep.update_slot {S : PhysSecondary hp X} {h h' resSet m r owned' st'}
    (f : FleetRep S h resSet m) (hr : r ∈ resSet)
    (hunion : h' = owned' ∪ dropKeys h (m r).owned.keys)
    (hdis : owned'.Disjoint (dropKeys h (m r).owned.keys))
    (hat : S.At h' r (m r).header st' owned')
    (hpres : ∀ oldA newA, (m r).owned.lookup (m r).header = some oldA →
      owned'.lookup (m r).header = some newA →
      newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11) :
    let m' := Function.update m r ⟨(m r).header, st', owned'⟩
    FleetRep S h' resSet m' ∧
    fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit st' ∧
    (∀ i, i ∉ (m r).owned.keys → i ∉ owned'.keys → h'.lookup i = h.lookup i) ∧
    (∀ s ∈ resSet, s ∉ owned'.keys) ∧
    (h'.keys \ fleetKeys resSet m') = (h.keys \ fleetKeys resSet m) := by
  let m' := Function.update m r ⟨(m r).header, st', owned'⟩
  have hkeep_drop : ∀ i, i ∉ (m r).owned.keys → i ∉ owned'.keys → h'.lookup i = h.lookup i := by
    intro i h1 h2
    have hn : i ∉ owned' := fun mem => h2 (Finmap.mem_keys.mpr mem)
    rw [hunion, Finmap.lookup_union_right hn, dropKeys_lookup, ite_eq_right h1]
  have hdir_in_drop : ∀ s ∈ resSet, s ∈ (dropKeys h (m r).owned.keys).keys := by
    intro s hs
    obtain ⟨_, _, ⟨sRow, sRd, _⟩, _⟩ := S.header_mem (f.slots s hs)
    rw [dropKeys_keys, Finset.mem_sdiff]
    exact ⟨Finmap.mem_of_lookup_eq_some sRd, f.noDir r hr s hs⟩
  have hnoDir_new : ∀ s ∈ resSet, s ∉ owned'.keys := by
    intro s hs hm
    exact hdis s (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (hdir_in_drop s hs))
  have hother_in_drop : ∀ s ∈ resSet, s ≠ r → ∀ i, i ∈ (m s).owned.keys →
      i ∈ (dropKeys h (m r).owned.keys).keys := by
    intro s hs hne i hi
    obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hi)
    rw [dropKeys_keys, Finset.mem_sdiff]
    refine ⟨Finmap.mem_of_lookup_eq_some (f.sub s hs i row rd), fun hm => ?_⟩
    exact f.disj r hr s hs hne.symm i (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp hi)
  have hfleet' : FleetRep S h' resSet m' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      by_cases hsr : s = r
      · subst hsr; simpa [m'] using hat
      · simp only [m', Function.update_of_ne hsr]
        obtain ⟨_, _, ⟨sRow, sRd, s1, s2⟩, _⟩ := S.header_mem (f.slots s hs)
        have hsd : h'.lookup s = some sRow :=
          (hkeep_drop s (f.noDir r hr s hs) (hnoDir_new s hs)).trans sRd
        exact S.at_congr (f.slots s hs) ⟨sRow, hsd, s1, s2⟩
          (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
    · intro s hs i row rd
      by_cases hsr : s = r
      · subst hsr
        simp only [m', Function.update_self] at rd
        rw [hunion, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)), rd]
      · simp only [m', Function.update_of_ne hsr] at rd
        have hin := hother_in_drop s hs hsr i (Finmap.mem_of_lookup_eq_some rd)
        have hno : i ∉ owned' := fun mem => hdis i mem (Finmap.mem_keys.mp hin)
        rw [hunion, Finmap.lookup_union_right hno, dropKeys_lookup,
          ite_eq_right (Finset.mem_sdiff.mp (dropKeys_keys h _ ▸ hin)).2]
        exact f.sub s hs i row rd
    · intro s1 hs1 s2 hs2 hne
      by_cases h1 : s1 = r
      · subst h1
        simp only [m', Function.update_self, Function.update_of_ne hne.symm]
        intro i hi1 hi2
        exact hdis i hi1 (Finmap.mem_keys.mp (hother_in_drop s2 hs2 hne.symm i (Finmap.mem_keys.mpr hi2)))
      · by_cases h2 : s2 = r
        · subst h2
          simp only [m', Function.update_self, Function.update_of_ne h1]
          intro i hi1 hi2
          exact hdis i hi2 (Finmap.mem_keys.mp (hother_in_drop s1 hs1 h1 i (Finmap.mem_keys.mpr hi1)))
        · simp only [m', Function.update_of_ne h1, Function.update_of_ne h2]
          exact f.disj s1 hs1 s2 hs2 hne
    · intro s1 hs1 s2 hs2
      by_cases h1 : s1 = r
      · subst h1; simpa [m'] using hnoDir_new s2 hs2
      · simp only [m', Function.update_of_ne h1]
        exact f.noDir s1 hs1 s2 hs2
    · intro s hs aRow rd
      by_cases hsr : s = r
      · subst hsr
        have rd' : owned'.lookup (m s).header = some aRow := by
          dsimp only [m'] at rd; rw [Function.update_self] at rd; exact rd
        obtain ⟨_, _, _, ⟨oldA, oldRd, _, _⟩⟩ := S.header_mem (f.slots s hs)
        have hbl := f.blankOuter s hs oldA oldRd
        have hp := hpres oldA aRow oldRd rd'
        exact ⟨hp.1.trans hbl.1, hp.2.1.trans hbl.2.1, hp.2.2.1.trans hbl.2.2.1, hp.2.2.2.trans hbl.2.2.2⟩
      · have rd' : (m s).owned.lookup (m s).header = some aRow := by
          dsimp only [m'] at rd; rw [Function.update_of_ne hsr] at rd; exact rd
        exact f.blankOuter s hs aRow rd'
  have hcred : fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit st' := by
    unfold fleetCredit
    rw [← Finset.sum_erase_add _ _ hr, ← Finset.sum_erase_add resSet (fun s => S.credit (m s).state) hr]
    have hsame : ∑ s ∈ resSet.erase r, S.credit (m' s).state =
        ∑ s ∈ resSet.erase r, S.credit (m s).state :=
      Finset.sum_congr rfl (fun s hs => by simp [m', (Finset.mem_erase.mp hs).1])
    rw [hsame]; simp only [m', Function.update_self]; omega
  have hnonFleet : h'.keys \ fleetKeys resSet m' = h.keys \ fleetKeys resSet m := by
    ext i
    simp only [Finset.mem_sdiff, hunion, Finmap.keys_union, dropKeys_keys, Finset.mem_union,
      fleetKeys, Finset.mem_biUnion]
    constructor
    · rintro ⟨hiO | ⟨hiH, hiNotR⟩, hnotF'⟩
      · exact (hnotF' ⟨r, hr, by simpa [m'] using hiO⟩).elim
      · refine ⟨hiH, fun ⟨s, hs, his⟩ => ?_⟩
        by_cases hsr : s = r
        · subst hsr; exact hiNotR his
        · exact hnotF' ⟨s, hs, by simpa [m', hsr] using his⟩
    · rintro ⟨hiH, hnotF⟩
      have hiNotR : i ∉ (m r).owned.keys := fun hm => hnotF ⟨r, hr, hm⟩
      refine ⟨.inr ⟨hiH, hiNotR⟩, fun ⟨s, hs, his⟩ => ?_⟩
      by_cases hsr : s = r
      · subst hsr
        simp only [m', Function.update_self] at his
        exact hdis i (Finmap.mem_keys.mp his) (Finmap.mem_keys.mp (by rw [dropKeys_keys, Finset.mem_sdiff]; exact ⟨hiH, hiNotR⟩))
      · simp only [m', Function.update_of_ne hsr] at his
        exact hnotF ⟨s, hs, his⟩
  exact ⟨hfleet', hcred, hkeep_drop, hnoDir_new, hnonFleet⟩

theorem FleetRep.add_slot {S : PhysSecondary hp X} {h h' resSet m r a owned_r} {rRow : Fin 12 → Word}
    (f : FleetRep S h resSet m) (hrFresh : r ∉ resSet)
    (hrNotFleet : r ∉ fleetKeys resSet m)
    (hrLk : h.lookup r = some rRow)
    (hunion : h' = owned_r ∪ (h.insert r (Function.update (Function.update rRow 1 (.ptr a)) 2 (.ptr a))))
    (hdis : owned_r.Disjoint h)
    (hat : S.At h' r a S.emptyState owned_r)
    (hblank : ∀ aRow, owned_r.lookup a = some aRow →
      aRow 3 = .nil ∧ aRow 5 = .nil ∧ aRow 10 = .nil ∧ aRow 11 = .nil) :
    let m' := Function.update m r ⟨a, S.emptyState, owned_r⟩
    FleetRep S h' (insert r resSet) m' ∧
    fleetCredit (insert r resSet) m' = fleetCredit resSet m ∧
    (∀ s ∈ resSet, s ∉ owned_r.keys) := by
  let m' := Function.update m r ⟨a, S.emptyState, owned_r⟩
  let hBase := h.insert r (Function.update (Function.update rRow 1 (.ptr a)) 2 (.ptr a))
  have hrNo : r ∉ owned_r.keys := (S.header_mem hat).2.1
  have hnoDir_new : ∀ s ∈ insert r resSet, s ∉ owned_r.keys := by
    intro s hs hm
    rcases Finset.mem_insert.mp hs with rfl | hsOld
    · exact hrNo hm
    · obtain ⟨_, _, ⟨sRow, sRd, _⟩, _⟩ := S.header_mem (f.slots s hsOld)
      exact hdis s (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some sRd))
  have hkeepOld : ∀ i ∈ h.keys, i ≠ r → h'.lookup i = h.lookup i := by
    intro i hi hne
    have hno : i ∉ owned_r := fun mem => hdis i mem (Finmap.mem_keys.mp hi)
    rw [hunion, Finmap.lookup_union_right hno, Finmap.lookup_insert_of_ne _ hne]
  have hfleet' : FleetRep S h' (insert r resSet) m' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      rcases Finset.mem_insert.mp hs with hsr | hsOld
      · subst hsr; simpa [m'] using hat
      · have hne : s ≠ r := fun eq => hrFresh (eq ▸ hsOld)
        simp only [m', Function.update_of_ne hne]
        obtain ⟨_, _, ⟨sRow, sRd, s1, s2⟩, _⟩ := S.header_mem (f.slots s hsOld)
        exact S.at_congr (f.slots s hsOld)
          ⟨sRow, (hkeepOld s (Finmap.mem_of_lookup_eq_some sRd) hne).trans sRd, s1, s2⟩
          (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
    · intro s hs i row rd
      rcases Finset.mem_insert.mp hs with hsr | hsOld
      · subst hsr
        simp only [m', Function.update_self] at rd
        rw [hunion, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd)), rd]
      · have hne : s ≠ r := fun eq => hrFresh (eq ▸ hsOld)
        simp only [m', Function.update_of_ne hne] at rd
        have hhi := f.sub s hsOld i row rd
        have hneR : i ≠ r := fun eq => hrNotFleet (eq ▸ Finset.mem_biUnion.mpr ⟨s, hsOld, Finmap.mem_of_lookup_eq_some rd⟩)
        exact (hkeepOld i (Finmap.mem_of_lookup_eq_some hhi) hneR).trans hhi
    · intro s1 hs1 s2 hs2 hne
      rcases Finset.mem_insert.mp hs1 with h1r | hs1'
      · subst h1r
        have hne2 : s2 ≠ s1 := hne.symm
        have hs2' : s2 ∈ resSet := (Finset.mem_insert.mp hs2).resolve_left hne2
        simp only [m', Function.update_self, Function.update_of_ne hne2]
        intro i hi1 hi2
        obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hi2
        exact hdis i hi1 (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some (f.sub s2 hs2' i row rd)))
      · rcases Finset.mem_insert.mp hs2 with h2r | hs2'
        · subst h2r
          have hne1 : s1 ≠ s2 := hne
          simp only [m', Function.update_self, Function.update_of_ne hne1]
          intro i hi1 hi2
          obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hi1
          exact hdis i hi2 (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some (f.sub s1 hs1' i row rd)))
        · have hne1 : s1 ≠ r := fun eq => hrFresh (eq ▸ hs1')
          have hne2 : s2 ≠ r := fun eq => hrFresh (eq ▸ hs2')
          simp only [m', Function.update_of_ne hne1, Function.update_of_ne hne2]
          exact f.disj s1 hs1' s2 hs2' hne
    · intro s1 hs1 s2 hs2
      rcases Finset.mem_insert.mp hs1 with h1r | hs1'
      · subst h1r; simpa [m'] using hnoDir_new s2 hs2
      · have hne1 : s1 ≠ r := fun eq => hrFresh (eq ▸ hs1')
        simp only [m', Function.update_of_ne hne1]
        rcases Finset.mem_insert.mp hs2 with h2r | hs2'
        · subst h2r; intro hm; exact hrNotFleet (Finset.mem_biUnion.mpr ⟨s1, hs1', hm⟩)
        · exact f.noDir s1 hs1' s2 hs2'
    · intro s hs aRow rd
      rcases Finset.mem_insert.mp hs with hsr | hsOld
      · subst hsr
        have rd' : owned_r.lookup a = some aRow := by
          dsimp only [m'] at rd; rw [Function.update_self] at rd; exact rd
        exact hblank aRow rd'
      · have hne : s ≠ r := fun eq => hrFresh (eq ▸ hsOld)
        have rd' : (m s).owned.lookup (m s).header = some aRow := by
          dsimp only [m'] at rd; rw [Function.update_of_ne hne] at rd; exact rd
        exact f.blankOuter s hsOld aRow rd'
  have hcred : fleetCredit (insert r resSet) m' = fleetCredit resSet m := by
    unfold fleetCredit
    rw [Finset.sum_insert hrFresh]
    simp only [m', Function.update_self, S.empty_spec.2.2.2, Nat.zero_add]
    exact Finset.sum_congr rfl (fun s hs => by
      have hne : s ≠ r := fun eq => hrFresh (eq ▸ hs)
      simp [Function.update_of_ne hne])
  exact ⟨hfleet', hcred, fun s hs => hnoDir_new s (Finset.mem_insert_of_mem hs)⟩

end Fleet

/-! ### 3. Widened 12-Field Incidence Registry (`Registry12`) -/

section Registry12

private theorem finmap_eq_empty_of_keys {h : Rows 12} (hk : h.keys = ∅) : h = ∅ := by
  apply Finmap.ext_lookup
  intro a
  simp only [Finmap.lookup_empty]
  apply Finmap.lookup_eq_none.mpr
  intro m
  have : a ∈ (∅ : Finset ℕ) := hk ▸ Finmap.mem_keys.mpr m
  simp at this

private theorem mem_of_mem_erase {h : Rows 12} {a b : ℕ} (hm : b ∈ h.erase a) : b ∈ h :=
  (Finmap.mem_erase.mp hm).2

private theorem card_union_disj {a b : Rows 12} (h : a.Disjoint b) :
    (a ∪ b).keys.card = a.keys.card + b.keys.card := by
  rw [Finmap.keys_union, Finset.card_union_of_disjoint]
  rw [Finset.disjoint_left]; intro x hx1 hx2; exact h x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)

private theorem insert_projectN_keys (h : Rows 12) (g : ℕ) (v : Fin 6 → Word) :
    ((Barrier.projectN 6 h).insert g v).keys = insert g h.keys := by
  ext x
  simp only [Finmap.mem_keys, Finmap.mem_insert, Finset.mem_insert]
  rw [← Finmap.mem_keys, Barrier.projectN_keys, Finmap.mem_keys]

/-- Explicit high scratch register lists in `Store 15 12` so `ClearRegisters.code` + `ClearRegisters.runs`
give instant `O(1)` register sanitization with zero `List.finRange` reduction. -/
def highRegs15_1 : List (Fin 15) := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
def highRegs15_2 : List (Fin 15) := [2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
def highRegs15_3 : List (Fin 15) := [3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]

def regAlloc12 (isHead : Bool) : Routine 15 12 :=
  .seq 14 ((ClearRegisters.code (F := 12) highRegs15_3).code 14)
    (Barrier.widen (Registry.Native.allocation isHead) 6)

def regEdit12 (w : Registry.Field) : Routine 15 12 :=
  .seq 14 ((ClearRegisters.code (F := 12) highRegs15_2).code 14)
    (Barrier.widen (Registry.Native.edit w) 6)

def regEnum12 (k : Registry.Native.Lane) : Routine 15 12 :=
  .seq 14 ((ClearRegisters.code (F := 12) highRegs15_1).code 14)
    (Barrier.widen (Registry.Native.enumerate k) 6)

/-- Helper: reconstruct `owned'` after `Barrier.widen_framed` on `owned ∪ frame`. -/
private theorem widen_reconstruct {frame : Rows 12} {tHeap : Rows 6}
    (sHeap : Rows 12) (g : ℕ)
    (hframe_eq : ∀ i ∈ frame.keys,
      ((RecordFields.heap (Barrier.extraN 6 sHeap) tHeap).erase g).lookup i = frame.lookup i) :
    let outHeap := (RecordFields.heap (Barrier.extraN 6 sHeap) tHeap).erase g
    let owned' := Arena.clearedRows outHeap frame.keys.toList
    outHeap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
    owned'.keys = outHeap.keys \ frame.keys ∧
    (∀ i ∉ frame.keys, owned'.lookup i = outHeap.lookup i) := by
  let outHeap := (RecordFields.heap (Barrier.extraN 6 sHeap) tHeap).erase g
  let owned' := Arena.clearedRows outHeap frame.keys.toList
  have hkeys : owned'.keys = outHeap.keys \ frame.keys := by
    ext i; simp [owned', Arena.clearedRows_keys]
  have hlk : ∀ i ∉ frame.keys, owned'.lookup i = outHeap.lookup i := by
    intro i hi; simp [owned', Arena.clearedRows_lookup, hi]
  have hdis' : owned'.Disjoint frame := by
    intro i h1 h2
    have h1' := Finmap.mem_keys.mpr h1
    rw [hkeys, Finset.mem_sdiff] at h1'
    exact h1'.2 (Finmap.mem_keys.mpr h2)
  have hunion : outHeap = owned' ∪ frame := by
    apply Finmap.ext_lookup
    intro i
    by_cases hf : i ∈ frame.keys
    · have hno : i ∉ owned' := fun m => hdis' i m (Finmap.mem_keys.mp hf)
      rw [Finmap.lookup_union_right hno, hframe_eq i hf]
    · by_cases ho : i ∈ owned'
      · rw [Finmap.lookup_union_left ho, hlk i hf]
      · have hnoOut : i ∉ outHeap := by
          intro m; apply ho; rw [← Finmap.mem_keys, hkeys, Finset.mem_sdiff]
          exact ⟨Finmap.mem_keys.mpr m, hf⟩
        have hnoFr : i ∉ frame := fun m => hf (Finmap.mem_keys.mpr m)
        rw [Finmap.lookup_union_right ho, Finmap.lookup_eq_none.mpr hnoOut,
          Finmap.lookup_eq_none.mpr hnoFr]
  exact ⟨hunion, hdis', hkeys, hlk⟩

theorem regEdit12_runs (w : Registry.Field) (s : Store 15 12)
    {c e state i} {owned frame : Rows 12}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hat : Registry.Native.At c e (Barrier.projectN 6 owned) state)
    (hregIn : ∀ k r, r ∈ c.nodes.live → Registry.Native.loc c k r ∈ owned.keys)
    (hown6 : ∀ j row, owned.lookup j = some row →
      ∀ f : Fin 6, ∀ addr, row (Fin.castAdd 6 f) = .ptr addr → addr ∈ owned.keys)
    (hline : Incidence.Ref.line i ∈ c.nodes.live)
    (dest : Option ℕ) (hroom : Registry.Native.Room c dest)
    (hptr : s.reg 0 = .ptr (c.nodes.address (.line i)))
    (htgt : s.reg 1 = Registry.Native.page c dest) :
    ∃ t owned',
      (regEdit12 w).Runs s t 165 (s.size + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      Registry.Native.At c e (Barrier.projectN 6 owned') (Registry.edit w state i dest).ret ∧
      owned'.keys = owned.keys ∧
      (∀ j, j ∉ c.areaAll → owned'.lookup j = owned.lookup j) ∧
      (∀ j row, owned.lookup j = some row →
        ∃ row', owned'.lookup j = some row' ∧
          ∀ f : Fin 6, row' (Fin.natAdd 6 f) = row (Fin.natAdd 6 f)) ∧
      t.reg 0 = s.reg 0 ∧ t.reg 1 = s.reg 1 := by
  let s1 : Store 15 12 := ClearRegisters.clean s highRegs15_2
  have step1 := ClearRegisters.runs s highRegs15_2 14
  have hs1h : s1.heap = s.heap := rfl
  have hs1low : ∀ r : Fin 14, r.val < 2 → s1.reg (Fin.castAdd 1 r) = s.reg (Fin.castAdd 1 r) := by
    intro r hr; fin_cases r <;> simp_all [s1, ClearRegisters.clean, highRegs15_2]
  have hs1high : ∀ r : Fin 14, 2 ≤ r.val → s1.reg (Fin.castAdd 1 r) = .nil := by
    intro r hr; fin_cases r <;> simp_all [s1, ClearRegisters.clean, highRegs15_2]
  let g := s1.heap.keys.sup Nat.succ
  have hfresh : g ∉ s1.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have hfreshO : g ∉ owned.keys := fun hi => hfresh (by rw [hs1h, hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hi)
  let baseH : Rows 6 := (Barrier.projectN 6 s1.heap).insert g (fun _ => .nil)
  have hbk : baseH.keys = insert g s1.heap.keys := insert_projectN_keys s1.heap g _
  have hbase_at : Registry.Native.At c e baseH state := by
    apply hat.mono
    intro k r hr
    have hmemO : Registry.Native.loc c k r ∈ owned.keys := hregIn k r hr
    have hneG : Registry.Native.loc c k r ≠ g := fun eq => hfreshO (eq ▸ hmemO)
    rw [Finmap.lookup_insert_of_ne _ hneG, Barrier.projectN_lookup, hs1h, hheap,
      Finmap.lookup_union_left (Finmap.mem_keys.mp hmemO), Barrier.projectN_lookup]
  let baseS : Store 14 6 := ⟨(Store.base (R := 14) (K := 1) s1).reg, baseH⟩
  have hb0 : baseS.reg 0 = .ptr (c.nodes.address (.line i)) := (hs1low 0 (by decide)).trans hptr
  have hb1 : baseS.reg 1 = Registry.Native.page c dest := (hs1low 1 (by decide)).trans htgt
  obtain ⟨t6, run6, hat6, hkeys6, haway6, ht6_0, ht6_1⟩ :=
    Registry.Native.edit_runs w hbase_at hline dest hroom hb0 hb1
  have hregs1 : ∀ r : Fin 14, ∀ a, s1.reg (Fin.castAdd 1 r) = .ptr a → a ∈ owned.keys := by
    intro r a hr
    by_cases hlt : r.val < 2
    · interval_cases rv : r.val
      · have hr' : r = 0 := Fin.ext rv
        subst hr'
        have eq := ((hs1low 0 (by decide)).trans hptr).symm.trans hr
        obtain rfl := Word.ptr.inj eq
        exact hregIn none (.line i) hline
      · have hr' : r = 1 := Fin.ext rv
        subst hr'
        have eq := ((hs1low 1 (by decide)).trans htgt).symm.trans hr
        cases dest with
        | none => simp [Registry.Native.page, Incidence.Native.ownerWord] at eq
        | some u =>
          simp only [Registry.Native.page, Incidence.Native.ownerWord, Option.map_some,
            Option.getD_some, Word.ptr.injEq] at eq
          subst eq; exact hregIn none (.head u) (hroom u rfl)
    · rw [hs1high r (by omega)] at hr; cases hr
  obtain ⟨runW, hgLive, hprojOut, hframeOut, hrowOut⟩ :=
    Barrier.widen_framed (Registry.Native.edit w) 6 s1 (hs1h.trans hheap) hdis hregs1 hown6 run6
  let outHeap := (RecordFields.heap (Barrier.extraN 6 s1.heap) t6.heap).erase g
  let outReg : Fin 15 → Word :=
    (Store.extend (R := 14) (K := 1) (F := 12) ⟨t6.reg, outHeap⟩ (fun _ => .ptr g)).reg
  obtain ⟨hunion', hdis', hkeys', hlk'⟩ :=
    widen_reconstruct s1.heap g hframeOut
  let owned' := Arena.clearedRows outHeap frame.keys.toList
  have houtKeys : outHeap.keys = s1.heap.keys := by
    rw [← Barrier.projectN_keys 6 outHeap, hprojOut, Finmap.keys_erase, hkeys6,
      show baseS.heap.keys = insert g s1.heap.keys from hbk]
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert]
    constructor
    · rintro ⟨hne, rfl | hx⟩
      · exact (hne rfl).elim
      · exact hx
    · intro hx; exact ⟨fun eq => hfresh (by change x = g at eq; subst eq; exact hx), .inr hx⟩
  have hownKeys' : owned'.keys = owned.keys := by
    rw [hkeys', houtKeys, hs1h, hheap, Finmap.keys_union]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hx | hf, hnf⟩
      · exact hx
      · exact (hnf hf).elim
    · intro hx; exact ⟨.inl hx, fun hf => hdis x (Finmap.mem_keys.mp hx) (Finmap.mem_keys.mp hf)⟩
  have hat' : Registry.Native.At c e (Barrier.projectN 6 owned') (Registry.edit w state i dest).ret := by
    apply hat6.mono
    intro k r hr
    have hmemO : Registry.Native.loc c k r ∈ owned.keys := hregIn k r hr
    have hneF : Registry.Native.loc c k r ∉ frame.keys :=
      fun hf => hdis _ (Finmap.mem_keys.mp hmemO) (Finmap.mem_keys.mp hf)
    have hneG : Registry.Native.loc c k r ≠ g := fun eq => hfreshO (eq ▸ hmemO)
    rw [Barrier.projectN_lookup, hlk' _ hneF, ← Barrier.projectN_lookup, hprojOut,
      Finmap.lookup_erase_ne hneG]
  have hbaseSz : baseS.size = s.size + 1 := by
    change baseH.keys.card = s.heap.keys.card + 1
    rw [hbk, Finset.card_insert_of_notMem hfresh, hs1h]
  have hwhole : (regEdit12 w).Runs s ⟨outReg, outHeap⟩ (2 * highRegs15_2.length + 1 + (135 + 4))
      (max s.size (max (s1.size + 1) baseS.size)) :=
    Routine.seq_runs 14 step1 runW
  refine ⟨⟨outReg, outHeap⟩, owned',
    hwhole.mono (by decide) (by rw [hbaseSz, show s1.size = s.size from rfl]; omega),
    hunion', hdis', hat', hownKeys', ?_, ?_, ?_, ?_⟩
  · intro j hj
    by_cases hjo : j ∈ owned.keys
    · have hjF : j ∉ frame.keys := fun hf => hdis j (Finmap.mem_keys.mp hjo) (Finmap.mem_keys.mp hf)
      have hjG : j ≠ g := fun eq => hfreshO (eq ▸ hjo)
      have hjT : j ∈ t6.heap.keys := by
        rw [hkeys6, show baseS.heap.keys = insert g s1.heap.keys from hbk, Finset.mem_insert]
        exact .inr (by rw [hs1h, hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hjo)
      rw [hlk' j hjF, hrowOut j hjT hjG, haway6 j hj, Finmap.lookup_insert_of_ne _ hjG,
        Barrier.projectN_lookup, hs1h, hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp hjo)]
      obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hjo)
      rw [rd, Option.map_some, Option.map_some]
      congr 1
      have hex : Barrier.extraN 6 (owned ∪ frame) j = Barrier.extraRow 6 row := by
        simp [Barrier.extraN, Finmap.lookup_union_left (Finmap.mem_keys.mp hjo), rd]
      rw [hex, Barrier.extend_split]
    · have hjO' : j ∉ owned'.keys := hownKeys'.symm ▸ hjo
      rw [Finmap.lookup_eq_none.mpr (fun m => hjO' (Finmap.mem_keys.mpr m)),
        Finmap.lookup_eq_none.mpr (fun m => hjo (Finmap.mem_keys.mpr m))]
  · intro j row rd
    have hjo : j ∈ owned.keys := Finmap.mem_of_lookup_eq_some rd
    have hjF : j ∉ frame.keys := fun hf => hdis j (Finmap.mem_keys.mp hjo) (Finmap.mem_keys.mp hf)
    have hjG : j ≠ g := fun eq => hfreshO (eq ▸ hjo)
    have hjT : j ∈ t6.heap.keys := by
      rw [hkeys6, show baseS.heap.keys = insert g s1.heap.keys from hbk, Finset.mem_insert]
      exact .inr (by rw [hs1h, hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hjo)
    obtain ⟨r6, rd6⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hjT)
    refine ⟨RecordFields.extend r6 (Barrier.extraN 6 s1.heap j), ?_, ?_⟩
    · rw [hlk' j hjF, hrowOut j hjT hjG, rd6]; rfl
    · intro f
      rw [RecordFields.last]
      simp [Barrier.extraN, hs1h, hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp hjo), rd,
        Barrier.extraRow]
  · change outReg (Fin.castAdd 1 (0 : Fin 14)) = s.reg 0
    simp only [outReg, Store.extend, Fin.addCases_left]
    exact ht6_0.trans (hs1low 0 (by decide))
  · change outReg (Fin.castAdd 1 (1 : Fin 14)) = s.reg 1
    simp only [outReg, Store.extend, Fin.addCases_left]
    exact ht6_1.trans (hs1low 1 (by decide))

theorem regEnum12_runs (k : Registry.Native.Lane) (s : Store 15 12)
    {c e state u book} {owned frame : Rows 12} {point : ℕ → Point}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hat : Registry.Native.At c e (Barrier.projectN 6 owned) state)
    (hregIn : ∀ l r, r ∈ c.nodes.live → Registry.Native.loc c l r ∈ owned.keys)
    (hown6 : ∀ j row, owned.lookup j = some row →
      ∀ f : Fin 6, ∀ addr, row (Fin.castAdd 6 f) = .ptr addr → addr ∈ owned.keys)
    (hrep : Incidence.Rep (k.get state) book)
    (hscope : Incidence.Native.Scoped (c.sites k) book)
    (hlines : ∀ i, Incidence.Ref.line i ∈ c.nodes.live →
      ∃ lRow, owned.lookup (c.nodes.address (.line i)) = some lRow ∧
        lRow 4 = .scalar (point i).1 ∧ lRow 5 = .scalar (point i).2)
    (hhead : Incidence.Ref.head u ∈ c.nodes.live)
    (hptr : s.reg 0 = .ptr (c.nodes.address (.head u))) :
    ∃ (t : Store 15 12) (pktRows : Rows 12) (xs : List Registry.Native.Entry),
      (regEnum12 k).Runs s t (17 * (book u).length + 45) (s.size + (book u).length + 1) ∧
      t.heap = pktRows ∪ (owned ∪ frame) ∧
      pktRows.Disjoint owned ∧ pktRows.Disjoint frame ∧
      pktRows.keys = (xs.map Registry.Native.Entry.address).toFinset ∧
      (xs.map Registry.Native.Entry.address).Nodup ∧
      xs.map Registry.Native.Entry.site = (book u).map Incidence.Ref.line ∧
      t.reg 4 = Arena.front (xs.map Registry.Native.Entry.address) .nil ∧
      t.reg 0 = s.reg 0 ∧
      (∀ j row, pktRows.lookup j = some row →
        (∀ f : Fin 6, row (Fin.natAdd 6 f) = .nil)) ∧
      ListAt t.heap
        (fun a => match xs.find? (fun x => x.address = a) with
          | some x => c.nodes.address x.site | none => 0)
        (fun a => match xs.find? (fun x => x.address = a) with
          | some x => (match x.site with | .line i => point i | .head _ => (0, 0))
          | none => (0, 0))
        (t.reg 4) (xs.map Registry.Native.Entry.address) := by
  let s1 : Store 15 12 := ClearRegisters.clean s highRegs15_1
  have step1 := ClearRegisters.runs s highRegs15_1 14
  have hs1h : s1.heap = s.heap := rfl
  have hs1low : ∀ r : Fin 14, r.val < 1 → s1.reg (Fin.castAdd 1 r) = s.reg (Fin.castAdd 1 r) := by
    intro r hr; fin_cases r <;> simp_all [s1, ClearRegisters.clean, highRegs15_1]
  have hs1high : ∀ r : Fin 14, 1 ≤ r.val → s1.reg (Fin.castAdd 1 r) = .nil := by
    intro r hr; fin_cases r <;> simp_all [s1, ClearRegisters.clean, highRegs15_1]
  let g := s1.heap.keys.sup Nat.succ
  have hfresh : g ∉ s1.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  have hfreshO : g ∉ owned.keys := fun hi => hfresh (by rw [hs1h, hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hi)
  let baseH : Rows 6 := (Barrier.projectN 6 s1.heap).insert g (fun _ => .nil)
  have hbk : baseH.keys = insert g s1.heap.keys := insert_projectN_keys s1.heap g _
  have hbase_at : Registry.Native.At c e baseH state := by
    apply hat.mono
    intro l r hr
    have hmemO : Registry.Native.loc c l r ∈ owned.keys := hregIn l r hr
    have hneG : Registry.Native.loc c l r ≠ g := fun eq => hfreshO (eq ▸ hmemO)
    rw [Finmap.lookup_insert_of_ne _ hneG, Barrier.projectN_lookup, hs1h, hheap,
      Finmap.lookup_union_left (Finmap.mem_keys.mp hmemO), Barrier.projectN_lookup]
  let baseS : Store 14 6 := ⟨(Store.base (R := 14) (K := 1) s1).reg, baseH⟩
  have hb0 : baseS.reg 0 = .ptr (c.nodes.address (.head u)) := (hs1low 0 (by decide)).trans hptr
  obtain ⟨t6, xs, run6, hpkt, horder, ht6_4, ht6_0⟩ :=
    Registry.Native.enumerate_runs baseS hbase_at k hrep hscope hhead hb0
  have hregs1 : ∀ r : Fin 14, ∀ a, s1.reg (Fin.castAdd 1 r) = .ptr a → a ∈ owned.keys := by
    intro r a hr
    by_cases hlt : r.val < 1
    · have hr' : r = 0 := Fin.ext (by omega)
      subst hr'
      have eq := ((hs1low 0 (by decide)).trans hptr).symm.trans hr
      obtain rfl := Word.ptr.inj eq
      exact hregIn none (.head u) hhead
    · rw [hs1high r (by omega)] at hr; cases hr
  obtain ⟨runW, hgLive, hprojOut, hframeOut, hrowOut⟩ :=
    Barrier.widen_framed (Registry.Native.enumerate k) 6 s1 (hs1h.trans hheap) hdis hregs1 hown6 run6
  let outHeap := (RecordFields.heap (Barrier.extraN 6 s1.heap) t6.heap).erase g
  let outReg : Fin 15 → Word :=
    (Store.extend (R := 14) (K := 1) (F := 12) ⟨t6.reg, outHeap⟩ (fun _ => .ptr g)).reg
  let pktKeys : Finset ℕ := (xs.map Registry.Native.Entry.address).toFinset
  have hpktDisBase : Disjoint baseH.keys pktKeys := hpkt.outside
  have hgNotPkt : g ∉ pktKeys := fun hm =>
    Finset.disjoint_left.mp hpktDisBase (hbk ▸ Finset.mem_insert_self g _) hm
  have hpktDisS1 : Disjoint s1.heap.keys pktKeys := by
    rw [Finset.disjoint_left]
    intro x hx hxp
    exact Finset.disjoint_left.mp hpktDisBase (hbk ▸ Finset.mem_insert_of_mem hx) hxp
  -- Build `pktRows` as the restriction of `outHeap` to `pktKeys`
  let pktRows : Rows 12 := Arena.clearedRows outHeap s1.heap.keys.toList
  have houtKeys : outHeap.keys = pktKeys ∪ s1.heap.keys := by
    rw [← Barrier.projectN_keys 6 outHeap, hprojOut, Finmap.keys_erase, hpkt.keys,
      show baseS.heap.keys = insert g s1.heap.keys from hbk]
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro ⟨hne, (rfl | hx) | hxp⟩
      · exact (hne rfl).elim
      · exact .inr hx
      · exact .inl hxp
    · rintro (hxp | hx)
      · exact ⟨fun eq => hgNotPkt (by change x = g at eq; subst eq; exact hxp), .inr hxp⟩
      · exact ⟨fun eq => hfresh (by change x = g at eq; subst eq; exact hx), .inl (.inr hx)⟩
  have hpktKeys : pktRows.keys = pktKeys := by
    rw [Arena.clearedRows_keys, houtKeys]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, Finset.mem_toList]
    constructor
    · rintro ⟨hxp | hxs, hns⟩
      · exact hxp
      · exact (hns hxs).elim
    · intro hxp; exact ⟨.inl hxp, fun hxs => Finset.disjoint_left.mp hpktDisS1 hxs hxp⟩
  have hpktDisOwn : pktRows.Disjoint owned := by
    intro x h1 h2
    have h1' : x ∈ pktKeys := hpktKeys ▸ Finmap.mem_keys.mpr h1
    have h2' : x ∈ s1.heap.keys := by rw [hs1h, hheap, Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr h2)
    exact Finset.disjoint_left.mp hpktDisS1 h2' h1'
  have hpktDisFrame : pktRows.Disjoint frame := by
    intro x h1 h2
    have h1' : x ∈ pktKeys := hpktKeys ▸ Finmap.mem_keys.mpr h1
    have h2' : x ∈ s1.heap.keys := by rw [hs1h, hheap, Finmap.keys_union]; exact Finset.mem_union_right _ (Finmap.mem_keys.mpr h2)
    exact Finset.disjoint_left.mp hpktDisS1 h2' h1'
  have houtUnion : outHeap = pktRows ∪ (owned ∪ frame) := by
    apply Finmap.ext_lookup
    intro x
    by_cases hxp : x ∈ pktKeys
    · have hm : x ∈ pktRows := Finmap.mem_keys.mp (hpktKeys ▸ hxp)
      have hns : x ∉ s1.heap.keys := fun h => Finset.disjoint_left.mp hpktDisS1 h hxp
      rw [Finmap.lookup_union_left hm]
      simp [pktRows, Arena.clearedRows_lookup, hns]
    · have hno : x ∉ pktRows := fun hm => hxp (hpktKeys ▸ Finmap.mem_keys.mpr hm)
      rw [Finmap.lookup_union_right hno, ← hheap, ← hs1h]
      by_cases hxs : x ∈ s1.heap.keys
      · have hneG : x ≠ g := fun eq => hfresh (eq ▸ hxs)
        have hxB : x ∈ baseH.keys := hbk ▸ Finset.mem_insert_of_mem hxs
        have hxT : x ∈ t6.heap.keys := hpkt.keys ▸ Finset.mem_union_left _ hxB
        rw [hrowOut x hxT hneG, hpkt.frame x hxB, Finmap.lookup_insert_of_ne _ hneG,
          Barrier.projectN_lookup]
        obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hxs)
        rw [rd, Option.map_some, Option.map_some]
        congr 1
        have hex : Barrier.extraN 6 s1.heap x = Barrier.extraRow 6 row := by
          simp [Barrier.extraN, rd]
        rw [hex, Barrier.extend_split]
      · have hxOut : x ∉ outHeap.keys := by rw [houtKeys]; simp [hxp, hxs]
        rw [Finmap.lookup_eq_none.mpr (fun m => hxOut (Finmap.mem_keys.mpr m)),
          Finmap.lookup_eq_none.mpr (fun m => hxs (Finmap.mem_keys.mpr m))]
  have hpktExtra : ∀ j row, pktRows.lookup j = some row → ∀ f : Fin 6, row (Fin.natAdd 6 f) = .nil := by
    intro j row rd f
    have hjp : j ∈ pktKeys := hpktKeys ▸ Finmap.mem_of_lookup_eq_some rd
    have hjns : j ∉ s1.heap.keys := fun h => Finset.disjoint_left.mp hpktDisS1 h hjp
    have hjneG : j ≠ g := fun eq => hgNotPkt (eq ▸ hjp)
    have hjT : j ∈ t6.heap.keys := hpkt.keys ▸ Finset.mem_union_right _ hjp
    have hrdOut : outHeap.lookup j = some row := by
      rw [Arena.clearedRows_lookup] at rd
      simpa [hjns] using rd
    rw [hrowOut j hjT hjneG] at hrdOut
    obtain ⟨r6, _, rfl⟩ := Option.map_eq_some_iff.mp hrdOut
    rw [RecordFields.last, Barrier.extraN_outside 6 s1.heap hjns]
  have hfrontEq : ∀ ys : List Registry.Native.Entry,
      Registry.Native.front ys = Arena.front (ys.map Registry.Native.Entry.address) .nil := by
    intro ys; cases ys <;> rfl
  have hbaseSz : baseS.size = s.size + 1 := by
    change baseH.keys.card = s.heap.keys.card + 1
    rw [hbk, Finset.card_insert_of_notMem hfresh, hs1h]
  have hwhole : (regEnum12 k).Runs s ⟨outReg, outHeap⟩
      (2 * highRegs15_1.length + 1 + (12 + 17 * (book u).length + 4))
      (max s.size (max (s1.size + 1) (baseS.size + (book u).length))) :=
    Routine.seq_runs 14 step1 runW
  -- Build `ListAt outHeap ...`
  let descFn : ℕ → ℕ := fun a => match xs.find? (fun x => x.address = a) with
    | some x => c.nodes.address x.site | none => 0
  let ptFn : ℕ → Point := fun a => match xs.find? (fun x => x.address = a) with
    | some x => (match x.site with | .line i => point i | .head _ => (0, 0))
    | none => (0, 0)
  have hfind_eq : ∀ x ∈ xs, xs.find? (fun y => y.address = x.address) = some x := by
    intro x hx
    have hnd := hpkt.unique
    clear * - hx hnd
    induction xs with
    | nil => cases hx
    | cons y ys ih =>
      obtain ⟨hyNot, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp
      · have hne : y.address ≠ x.address := fun eq => hyNot (eq ▸ List.mem_map_of_mem hmem)
        simp [hne, ih hmem hnd']
  have hlistAt : ListAt outHeap descFn ptFn
      (Arena.front (xs.map Registry.Native.Entry.address) .nil)
      (xs.map Registry.Native.Entry.address) := by
    have haux : ∀ (ys : List Registry.Native.Entry),
        (∀ y ∈ ys, y ∈ xs) →
        (∀ y ∈ ys, ∃ i, y.site = .line i ∧ Incidence.Ref.line i ∈ c.nodes.live) →
        Registry.Native.Cells c t6.heap ys →
        ListAt outHeap descFn ptFn
          (Arena.front (ys.map Registry.Native.Entry.address) .nil)
          (ys.map Registry.Native.Entry.address) := by
      intro ys
      induction ys with
      | nil => intro _ _ _; rfl
      | cons y ys' ih =>
        intro hsub hlineY hcells
        obtain ⟨hcell1, hcells'⟩ := hcells
        obtain ⟨i, hysite, hlineI⟩ := hlineY y (.head _)
        have hyInXs : y ∈ xs := hsub y (.head _)
        have hyPkt : y.address ∈ pktKeys := List.mem_toFinset.mpr (List.mem_map_of_mem hyInXs)
        have hyNeG : y.address ≠ g := fun eq => hgNotPkt (eq ▸ hyPkt)
        have hyT : y.address ∈ t6.heap.keys := Finmap.mem_of_lookup_eq_some hcell1
        have hlkY : outHeap.lookup y.address =
            some (RecordFields.extend (Registry.Native.packetRow c y (Registry.Native.front ys'))
              (Barrier.extraN 6 s1.heap y.address)) := by
          rw [hrowOut y.address hyT hyNeG, hcell1]; rfl
        have hfnd : xs.find? (fun z => z.address = y.address) = some y := hfind_eq y hyInXs
        have hdescY : descFn y.address = c.nodes.address (.line i) := by
          simp [descFn, hfnd, hysite]
        have hptY : ptFn y.address = point i := by simp [ptFn, hfnd, hysite]
        obtain ⟨lRow, hlRd, hl4, hl5⟩ := hlines i hlineI
        have hdescMemO : c.nodes.address (.line i) ∈ owned := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlRd)
        have hdescNotPkt : c.nodes.address (.line i) ∉ pktRows := fun hm => hpktDisOwn _ hm hdescMemO
        have hlkDesc : outHeap.lookup (descFn y.address) = some lRow := by
          rw [hdescY, houtUnion, Finmap.lookup_union_right hdescNotPkt,
            Finmap.lookup_union_left hdescMemO, hlRd]
        refine ⟨rfl, ⟨⟨_, hlkY, ?_, ?_⟩, ⟨lRow, hlkDesc, hptY.symm ▸ hl4, hptY.symm ▸ hl5⟩⟩,
          ih (fun z hz => hsub z (.tail _ hz)) (fun z hz => hlineY z (.tail _ hz)) hcells'⟩
        · change RecordFields.extend _ _ (Fin.castAdd 6 0) = .ptr (descFn y.address)
          rw [RecordFields.first, hdescY]; simp [Registry.Native.packetRow, hysite]
        · change RecordFields.extend _ _ (Fin.castAdd 6 1) = _
          rw [RecordFields.first, ← hfrontEq]; rfl
    apply haux xs (fun _ h => h) _ hpkt.body
    intro y hy
    have hmemMap : y.site ∈ (book u).map Incidence.Ref.line := horder ▸ List.mem_map_of_mem hy
    obtain ⟨i, hiBook, hysite⟩ := List.mem_map.mp hmemMap
    exact ⟨i, hysite.symm, (hscope u i hiBook).2⟩
  have ht4 : outReg 4 = Arena.front (xs.map Registry.Native.Entry.address) .nil := by
    change outReg (Fin.castAdd 1 (4 : Fin 14)) = _
    simp only [outReg, Store.extend, Fin.addCases_left, ht6_4, hfrontEq]
  have ht0 : outReg 0 = s.reg 0 := by
    change outReg (Fin.castAdd 1 (0 : Fin 14)) = s.reg 0
    simp only [outReg, Store.extend, Fin.addCases_left]
    exact ht6_0.trans (hs1low 0 (by decide))
  refine ⟨⟨outReg, outHeap⟩, pktRows, xs,
    hwhole.mono (by simp only [highRegs15_1, List.length_cons, List.length_nil]; omega)
      (by rw [hbaseSz, show s1.size = s.size from rfl]; omega),
    houtUnion, hpktDisOwn, hpktDisFrame, hpktKeys, hpkt.unique, horder, ht4, ht0, hpktExtra,
    by change ListAt outHeap descFn ptFn (outReg 4) _; rw [ht4]; exact hlistAt⟩

theorem regAlloc12_runs (r : Incidence.Ref) (origin : ℕ) (s : Store 15 12)
    {owned frame : Rows 12}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hown6 : ∀ j row, owned.lookup j = some row →
      ∀ f : Fin 6, ∀ addr, row (Fin.castAdd 6 f) = .ptr addr → addr ∈ owned.keys)
    (horig : origin ∈ owned.keys)
    (hptr : s.reg 0 = .ptr origin)
    (h1no : ∀ a, s.reg 1 = .ptr a → a ∈ owned.keys)
    (h2no : ∀ a, s.reg 2 = .ptr a → a ∈ owned.keys) :
    ∃ (t : Store 15 12) (newRows : Rows 12) (d : ℕ) (f : Registry.Native.Lane → ℕ),
      (regAlloc12 (Registry.Native.isHead r)).Runs s t 80 (s.size + 5) ∧
      t.heap = newRows ∪ (owned ∪ frame) ∧
      newRows.Disjoint owned ∧ newRows.Disjoint frame ∧
      Registry.Native.Built (Barrier.projectN 6 owned) (Barrier.projectN 6 (newRows ∪ owned))
        origin (s.reg 1) (s.reg 2) (Registry.Native.tagValue r) d (Registry.Native.lanes f) ∧
      newRows.keys = (Registry.Native.addresses d (Registry.Native.lanes f)).toFinset ∧
      (∀ j row, newRows.lookup j = some row → ∀ k : Fin 6, row (Fin.natAdd 6 k) = .nil) ∧
      t.reg 3 = .ptr d ∧ t.reg 0 = s.reg 0 := by
  let s1 : Store 15 12 := ClearRegisters.clean s highRegs15_3
  have step1 := ClearRegisters.runs s highRegs15_3 14
  have hs1h : s1.heap = s.heap := rfl
  have hs1low : ∀ q : Fin 14, q.val < 3 → s1.reg (Fin.castAdd 1 q) = s.reg (Fin.castAdd 1 q) := by
    intro q hq; fin_cases q <;> simp_all [s1, ClearRegisters.clean, highRegs15_3]
  have hs1high : ∀ q : Fin 14, 3 ≤ q.val → s1.reg (Fin.castAdd 1 q) = .nil := by
    intro q hq; fin_cases q <;> simp_all [s1, ClearRegisters.clean, highRegs15_3]
  let g := s1.heap.keys.sup Nat.succ
  have hfresh : g ∉ s1.heap.keys := fun hi => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hi)
  let baseH : Rows 6 := (Barrier.projectN 6 s1.heap).insert g (fun _ => .nil)
  have hbk : baseH.keys = insert g s1.heap.keys := insert_projectN_keys s1.heap g _
  let baseS : Store 14 6 := ⟨(Store.base (R := 14) (K := 1) s1).reg, baseH⟩
  have hb0 : baseS.reg 0 = .ptr origin := (hs1low 0 (by decide)).trans hptr
  have hb1 : baseS.reg 1 = s.reg 1 := hs1low 1 (by decide)
  have hb2 : baseS.reg 2 = s.reg 2 := hs1low 2 (by decide)
  obtain ⟨t6, d, f, run6, hbuilt, ht6_3, ht6_0⟩ :=
    Registry.Native.allocation_runs baseS r origin hb0
  have hregs1 : ∀ q : Fin 14, ∀ a, s1.reg (Fin.castAdd 1 q) = .ptr a → a ∈ owned.keys := by
    intro q a hq
    by_cases hlt : q.val < 3
    · interval_cases qv : q.val
      · have : q = 0 := Fin.ext qv; subst this
        have eq := ((hs1low 0 (by decide)).trans hptr).symm.trans hq
        obtain rfl := Word.ptr.inj eq; exact horig
      · have : q = 1 := Fin.ext qv; subst this
        exact h1no a ((hs1low 1 (by decide)).symm.trans hq)
      · have : q = 2 := Fin.ext qv; subst this
        exact h2no a ((hs1low 2 (by decide)).symm.trans hq)
    · rw [hs1high q (by omega)] at hq; cases hq
  obtain ⟨runW, _, hprojOut, _, hrowOut⟩ :=
    Barrier.widen_framed (Registry.Native.allocation (Registry.Native.isHead r)) 6
      s1 (hs1h.trans hheap) hdis hregs1 hown6 run6
  let outHeap := (RecordFields.heap (Barrier.extraN 6 s1.heap) t6.heap).erase g
  let outReg : Fin 15 → Word :=
    (Store.extend (R := 14) (K := 1) (F := 12) ⟨t6.reg, outHeap⟩ (fun _ => .ptr g)).reg
  let addrs := Registry.Native.addresses d (Registry.Native.lanes f)
  have hdisBase : ∀ x ∈ addrs, x ∉ baseH.keys := hbuilt.unused
  have hgNotAddrs : g ∉ addrs := fun hm => hdisBase g hm (hbk ▸ Finset.mem_insert_self g _)
  have hdisS1 : ∀ x ∈ addrs, x ∉ s1.heap.keys := fun x hx hm =>
    hdisBase x hx (hbk ▸ Finset.mem_insert_of_mem hm)
  let newRows : Rows 12 := Arena.clearedRows outHeap s1.heap.keys.toList
  have houtKeys : outHeap.keys = addrs.toFinset ∪ s1.heap.keys := by
    rw [← Barrier.projectN_keys 6 outHeap, hprojOut, Finmap.keys_erase, hbuilt.keys,
      show baseS.heap.keys = insert g s1.heap.keys from hbk]
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_insert, List.mem_toFinset]
    constructor
    · rintro ⟨hne, (rfl | hx) | hxa⟩
      · exact (hne rfl).elim
      · exact .inr hx
      · exact .inl hxa
    · rintro (hxa | hx)
      · exact ⟨fun eq => hgNotAddrs (by change x = g at eq; subst eq; exact hxa), .inr hxa⟩
      · exact ⟨fun eq => hfresh (by change x = g at eq; subst eq; exact hx), .inl (.inr hx)⟩
  have hnewKeys : newRows.keys = addrs.toFinset := by
    rw [Arena.clearedRows_keys, houtKeys]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, Finset.mem_toList]
    constructor
    · rintro ⟨hxa | hxs, hns⟩
      · exact hxa
      · exact (hns hxs).elim
    · intro hxa; exact ⟨.inl hxa, hdisS1 x hxa⟩
  have hnewDisOwn : newRows.Disjoint owned := by
    intro x h1 h2
    exact hdisS1 x (List.mem_toFinset.mp (hnewKeys ▸ Finmap.mem_keys.mpr h1))
      (by rw [hs1h, hheap, Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr h2))
  have hnewDisFrame : newRows.Disjoint frame := by
    intro x h1 h2
    exact hdisS1 x (List.mem_toFinset.mp (hnewKeys ▸ Finmap.mem_keys.mpr h1))
      (by rw [hs1h, hheap, Finmap.keys_union]; exact Finset.mem_union_right _ (Finmap.mem_keys.mpr h2))
  have houtUnion : outHeap = newRows ∪ (owned ∪ frame) := by
    apply Finmap.ext_lookup
    intro x
    by_cases hxa : x ∈ addrs
    · have hm : x ∈ newRows := Finmap.mem_keys.mp (hnewKeys ▸ List.mem_toFinset.mpr hxa)
      rw [Finmap.lookup_union_left hm]
      simp [newRows, Arena.clearedRows_lookup, hdisS1 x hxa]
    · have hno : x ∉ newRows := fun hm => hxa (List.mem_toFinset.mp (hnewKeys ▸ Finmap.mem_keys.mpr hm))
      rw [Finmap.lookup_union_right hno, ← hheap, ← hs1h]
      by_cases hxs : x ∈ s1.heap.keys
      · have hneG : x ≠ g := fun eq => hfresh (eq ▸ hxs)
        have hxB : x ∈ baseH.keys := hbk ▸ Finset.mem_insert_of_mem hxs
        have hxT : x ∈ t6.heap.keys := hbuilt.keys ▸ Finset.mem_union_left _ hxB
        rw [hrowOut x hxT hneG, hbuilt.unchanged x hxB, Finmap.lookup_insert_of_ne _ hneG,
          Barrier.projectN_lookup]
        obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hxs)
        rw [rd, Option.map_some, Option.map_some]
        congr 1
        have hex : Barrier.extraN 6 s1.heap x = Barrier.extraRow 6 row := by simp [Barrier.extraN, rd]
        rw [hex, Barrier.extend_split]
      · have hxOut : x ∉ outHeap.keys := by rw [houtKeys]; simp [hxa, hxs]
        rw [Finmap.lookup_eq_none.mpr (fun m => hxOut (Finmap.mem_keys.mpr m)),
          Finmap.lookup_eq_none.mpr (fun m => hxs (Finmap.mem_keys.mpr m))]
  have hnewExtra : ∀ j row, newRows.lookup j = some row → ∀ k : Fin 6, row (Fin.natAdd 6 k) = .nil := by
    intro j row rd k
    have hja : j ∈ addrs := List.mem_toFinset.mp (hnewKeys ▸ Finmap.mem_of_lookup_eq_some rd)
    have hjns := hdisS1 j hja
    have hjneG : j ≠ g := fun eq => hgNotAddrs (eq ▸ hja)
    have hjT : j ∈ t6.heap.keys := hbuilt.keys ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hja)
    have hrdOut : outHeap.lookup j = some row := by
      rw [Arena.clearedRows_lookup] at rd; simpa [hjns] using rd
    rw [hrowOut j hjT hjneG] at hrdOut
    obtain ⟨r6, _, rfl⟩ := Option.map_eq_some_iff.mp hrdOut
    rw [RecordFields.last, Barrier.extraN_outside 6 s1.heap hjns]
  -- Project `newRows ∪ owned` to 6 fields to get `Built`!
  have hbuiltOwn : Registry.Native.Built (Barrier.projectN 6 owned) (Barrier.projectN 6 (newRows ∪ owned))
      origin (s.reg 1) (s.reg 2) (Registry.Native.tagValue r) d (Registry.Native.lanes f) := by
    have hproj_eq : ∀ x ∈ addrs, (Barrier.projectN 6 (newRows ∪ owned)).lookup x = t6.heap.lookup x := by
      intro x hxa
      have hm : x ∈ newRows := Finmap.mem_keys.mp (hnewKeys ▸ List.mem_toFinset.mpr hxa)
      have hxns := hdisS1 x hxa
      have hneG : x ≠ g := fun eq => hgNotAddrs (eq ▸ hxa)
      rw [Barrier.projectN_lookup, Finmap.lookup_union_left hm]
      have hlk : newRows.lookup x = outHeap.lookup x := by simp [newRows, Arena.clearedRows_lookup, hxns]
      rw [hlk, ← Barrier.projectN_lookup, hprojOut, Finmap.lookup_erase_ne hneG]
    refine ⟨hbuilt.distinct, fun x hx hm => hdisS1 x hx (by rw [hs1h, hheap, Finmap.keys_union]; exact Finset.mem_union_left _ (by simpa using hm)), ?_, ?_, ?_, ?_⟩
    · rw [Barrier.projectN_keys, Barrier.projectN_keys, Finmap.keys_union, hnewKeys, Finset.union_comm]
    · intro x hx
      have hxO : x ∈ owned.keys := by simpa using hx
      have hno : x ∉ newRows := fun hm => hnewDisOwn x hm (Finmap.mem_keys.mp hxO)
      rw [Barrier.projectN_lookup, Finmap.lookup_union_right hno, Barrier.projectN_lookup]
    · obtain ⟨row, rd, h3, h4, h5, hslots⟩ := hbuilt.header
      exact ⟨row, (hproj_eq d (.head _)).trans rd, h3, h4.trans hb1, h5.trans hb2, hslots⟩
    · intro k a hmem
      have ha : a ∈ addrs := .tail d (List.mem_map_of_mem (f := Prod.snd) hmem)
      exact (hproj_eq a ha).trans (hbuilt.links k a hmem)
  have hbaseSz : baseS.size = s.size + 1 := by
    change baseH.keys.card = s.heap.keys.card + 1
    rw [hbk, Finset.card_insert_of_notMem hfresh, hs1h]
  have hwhole : (regAlloc12 (Registry.Native.isHead r)).Runs s ⟨outReg, outHeap⟩
      (2 * highRegs15_3.length + 1 + (49 + 4))
      (max s.size (max (s1.size + 1) (baseS.size + 4))) :=
    Routine.seq_runs 14 step1 runW
  refine ⟨⟨outReg, outHeap⟩, newRows, d, f,
    hwhole.mono (by decide) (by rw [hbaseSz, show s1.size = s.size from rfl]; omega),
    houtUnion, hnewDisOwn, hnewDisFrame, hbuiltOwn, hnewKeys, hnewExtra, ?_, ?_⟩
  · change outReg (Fin.castAdd 1 (3 : Fin 14)) = .ptr d
    simp only [outReg, Store.extend, Fin.addCases_left]; exact ht6_3
  · change outReg (Fin.castAdd 1 (0 : Fin 14)) = s.reg 0
    simp only [outReg, Store.extend, Fin.addCases_left]
    exact ht6_0.trans (hs1low 0 (by decide))

end Registry12

/-! ### 4. Combined 12-Field `BucketRep S` and Polymorphic Bucket Operations -/

section BucketOps
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Full 12-field representation of a polymorphic bucket table (`BucketMemory.State V`),
combining `Registry.Native.At` (fields `0..5`) with `FleetRep S` (exact `S.model = (db.heaps u).heap`). -/
structure BucketRep (S : PhysSecondary hp X)
    (c : Registry.Native.Directory) (e : Registry.Native.Extra)
    (page : ℕ → ℕ) (point : ℕ → Point) (owned : Rows 12)
    (resSet : Finset ℕ) (m : ℕ → Slot S) (db : BucketMemory.State V) : Prop where
  reg : Registry.Native.At c e (Barrier.projectN 6 owned) db.links
  regClosed : Registry.Native.Closed c db.links
  regIn : ∀ k r, r ∈ c.nodes.live → Registry.Native.loc c k r ∈ owned.keys
  fleet : FleetRep S owned resSet m
  pages : ∀ u, Incidence.Ref.head u ∈ c.nodes.live →
    page u ∈ resSet ∧
    (∃ hRow, owned.lookup (c.nodes.address (.head u)) = some hRow ∧ hRow 3 = .ptr (page u)) ∧
    S.model (m (page u)).state = (db.heaps u).heap ∧
    S.points (m (page u)).state = BucketMemory.contents db u ∧
    S.history (m (page u)).state = (db.heaps u).epoch.history
  pageInj : ∀ u v, Incidence.Ref.head u ∈ c.nodes.live → Incidence.Ref.head v ∈ c.nodes.live →
    page u = page v → u = v
  lines : ∀ i, Incidence.Ref.line i ∈ c.nodes.live →
    ∃ lRow, owned.lookup (c.nodes.address (.line i)) = some lRow ∧
      lRow 4 = .scalar (point i).1 ∧ lRow 5 = .scalar (point i).2
  pointInj : ∀ i j, Incidence.Ref.line i ∈ c.nodes.live → Incidence.Ref.line j ∈ c.nodes.live →
    point i = point j → i = j
  disjRegFleet : ∀ k r, r ∈ c.nodes.live → Registry.Native.loc c k r ∉ fleetKeys resSet m
  disjRegRes : ∀ k r, r ∈ c.nodes.live → Registry.Native.loc c k r ∉ resSet
  closedNonFleet6 : ∀ j row, owned.lookup j = some row → j ∉ fleetKeys resSet m →
    ∀ f : Fin 6, ∀ addr, row (Fin.castAdd 6 f) = .ptr addr →
      addr ∈ owned.keys \ fleetKeys resSet m ∨ (∃ s ∈ resSet, addr = (m s).header)

theorem BucketRep.closed6 {S : PhysSecondary hp X} {c e page point owned resSet m db}
    (hrep : BucketRep S c e page point owned resSet m db) :
    ∀ j row, owned.lookup j = some row →
      ∀ f : Fin 6, ∀ addr, row (Fin.castAdd 6 f) = .ptr addr → addr ∈ owned.keys := by
  intro j row rd f addr hf
  by_cases hjF : j ∈ fleetKeys resSet m
  · obtain ⟨s, hs, hjs⟩ := Finset.mem_biUnion.mp hjF
    obtain ⟨sRow, sRd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hjs)
    have hEq : sRow = row := Option.some.inj ((hrep.fleet.sub s hs j sRow sRd).symm.trans rd)
    subst hEq
    have hne35 : j = (m s).header → (Fin.castAdd 4 f : Fin 10) ≠ 3 ∧ (Fin.castAdd 4 f : Fin 10) ≠ 5 := by
      intro eq; subst eq
      have hba := hrep.fleet.blankOuter s hs sRow sRd
      constructor <;> intro hfeq
      · have hf3 : Fin.castAdd 6 f = (3 : Fin 12) := Fin.ext (by simpa using congrArg Fin.val hfeq)
        rw [hf3, hba.1] at hf; cases hf
      · have hf5 : Fin.castAdd 6 f = (5 : Fin 12) := Fin.ext (by simpa using congrArg Fin.val hfeq)
        rw [hf5, hba.2.1] at hf; cases hf
    have hf10 : sRow (Fin.castAdd 2 (Fin.castAdd 4 f)) = .ptr addr := by
      have : Fin.castAdd 2 (Fin.castAdd 4 f) = Fin.castAdd 6 f := Fin.ext rfl
      rw [this]; exact hf
    have hmem := (S.closed_ptrs (hrep.fleet.slots s hs) j sRow sRd (Fin.castAdd 4 f) hne35 addr hf10).1
    exact hrep.fleet.keys_sub (Finset.mem_biUnion.mpr ⟨s, hs, hmem⟩)
  · rcases hrep.closedNonFleet6 j row rd hjF f addr hf with h1 | ⟨s, hs, rfl⟩
    · exact (Finset.mem_sdiff.mp h1).1
    · exact hrep.fleet.keys_sub (Finset.mem_biUnion.mpr ⟨s, hs, (S.header_mem (hrep.fleet.slots s hs)).1⟩)

/-- Uniform physical work factor for ALL polymorphic bucket operations over `S`. -/
def polyRate (S : PhysSecondary hp X) : ℕ :=
  S.rate + S.clearC * (S.spaceC + 1) + 1200

/-- Non-fleet rows owned by the bucket table (directory + registry + lines + extra). -/
def nonFleet {S : PhysSecondary hp X} (owned : Rows 12) (resSet : Finset ℕ) (m : ℕ → Slot S) : ℕ :=
  (owned.keys \ fleetKeys resSet m).card

/-- Non-fleet rows outside `c.areaAll` are byte-for-byte unchanged, the non-fleet key set
is unchanged, and every resident's bridge header address is unchanged. -/
structure NonFleetKept {S : PhysSecondary hp X} (c : Registry.Native.Directory)
    (resSet : Finset ℕ) (m m' : ℕ → Slot S) (owned owned' : Rows 12) : Prop where
  keys_eq : owned'.keys \ fleetKeys resSet m' = owned.keys \ fleetKeys resSet m
  lookup_eq : ∀ j, j ∈ owned.keys \ fleetKeys resSet m → j ∉ c.areaAll → owned'.lookup j = owned.lookup j
  header_eq : ∀ r ∈ resSet, (m' r).header = (m r).header

theorem NonFleetKept.refl {S : PhysSecondary hp X} (c : Registry.Native.Directory)
    (resSet : Finset ℕ) (m : ℕ → Slot S) (owned : Rows 12) :
    NonFleetKept c resSet m m owned owned :=
  ⟨rfl, fun _ _ _ => rfl, fun _ _ => rfl⟩

theorem NonFleetKept.trans {S : PhysSecondary hp X} {c : Registry.Native.Directory}
    {resSet : Finset ℕ} {m1 m2 m3 : ℕ → Slot S} {o1 o2 o3 : Rows 12}
    (a : NonFleetKept c resSet m1 m2 o1 o2) (b : NonFleetKept c resSet m2 m3 o2 o3) :
    NonFleetKept c resSet m1 m3 o1 o3 :=
  ⟨b.keys_eq.trans a.keys_eq,
   fun j hj hna => (b.lookup_eq j (a.keys_eq.symm ▸ hj) hna).trans (a.lookup_eq j hj hna),
   fun r hr => (b.header_eq r hr).trans (a.header_eq r hr)⟩

theorem NonFleetKept.nonFleet_eq {S : PhysSecondary hp X} {c : Registry.Native.Directory}
    {resSet : Finset ℕ} {m m' : ℕ → Slot S} {o o' : Rows 12}
    (h : NonFleetKept c resSet m m' o o') : nonFleet o' resSet m' = nonFleet o resSet m :=
  congrArg Finset.card h.keys_eq

theorem BucketRep.owned_card_eq {S : PhysSecondary hp X} {c e page point owned resSet m db}
    (hrep : BucketRep S c e page point owned resSet m db) :
    owned.keys.card = nonFleet owned resSet m + (fleetKeys resSet m).card := by
  have hsub := hrep.fleet.keys_sub
  have hle := Finset.card_le_card hsub
  rw [nonFleet, Finset.card_sdiff_of_subset hsub]
  omega

theorem BucketRep.owned_card_le {S : PhysSecondary hp X} {c e page point owned resSet m db}
    (hrep : BucketRep S c e page point owned resSet m db) :
    owned.keys.card ≤ nonFleet owned resSet m + fleetCap resSet m := by
  rw [hrep.owned_card_eq]
  exact Nat.add_le_add_left hrep.fleet.live_space _

theorem BucketRep.distinct {S : PhysSecondary hp X} {c e page point owned resSet m db}
    (hrep : BucketRep S c e page point owned resSet m db) :
    BucketMemory.Distinct point db := by
  intro i j hi hj heq
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hi
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.mp hj
  obtain ⟨b, rb, sb⟩ := hrep.reg.books .actual
  have hiL : Incidence.Ref.line i ∈ c.nodes.live := (sb u i ((rb.owns i u).mp hu)).2
  have hjL : Incidence.Ref.line j ∈ c.nodes.live := (sb v j ((rb.owns j v).mp hv)).2
  exact hrep.pointInj i j hiL hjL heq

theorem BucketRep.not_mem_of_none {S : PhysSecondary hp X} {c e page point owned resSet m db}
    (hrep : BucketRep S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    {i u : ℕ} (hfresh : db.links.actual.owner i = none)
    (hline : Incidence.Ref.line i ∈ c.nodes.live) :
    point i ∉ BucketMemory.contents db u := by
  intro hmem
  obtain ⟨j, hjOwn, hjEq⟩ := (hval.2.2 (point i) u).mp hmem
  obtain ⟨b, rb, sb⟩ := hrep.reg.books .actual
  have hjL : Incidence.Ref.line j ∈ c.nodes.live := (sb u j ((rb.owns j u).mp hjOwn)).2
  have hji : j = i := hrep.pointInj j i hjL hline hjEq
  subst hji; rw [hfresh] at hjOwn; cases hjOwn

theorem BucketRep.count_eq_live {S : PhysSecondary hp X} {c e page point owned resSet m db}
    (hrep : BucketRep S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    {u : ℕ} :
    db.links.actual.count u = (db.heaps u).epoch.live := by
  obtain ⟨b, rb, sb⟩ := hrep.reg.books .actual
  have hocc := Registry.occupants_ok rb u
  have himg : (Registry.occupants db.links.actual u).image point = BucketMemory.contents db u := by
    ext p
    simp only [Finset.mem_image, hval.2.2]
    exact ⟨fun ⟨i, hi, hpi⟩ => ⟨i, (hocc.2 i).mp hi, hpi⟩, fun ⟨i, hi, hpi⟩ => ⟨i, (hocc.2 i).mpr hi, hpi⟩⟩
  have hinj : Set.InjOn point (Registry.occupants db.links.actual u : Set ℕ) := by
    intro i hi j hj heq
    have hiO : db.links.actual.owner i = some u := (hocc.2 i).mp hi
    have hjO : db.links.actual.owner j = some u := (hocc.2 j).mp hj
    exact hrep.pointInj i j (sb u i ((rb.owns i u).mp hiO)).2 (sb u j ((rb.owns j u).mp hjO)).2 heq
  have hcardU := (hval.2.1 u).2.1
  change (BucketMemory.contents db u).card = (db.heaps u).epoch.live at hcardU
  have hocc1 : (Registry.occupants db.links.actual u).card = db.links.actual.count u := hocc.1
  rw [← hcardU, ← himg, Finset.card_image_of_injOn hinj, hocc1]

/-- Key helper 1: `BucketRep` is preserved when `regEdit12` updates `c.areaAll`. -/
theorem BucketRep.after_regEdit {S : PhysSecondary hp X} {c e page point owned owned' resSet m db}
    (hrep : BucketRep S c e page point owned resSet m db)
    {w : Registry.Field} {i : ℕ} {dest : Option ℕ}
    (hline : Incidence.Ref.line i ∈ c.nodes.live)
    (hroom : Registry.Native.Room c dest)
    (hreg' : Registry.Native.At c e (Barrier.projectN 6 owned') (Registry.edit w db.links i dest).ret)
    (hkeys' : owned'.keys = owned.keys)
    (hkeep : ∀ j, j ∉ c.areaAll → owned'.lookup j = owned.lookup j) :
    BucketRep S c e page point owned' resSet m { db with links := (Registry.edit w db.links i dest).ret } ∧
    nonFleet owned' resSet m = nonFleet owned resSet m ∧
    NonFleetKept c resSet m m owned owned' := by
  have hnotArea_of_notLoc : ∀ j, (∀ k r, r ∈ c.nodes.live → j ≠ c.link k r) → j ∉ c.areaAll := by
    intro j hne hm
    simp only [Registry.Native.Directory.areaAll, Registry.Native.Directory.area,
      Finset.mem_union, Finset.mem_image] at hm
    rcases hm with (⟨r, hr, eq⟩ | ⟨r, hr, eq⟩) | ⟨r, hr, eq⟩
    · exact hne .actual r hr eq.symm
    · exact hne .canonical r hr eq.symm
    · exact hne .settled r hr eq.symm
  have hnotArea_res : ∀ r ∈ resSet, r ∉ c.areaAll := fun r hr =>
    hnotArea_of_notLoc r (fun k ref href eq => by
      have h := hrep.disjRegRes (some k) ref href
      change c.link k ref ∉ resSet at h
      exact h (eq ▸ hr))
  have hnotArea_fleet : ∀ j ∈ fleetKeys resSet m, j ∉ c.areaAll := fun j hj =>
    hnotArea_of_notLoc j (fun k ref href eq => by
      have h := hrep.disjRegFleet (some k) ref href
      change c.link k ref ∉ fleetKeys resSet m at h
      exact h (eq ▸ hj))
  have hnotArea_desc : ∀ ref ∈ c.nodes.live, c.nodes.address ref ∉ c.areaAll := fun ref href =>
    hnotArea_of_notLoc (c.nodes.address ref) (fun k ref' href' eq =>
      Finset.disjoint_left.mp (c.separate k) (Finset.mem_image_of_mem _ href)
        (eq ▸ Finset.mem_image_of_mem _ href'))
  have hclosed' : Registry.Native.Closed c (Registry.edit w db.links i dest).ret :=
    hrep.regClosed.edit hrep.reg w hline dest hroom
  have hfleet' : FleetRep S owned' resSet m :=
    hrep.fleet.congr_outside
      (fun r hr rRow rd => ⟨rRow, (hkeep r (hnotArea_res r hr)).trans rd, rfl, rfl⟩)
      (fun j hj => hkeep j (hnotArea_fleet j hj))
  have hclosedNF' : ∀ j row, owned'.lookup j = some row → j ∉ fleetKeys resSet m →
      ∀ f : Fin 6, ∀ addr, row (Fin.castAdd 6 f) = .ptr addr →
        addr ∈ owned'.keys \ fleetKeys resSet m ∨ (∃ s ∈ resSet, addr = (m s).header) := by
    intro j row rd hjNF f addr hf
    rw [hkeys']
    by_cases hmem : j ∈ c.areaAll
    · have hcase : ∃ k ref, ref ∈ c.nodes.live ∧ j = c.link k ref := by
        simp only [Registry.Native.Directory.areaAll, Registry.Native.Directory.area,
          Finset.mem_union, Finset.mem_image] at hmem
        rcases hmem with (⟨r, hr, eq⟩ | ⟨r, hr, eq⟩) | ⟨r, hr, eq⟩
        · exact ⟨.actual, r, hr, eq.symm⟩
        · exact ⟨.canonical, r, hr, eq.symm⟩
        · exact ⟨.settled, r, hr, eq.symm⟩
      obtain ⟨k, ref, href, rfl⟩ := hcase
      have hlane' := hreg'.lanes k ref href
      change (Barrier.projectN 6 owned').lookup (c.link k ref) = _ at hlane'
      rw [Barrier.projectN_lookup, rd, Option.map_some] at hlane'
      have hfEq : row (Fin.castAdd 6 f) =
          Incidence.Native.values (c.sites k) (k.get (Registry.edit w db.links i dest).ret) (c.tail e k) ref f := by
        have := congrFun (Option.some.inj hlane') f; simpa [Barrier.projectRow] using this
      rw [hfEq] at hf
      fin_cases f
      · have hnxt := (hclosed' k).1.sends ref href
        obtain rfl := Word.ptr.inj hf
        exact .inl (Finset.mem_sdiff.mpr ⟨hrep.regIn (some k) _ hnxt, hrep.disjRegFleet (some k) _ hnxt⟩)
      · have hprv := (hclosed' k).2.sends ref href
        obtain rfl := Word.ptr.inj hf
        exact .inl (Finset.mem_sdiff.mpr ⟨hrep.regIn (some k) _ hprv, hrep.disjRegFleet (some k) _ hprv⟩)
      · cases ref with
        | head u => simp [Incidence.Native.values, Incidence.Native.aux] at hf
        | line idx =>
          simp only [Incidence.Native.values, Incidence.Native.aux] at hf
          cases hown : (k.get (Registry.edit w db.links i dest).ret).owner idx with
          | none => simp [hown, Incidence.Native.ownerWord] at hf
          | some u =>
            simp only [hown, Incidence.Native.ownerWord] at hf
            obtain rfl := Word.ptr.inj hf
            have huL := hreg'.room k idx u hown
            exact .inl (Finset.mem_sdiff.mpr ⟨hrep.regIn (some k) (.head u) huL, hrep.disjRegFleet (some k) (.head u) huL⟩)
      · obtain rfl := Word.ptr.inj hf
        exact .inl (Finset.mem_sdiff.mpr ⟨hrep.regIn none ref href, hrep.disjRegFleet none ref href⟩)
      · have hlaneOld := hrep.reg.lanes k ref href
        rw [Barrier.projectN_lookup] at hlaneOld
        obtain ⟨oldRow, oldRd, oldEq⟩ := Option.map_eq_some_iff.mp hlaneOld
        have h4 : oldRow (Fin.castAdd 6 4) = .ptr addr := by
          have := congrFun oldEq 4
          simpa [Barrier.projectRow, Incidence.Native.values, Registry.Native.Directory.tail] using this.trans hf
        exact hrep.closedNonFleet6 _ oldRow oldRd hjNF 4 addr h4
      · have hlaneOld := hrep.reg.lanes k ref href
        rw [Barrier.projectN_lookup] at hlaneOld
        obtain ⟨oldRow, oldRd, oldEq⟩ := Option.map_eq_some_iff.mp hlaneOld
        have h5 : oldRow (Fin.castAdd 6 5) = .ptr addr := by
          have := congrFun oldEq 5
          simpa [Barrier.projectRow, Incidence.Native.values, Registry.Native.Directory.tail] using this.trans hf
        exact hrep.closedNonFleet6 _ oldRow oldRd hjNF 5 addr h5
    · exact hrep.closedNonFleet6 j row ((hkeep j hmem).symm.trans rd) hjNF f addr hf
  refine ⟨⟨hreg', hclosed', fun k r hr => hkeys' ▸ hrep.regIn k r hr, hfleet', ?_, hrep.pageInj, ?_,
    hrep.pointInj, hrep.disjRegFleet, hrep.disjRegRes, hclosedNF'⟩, by simp [nonFleet, hkeys'],
    ⟨by rw [hkeys'], fun j _ hna => hkeep j hna, fun _ _ => rfl⟩⟩
  · intro u hu
    obtain ⟨hres, ⟨hRow, hRd, h3⟩, hm, hp, hh⟩ := hrep.pages u hu
    exact ⟨hres, ⟨hRow, (hkeep _ (hnotArea_desc (.head u) hu)).trans hRd, h3⟩, hm, hp, hh⟩
  · intro idx hi
    obtain ⟨lRow, lRd, l4, l5⟩ := hrep.lines idx hi
    exact ⟨lRow, (hkeep _ (hnotArea_desc (.line idx) hi)).trans lRd, l4, l5⟩

/-- Key helper 2: `BucketRep` is preserved when `S.insert`/`S.delete`/`S.clear`
updates one resident slot `r = page u` inside `owned`. -/
theorem BucketRep.after_slot {S : PhysSecondary hp X} {c e page point owned resSet m db}
    (hrep : BucketRep S c e page point owned resSet m db)
    {u : ℕ} (hu : Incidence.Ref.head u ∈ c.nodes.live)
    {ownedS' : Rows 12} {st' : S.State} {hNew : SecondaryStore.State V}
    (hdis : ownedS'.Disjoint (dropKeys owned (m (page u)).owned.keys))
    (hat : S.At (ownedS' ∪ dropKeys owned (m (page u)).owned.keys) (page u) (m (page u)).header st' ownedS')
    (hpres : ∀ oldA newA, (m (page u)).owned.lookup (m (page u)).header = some oldA →
      ownedS'.lookup (m (page u)).header = some newA →
      newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11)
    (hmod : S.model st' = hNew.heap)
    (hpts : S.points st' = Columns.Dictionary.contents hNew.members)
    (hhist : S.history st' = hNew.epoch.history) :
    let r := page u
    let owned' := ownedS' ∪ dropKeys owned (m r).owned.keys
    let m' := Function.update m r ⟨(m r).header, st', ownedS'⟩
    let db' : BucketMemory.State V := ⟨db.links, Function.update db.heaps u hNew⟩
    BucketRep S c e page point owned' resSet m' db' ∧
    fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit st' ∧
    nonFleet owned' resSet m' = nonFleet owned resSet m ∧
    NonFleetKept c resSet m m' owned owned' := by
  let r := page u
  let owned' := ownedS' ∪ dropKeys owned (m r).owned.keys
  let m' := Function.update m r ⟨(m r).header, st', ownedS'⟩
  let db' : BucketMemory.State V := ⟨db.links, Function.update db.heaps u hNew⟩
  have hrIn : r ∈ resSet := (hrep.pages u hu).1
  obtain ⟨hfleet', hcred', hkeepDrop, hnoDirNew, hnonF⟩ :=
    hrep.fleet.update_slot hrIn rfl hdis hat hpres
  have hregNotOld : ∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c k ref ∉ (m r).owned.keys :=
    fun k ref href hm => hrep.disjRegFleet k ref href (Finset.mem_biUnion.mpr ⟨r, hrIn, hm⟩)
  have hregInDrop : ∀ k ref, ref ∈ c.nodes.live →
      Registry.Native.loc c k ref ∈ (dropKeys owned (m r).owned.keys).keys := by
    intro k ref href
    rw [dropKeys_keys, Finset.mem_sdiff]
    exact ⟨hrep.regIn k ref href, hregNotOld k ref href⟩
  have hregNotNew : ∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c k ref ∉ ownedS'.keys :=
    fun k ref href hm => hdis _ (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (hregInDrop k ref href))
  have hregKeep : ∀ k ref, ref ∈ c.nodes.live →
      owned'.lookup (Registry.Native.loc c k ref) = owned.lookup (Registry.Native.loc c k ref) :=
    fun k ref href => hkeepDrop _ (hregNotOld k ref href) (hregNotNew k ref href)
  have hreg' : Registry.Native.At c e (Barrier.projectN 6 owned') db.links := by
    refine ⟨?_, ?_, hrep.reg.books⟩
    · intro ref href
      obtain ⟨row, rd, ports⟩ := hrep.reg.descriptors ref href
      refine ⟨row, ?_, ports⟩
      have hk := hregKeep none ref href
      change owned'.lookup (c.nodes.address ref) = owned.lookup (c.nodes.address ref) at hk
      rw [Barrier.projectN_lookup, hk, ← Barrier.projectN_lookup]; exact rd
    · intro k ref href
      have hk := hregKeep (some k) ref href
      change owned'.lookup ((c.sites k).address ref) = owned.lookup ((c.sites k).address ref) at hk
      rw [Barrier.projectN_lookup, hk, ← Barrier.projectN_lookup]
      exact hrep.reg.lanes k ref href
  have hdisjRegFleet' : ∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c k ref ∉ fleetKeys resSet m' := by
    intro k ref href hm
    obtain ⟨s, hs, his⟩ := Finset.mem_biUnion.mp hm
    by_cases hsr : s = r
    · subst hsr; simp only [m', Function.update_self] at his; exact hregNotNew k ref href his
    · simp only [m', Function.update_of_ne hsr] at his
      exact hrep.disjRegFleet k ref href (Finset.mem_biUnion.mpr ⟨s, hs, his⟩)
  have hclosedNF' : ∀ j row, owned'.lookup j = some row → j ∉ fleetKeys resSet m' →
      ∀ f : Fin 6, ∀ addr, row (Fin.castAdd 6 f) = .ptr addr →
        addr ∈ owned'.keys \ fleetKeys resSet m' ∨ (∃ s ∈ resSet, addr = (m' s).header) := by
    intro j row rd hjNF' f addr hf
    have hjMem : j ∈ owned'.keys \ fleetKeys resSet m' :=
      Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, hjNF'⟩
    rw [hnonF] at hjMem
    have hjNF : j ∉ fleetKeys resSet m := (Finset.mem_sdiff.mp hjMem).2
    have hjNotOld : j ∉ (m r).owned.keys := fun hm => hjNF (Finset.mem_biUnion.mpr ⟨r, hrIn, hm⟩)
    have hjNotNew : j ∉ ownedS'.keys := fun hm => hjNF' (Finset.mem_biUnion.mpr ⟨r, hrIn, by simpa [m'] using hm⟩)
    have rdOld : owned.lookup j = some row := (hkeepDrop j hjNotOld hjNotNew).symm.trans rd
    rcases hrep.closedNonFleet6 j row rdOld hjNF f addr hf with h1 | ⟨s, hs, hEq⟩
    · exact .inl (hnonF.symm ▸ h1)
    · refine .inr ⟨s, hs, ?_⟩
      by_cases hsr : s = r
      · subst hsr; simp [m', hEq]
      · simp [m', hsr, hEq]
  refine ⟨⟨hreg', hrep.regClosed, fun k ref href => by rw [Finmap.keys_union]; exact Finset.mem_union_right _ (hregInDrop k ref href),
    hfleet', ?_, hrep.pageInj, ?_, hrep.pointInj, hdisjRegFleet', hrep.disjRegRes, hclosedNF'⟩,
    hcred', by change (owned'.keys \ fleetKeys resSet m').card = (owned.keys \ fleetKeys resSet m).card; rw [hnonF],
    ⟨hnonF, fun j hj _ => by
      have hjNF : j ∉ fleetKeys resSet m := (Finset.mem_sdiff.mp hj).2
      have hjNF' : j ∉ fleetKeys resSet m' := (Finset.mem_sdiff.mp (hnonF.symm ▸ hj)).2
      exact hkeepDrop j (fun hm => hjNF (Finset.mem_biUnion.mpr ⟨r, hrIn, hm⟩))
        (fun hm => hjNF' (Finset.mem_biUnion.mpr ⟨r, hrIn, by simpa [m'] using hm⟩)),
     fun s _ => by
       by_cases hsr : s = r
       · subst hsr; simp [r]
       · simp [hsr, r]⟩⟩
  · intro v hv
    by_cases hvu : v = u
    · subst hvu
      obtain ⟨_, ⟨hRow, hRd, h3⟩, _, _, _⟩ := hrep.pages v hv
      refine ⟨hrIn, ⟨hRow, (hregKeep none (.head v) hv).trans hRd, h3⟩, ?_, ?_, ?_⟩
      · change S.model (Function.update m (page v) ⟨(m (page v)).header, st', ownedS'⟩ (page v)).state =
          (Function.update db.heaps v hNew v).heap
        simp [hmod]
      · change S.points (Function.update m (page v) ⟨(m (page v)).header, st', ownedS'⟩ (page v)).state =
          Columns.Dictionary.contents (Function.update db.heaps v hNew v).members
        simp [hpts]
      · change S.history (Function.update m (page v) ⟨(m (page v)).header, st', ownedS'⟩ (page v)).state =
          (Function.update db.heaps v hNew v).epoch.history
        simp [hhist]
    · obtain ⟨hresV, ⟨hRow, hRd, h3⟩, hmV, hpV, hhV⟩ := hrep.pages v hv
      have hnePage : page v ≠ r := fun eq => hvu (hrep.pageInj v u hv hu eq)
      refine ⟨hresV, ⟨hRow, (hregKeep none (.head v) hv).trans hRd, h3⟩, ?_, ?_, ?_⟩
      · change S.model (Function.update m r _ (page v)).state = (Function.update db.heaps u hNew v).heap
        simp [hnePage, hvu, hmV]
      · change S.points (Function.update m r _ (page v)).state =
          Columns.Dictionary.contents (Function.update db.heaps u hNew v).members
        simp only [Function.update_of_ne hnePage, Function.update_of_ne hvu]
        exact hpV
      · change S.history (Function.update m r _ (page v)).state = (Function.update db.heaps u hNew v).epoch.history
        simp [hnePage, hvu, hhV]
  · intro idx hi
    obtain ⟨lRow, lRd, l4, l5⟩ := hrep.lines idx hi
    exact ⟨lRow, (hregKeep none (.line idx) hi).trans lRd, l4, l5⟩

/-- Fixed register bank for `PolyFleet` routines over `S`:
- low `0 .. lowR S - 1` hosts embedded calls to `S.*`, `Registry12.*`, and `mergeSort12`;
- high `hi S 0 .. hi S 15` holds caller locals untouched by ALL embedded calls! -/
abbrev lowR (S : PhysSecondary hp X) := max 16 S.regs
abbrev R (S : PhysSecondary hp X) := lowR S + 16

def lo (S : PhysSecondary hp X) (k : ℕ) (hk : k < lowR S) : Fin (R S) :=
  ⟨k, by dsimp [R]; omega⟩

def hi (S : PhysSecondary hp X) (k : Fin 16) : Fin (R S) :=
  Fin.natAdd (lowR S) k

def embS (S : PhysSecondary hp X) : Fin S.regs ↪ Fin (R S) :=
  (Fin.castLEEmb (by dsimp [lowR]; omega)).trans (Fin.castAddEmb 16)

def embReg (S : PhysSecondary hp X) : Fin 15 ↪ Fin (R S) :=
  (Fin.castLEEmb (by dsimp [lowR]; omega)).trans (Fin.castAddEmb 16)

def embSort (S : PhysSecondary hp X) : Fin 16 ↪ Fin (R S) :=
  (Fin.castLEEmb (by dsimp [lowR]; omega)).trans (Fin.castAddEmb 16)

private theorem hi_ne_embS (S : PhysSecondary hp X) (k : Fin 16) (j : Fin S.regs) :
    hi S k ≠ embS S j := by
  intro eq; have := congrArg Fin.val eq
  simp only [hi, embS, Fin.natAdd, Function.Embedding.trans_apply, Fin.castLEEmb_apply,
    Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_castLE] at this
  have : j.val < lowR S := lt_of_lt_of_le j.isLt (le_max_right ..)
  omega

private theorem hi_ne_embReg (S : PhysSecondary hp X) (k : Fin 16) (j : Fin 15) :
    hi S k ≠ embReg S j := by
  intro eq; have := congrArg Fin.val eq
  simp only [hi, embReg, Fin.natAdd, Function.Embedding.trans_apply, Fin.castLEEmb_apply,
    Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_castLE] at this
  have : j.val < lowR S := lt_of_lt_of_le j.isLt (by dsimp [lowR]; omega)
  omega

private theorem hi_ne_embSort (S : PhysSecondary hp X) (k : Fin 16) (j : Fin 16) :
    hi S k ≠ embSort S j := by
  intro eq; have := congrArg Fin.val eq
  simp only [hi, embSort, Fin.natAdd, Function.Embedding.trans_apply, Fin.castLEEmb_apply,
    Fin.castAddEmb_apply, Fin.val_castAdd, Fin.val_castLE] at this
  have : j.val < lowR S := lt_of_lt_of_le j.isLt (le_max_left ..)
  omega

private theorem hi_ne {S : PhysSecondary hp X} {a b : Fin 16} (hab : a ≠ b) :
    hi S a ≠ hi S b := fun eq => hab (Fin.natAdd_injective _ _ eq)

private theorem lo_ne_hi (S : PhysSecondary hp X) {k : ℕ} (hk : k < lowR S) (j : Fin 16) :
    lo S k hk ≠ hi S j := by
  intro eq; have := congrArg Fin.val eq; simp [lo, hi] at this; omega

/-! #### 4a. Direct 12-Field Read-Only Helpers (`readOwner12`, `readDirty12`) -/

/-- Read `line_i`'s owner head descriptor in lane `k` (`hi 0 = ptr line_i` → `hi 1 = page c owner`).
Uses `hi 14 = nil`, scratch `hi 15`. Preserves heap and all other registers. -/
def readOwner12 (S : PhysSecondary hp X) (k : Registry.Native.Lane) : Script (R S) 12 :=
  .seq (ops [.assignment (.clear (hi S 14)), .read (hi S 0) (Fin.castAdd 6 k.slot) (hi S 15),
      .read (hi S 15) 2 (hi S 1)])
    (.branch (.equal (hi S 1) (hi S 14)) .skip (.atom (.read (hi S 1) 3 (hi S 1))))

theorem readOwner12_exec (S : PhysSecondary hp X) (k : Registry.Native.Lane)
    (s : Store (R S) 12) {c e state i} {owned frame : Rows 12}
    (hheap : s.heap = owned ∪ frame)
    (hat : Registry.Native.At c e (Barrier.projectN 6 owned) state)
    (hline : Incidence.Ref.line i ∈ c.nodes.live)
    (hptr : s.reg (hi S 0) = .ptr (c.nodes.address (.line i))) :
    ∃ t, (readOwner12 S k).exec s = some t ∧
      t.heap = s.heap ∧
      t.reg (hi S 1) = Registry.Native.page c ((k.get state).owner i) ∧
      (∀ r : Fin (R S), r ≠ hi S 1 → r ≠ hi S 14 → r ≠ hi S 15 → t.reg r = s.reg r) := by
  obtain ⟨row6, rd6, hports⟩ := hat.descriptors (.line i) hline
  rw [Barrier.projectN_lookup] at rd6
  obtain ⟨row12, rd12, rfl⟩ := Option.map_eq_some_iff.mp rd6
  have hlkLine : s.heap.lookup (c.nodes.address (.line i)) = some row12 := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd12)), rd12]
  have hslot : row12 (Fin.castAdd 6 k.slot) = .ptr (c.link k (.line i)) := hports k
  have hlane6 := hat.lanes k (.line i) hline
  rw [Barrier.projectN_lookup] at hlane6
  obtain ⟨lane12, lrd12, hlEq⟩ := Option.map_eq_some_iff.mp hlane6
  have hlkLane : s.heap.lookup (c.link k (.line i)) = some lane12 := by
    change s.heap.lookup ((c.sites k).address (.line i)) = some lane12
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lrd12)), lrd12]
  have hval2 : lane12 2 = Incidence.Native.ownerWord (c.sites k) ((k.get state).owner i) := by
    have := congrFun hlEq 2
    simpa [Barrier.projectRow, Incidence.Native.values, Incidence.Native.aux] using this
  let s1 := ((s.put (hi S 14) .nil).put (hi S 15) (.ptr (c.link k (.line i)))).put (hi S 1)
    (Incidence.Native.ownerWord (c.sites k) ((k.get state).owner i))
  have hev1 : (ops [.assignment (.clear (hi S 14)), .read (hi S 0) (Fin.castAdd 6 k.slot) (hi S 15),
      .read (hi S 15) 2 (hi S 1)] : Script (R S) 12).exec s = some s1 := by
    let sa := s.put (hi S 14) .nil
    let sb := sa.put (hi S 15) (.ptr (c.link k (.line i)))
    have ha : (Atom.assignment (.clear (hi S 14)) : Atom (R S) 12).exec s = some sa := rfl
    have h0_1 : sa.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
      simp [sa, Store.put, Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 14)), hptr]
    have hb : (Atom.read (hi S 0) (Fin.castAdd 6 k.slot) (hi S 15) : Atom (R S) 12).exec sa = some sb := by
      simp [Atom.exec, h0_1, show sa.heap = s.heap from rfl, hlkLine, hslot, sb]
    have h15_1 : sb.reg (hi S 15) = .ptr (c.link k (.line i)) := Function.update_self ..
    have hc : (Atom.read (hi S 15) 2 (hi S 1) : Atom (R S) 12).exec sb = some s1 := by
      simp [Atom.exec, h15_1, show sb.heap = s.heap from rfl, hlkLane, hval2, s1, sb, sa]
    simp [ops, Script.exec, ha, hb, hc]
  have hs1_14 : s1.reg (hi S 14) = .nil := by
    simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (14 : Fin 16) ≠ 1)),
      Function.update_of_ne (hi_ne (by decide : (14 : Fin 16) ≠ 15))]
  have hs1_1 : s1.reg (hi S 1) = Incidence.Native.ownerWord (c.sites k) ((k.get state).owner i) :=
    Function.update_self ..
  cases hown : (k.get state).owner i with
  | none =>
    have hbr : (Comparison.equal (hi S 1) (hi S 14)).target s1 = some true := by
      simp [Comparison.target, hs1_1, hown, Incidence.Native.ownerWord, hs1_14]
    refine ⟨s1, by simp [readOwner12, Script.exec, hev1, hbr], rfl,
      by simp [hs1_1, hown, Incidence.Native.ownerWord, Registry.Native.page], ?_⟩
    intro r hr1 hr14 hr15
    simp [s1, Store.put, Function.update_of_ne hr1, Function.update_of_ne hr15, Function.update_of_ne hr14]
  | some u =>
    have huLive : Incidence.Ref.head u ∈ c.nodes.live := hat.room k i u hown
    have hhead6 := hat.lanes k (.head u) huLive
    rw [Barrier.projectN_lookup] at hhead6
    obtain ⟨hLane12, hlrdH, hhEq⟩ := Option.map_eq_some_iff.mp hhead6
    have hlkH : s.heap.lookup ((c.sites k).address (.head u)) = some hLane12 := by
      rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hlrdH)), hlrdH]
    have hval3 : hLane12 3 = .ptr (c.nodes.address (.head u)) := by
      have := congrFun hhEq 3
      simpa [Barrier.projectRow, Incidence.Native.values, Registry.Native.Directory.tail] using this
    have hbr : (Comparison.equal (hi S 1) (hi S 14)).target s1 = some false := by
      simp [Comparison.target, hs1_1, hown, Incidence.Native.ownerWord, hs1_14]
    let t := s1.put (hi S 1) (.ptr (c.nodes.address (.head u)))
    have hev2 : (Atom.read (hi S 1) 3 (hi S 1) : Atom (R S) 12).exec s1 = some t := by
      simp [Atom.exec, hs1_1, hown, Incidence.Native.ownerWord, show s1.heap = s.heap from rfl,
        hlkH, hval3, t]
    refine ⟨t, by simp [readOwner12, Script.exec, hev1, hbr, hev2], rfl,
      by simp [t, Store.put, Registry.Native.page, Incidence.Native.ownerWord], ?_⟩
    intro r hr1 hr14 hr15
    simp [t, s1, Store.put, Function.update_of_ne hr1, Function.update_of_ne hr15, Function.update_of_ne hr14]

/-- Read dirty counts of `head_u` in `hi 1` into `hi 14 = actual.count u` and `hi 15 = 2 * settled.count u`.
Then `Comparison.less (hi S 15) (hi S 14)` tests `state.dirty u`! -/
def readDirty12 (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.read (hi S 1) 0 (hi S 14), .read (hi S 14) 2 (hi S 14),
       .read (hi S 1) 2 (hi S 15), .read (hi S 15) 2 (hi S 15),
       .assignment (.arithmetic .add (hi S 15) (hi S 15) (hi S 15))]

theorem readDirty12_exec (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e state u} {owned frame : Rows 12}
    (hheap : s.heap = owned ∪ frame)
    (hat : Registry.Native.At c e (Barrier.projectN 6 owned) state)
    (hhead : Incidence.Ref.head u ∈ c.nodes.live)
    (hptr : s.reg (hi S 1) = .ptr (c.nodes.address (.head u))) :
    ∃ t, (readDirty12 S).exec s = some t ∧
      t.heap = s.heap ∧
      (Comparison.less (hi S 15) (hi S 14)).target t = some (decide (state.dirty u)) ∧
      (∀ r : Fin (R S), r ≠ hi S 14 → r ≠ hi S 15 → t.reg r = s.reg r) := by
  obtain ⟨row6, rd6, hports⟩ := hat.descriptors (.head u) hhead
  rw [Barrier.projectN_lookup] at rd6
  obtain ⟨row12, rd12, rfl⟩ := Option.map_eq_some_iff.mp rd6
  have hlkH : s.heap.lookup (c.nodes.address (.head u)) = some row12 := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rd12)), rd12]
  have hact6 := hat.lanes .actual (.head u) hhead
  rw [Barrier.projectN_lookup] at hact6
  obtain ⟨act12, ard12, haEq⟩ := Option.map_eq_some_iff.mp hact6
  have hlkA : s.heap.lookup (c.link .actual (.head u)) = some act12 := by
    change s.heap.lookup ((c.sites .actual).address (.head u)) = some act12
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some ard12)), ard12]
  have hset6 := hat.lanes .settled (.head u) hhead
  rw [Barrier.projectN_lookup] at hset6
  obtain ⟨set12, srd12, hsEq⟩ := Option.map_eq_some_iff.mp hset6
  have hlkS : s.heap.lookup (c.link .settled (.head u)) = some set12 := by
    change s.heap.lookup ((c.sites .settled).address (.head u)) = some set12
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some srd12)), srd12]
  have ha2 : act12 2 = .scalar (state.actual.count u : ℝ) := by
    have := congrFun haEq 2; simpa [Barrier.projectRow, Incidence.Native.values, Incidence.Native.aux, Registry.Native.Lane.get] using this
  have hs2 : set12 2 = .scalar (state.settled.count u : ℝ) := by
    have := congrFun hsEq 2; simpa [Barrier.projectRow, Incidence.Native.values, Incidence.Native.aux, Registry.Native.Lane.get] using this
  have hr0 : row12 0 = .ptr (c.link .actual (.head u)) := hports .actual
  have hr2 : row12 2 = .ptr (c.link .settled (.head u)) := hports .settled
  let t := (s.put (hi S 14) (.scalar (state.actual.count u : ℝ))).put (hi S 15)
    (.scalar ((state.settled.count u : ℝ) + (state.settled.count u : ℝ)))
  have hev : (readDirty12 S).exec s = some t := by
    simp [readDirty12, ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put,
      Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 14)),
      hptr, hlkH, hr0, hr2, hlkA, hlkS, ha2, hs2, t]
  refine ⟨t, hev, rfl, ?_, fun r hr14 hr15 => by simp [t, Store.put, Function.update_of_ne hr14, Function.update_of_ne hr15]⟩
  simp only [Comparison.target, t, Store.put, Function.update_self,
    Function.update_of_ne (hi_ne (by decide : (14 : Fin 16) ≠ 15)), Registry.State.dirty, two_mul]
  change some (decide (((state.settled.count u : ℝ) + (state.settled.count u : ℝ)) < (state.actual.count u : ℝ))) =
    some (decide (state.settled.count u + state.settled.count u < state.actual.count u))
  congr 1; apply decide_eq_decide.mpr; norm_cast

/-! #### 4b. `polyPlace`: attach an unassigned line `i` to bucket `u` -/

/-! #### 4b. Reusable Slot-Frame & Loop-Flag Helpers -/

private theorem slot_split {S : PhysSecondary hp X} {owned frame : Rows 12} {resSet m r}
    (hf : FleetRep S owned resSet m) (hr : r ∈ resSet) (hdis : owned.Disjoint frame) :
    let rest := dropKeys owned (m r).owned.keys
    owned ∪ frame = (m r).owned ∪ (rest ∪ frame) ∧
    (m r).owned.Disjoint (rest ∪ frame) ∧
    rest.Disjoint frame ∧
    (rest ∪ frame).keys.card = frame.keys.card + (owned.keys.card - (m r).owned.keys.card) := by
  let rest := dropKeys owned (m r).owned.keys
  obtain ⟨hsplit, hdisR⟩ := split_union (hf.sub r hr)
  have hcard := split_card (hf.sub r hr)
  have hsubO : (m r).owned.keys ⊆ owned.keys := by
    intro i hi; obtain ⟨row, rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hi)
    exact Finmap.mem_of_lookup_eq_some (hf.sub r hr i row rd)
  have hdisMF : (m r).owned.Disjoint frame := fun i h1 h2 =>
    hdis i (Finmap.mem_keys.mp (hsubO (Finmap.mem_keys.mpr h1))) h2
  have hdisRF : rest.Disjoint frame := fun i h1 h2 => by
    have hk : i ∈ rest.keys := Finmap.mem_keys.mpr h1
    rw [dropKeys_keys, Finset.mem_sdiff] at hk
    exact hdis i (Finmap.mem_keys.mp hk.1) h2
  refine ⟨by rw [← Finmap.union_assoc, ← hsplit], ?_, hdisRF, ?_⟩
  · intro i h1 h2
    rw [Finmap.mem_union] at h2
    rcases h2 with h2a | h2b
    · exact hdisR i h1 h2a
    · exact hdisMF i h1 h2b
  · rw [Finmap.keys_union, Finset.card_union_of_disjoint]
    · omega
    · rw [Finset.disjoint_left]; intro i h1 h2; exact hdisRF i (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp h2)

private theorem slot_at_union {S : PhysSecondary hp X} {owned frame : Rows 12} {resSet m r}
    (hf : FleetRep S owned resSet m) (hr : r ∈ resSet) :
    S.At (owned ∪ frame) r (m r).header (m r).state (m r).owned := by
  obtain ⟨_, _, ⟨rRow, rRd, r1, r2⟩, _⟩ := S.header_mem (hf.slots r hr)
  exact S.at_congr (hf.slots r hr)
    ⟨rRow, by rw [Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd)), rRd], r1, r2⟩
    (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)

private theorem slot_drop_frame {S : PhysSecondary hp X} {owned frame ownedS' : Rows 12}
    {resSet m r st'} (hf : FleetRep S owned resSet m) (hr : r ∈ resSet)
    (hdisOF : owned.Disjoint frame)
    (hdis : ownedS'.Disjoint (dropKeys owned (m r).owned.keys ∪ frame))
    (hat : S.At (ownedS' ∪ (dropKeys owned (m r).owned.keys ∪ frame)) r (m r).header st' ownedS') :
    S.At (ownedS' ∪ dropKeys owned (m r).owned.keys) r (m r).header st' ownedS' ∧
    ownedS'.Disjoint (dropKeys owned (m r).owned.keys) ∧
    (ownedS' ∪ dropKeys owned (m r).owned.keys).Disjoint frame := by
  have hdisRest : ownedS'.Disjoint (dropKeys owned (m r).owned.keys) :=
    fun i h1 h2 => hdis i h1 (Finmap.mem_union.mpr (.inl h2))
  have hdisF : ownedS'.Disjoint frame :=
    fun i h1 h2 => hdis i h1 (Finmap.mem_union.mpr (.inr h2))
  obtain ⟨_, _, ⟨rRow, rRd, r1, r2⟩, _⟩ := S.header_mem (hf.slots r hr)
  have hrInRest : r ∈ dropKeys owned (m r).owned.keys := by
    rw [← Finmap.mem_keys, dropKeys_keys, Finset.mem_sdiff]
    exact ⟨Finmap.mem_of_lookup_eq_some rRd, hf.noDir r hr r hr⟩
  have hrNotNew : r ∉ ownedS' := fun hm => hdisRest r hm hrInRest
  have hrLk : (ownedS' ∪ dropKeys owned (m r).owned.keys).lookup r = some rRow := by
    rw [Finmap.lookup_union_right hrNotNew, dropKeys_lookup, ite_eq_right (hf.noDir r hr r hr), rRd]
  refine ⟨S.at_congr hat ⟨rRow, hrLk, r1, r2⟩ (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩),
    hdisRest, ?_⟩
  intro i h1 h2
  rw [Finmap.mem_union] at h1
  rcases h1 with h1a | h1b
  · exact hdisF i h1a h2
  · have hk : i ∈ (dropKeys owned (m r).owned.keys).keys := Finmap.mem_keys.mpr h1b
    rw [dropKeys_keys, Finset.mem_sdiff] at hk
    exact hdisOF i (Finmap.mem_keys.mp hk.1) h2

private theorem slot_peak_le {S : PhysSecondary hp X} {c e page point owned frame resSet m db r}
    (hrep : BucketRep S c e page point owned resSet m db) (hr : r ∈ resSet)
    (hdisOF : owned.Disjoint frame) (slot' : Slot S) :
    S.spaceC * (1 + S.history slot'.state) + (dropKeys owned (m r).owned.keys ∪ frame).keys.card ≤
      frame.keys.card + nonFleet owned resSet m + fleetCap resSet (Function.update m r slot') := by
  have hcard := (slot_split hrep.fleet hr hdisOF).2.2.2
  have hown := hrep.owned_card_eq
  have hoth := hrep.fleet.other_space hr
  have hcap := fleetCap_update (m := m) hr slot'
  have hleSlot : (m r).owned.keys.card ≤ (fleetKeys resSet m).card := by
    rw [hrep.fleet.card_eq]
    exact Finset.single_le_sum (f := fun s => (m s).owned.keys.card) (fun _ _ => Nat.zero_le _) hr
  have hcapErase : ∑ s ∈ resSet.erase r, S.spaceC * (1 + S.history (m s).state) +
      S.spaceC * (1 + S.history (m r).state) = fleetCap resSet m :=
    Finset.sum_erase_add resSet (fun s => S.spaceC * (1 + S.history (m s).state)) hr
  omega

/-- Set `dst := .nil` if `src ≠ nilReg`, else `.scalar 1`. -/
def setNeNilR (S : PhysSecondary hp X) (src nilReg dst : Fin (R S)) : Script (R S) 12 :=
  .branch (.equal src nilReg) (assign (.constant 1 dst)) (assign (.clear dst))

private theorem setNeNilR_exec (S : PhysSecondary hp X) (s : Store (R S) 12)
    (src nilReg dst : Fin (R S)) (hnil : s.reg nilReg = .nil) :
    (setNeNilR S src nilReg dst).exec s =
      some (s.put dst (if s.reg src = .nil then .scalar 1 else .nil)) := by
  by_cases h : s.reg src = .nil <;>
    simp [setNeNilR, Script.exec, Comparison.target, h, hnil, assign, Atom.exec, Assignment.eval]

/-! #### 4c. `polyEditHome`: update canonical home of line `i` (`BucketMemory.editHome`) -/

def prepReg01 (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.assignment (.copy (hi S 0) (embReg S 0)),
       .assignment (.copy (hi S 1) (embReg S 1))]

/-- Polymorphic 12-field `BucketMemory.editHome`:
`hi 0 = ptr (line i)`, `hi 1 = page c dest`. Preserves `hi 0 .. hi 14` and `frame`. -/
def polyEditHome (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((prepReg01 S).code (hi S 15))
    (RegisterMap.program (regEdit12 .canonical) (embReg S))

theorem polyEditHome_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db i} {dest : Option ℕ}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : BucketRep S c e page point owned resSet m db)
    (hline : Incidence.Ref.line i ∈ c.nodes.live)
    (hroom : Registry.Native.Room c dest)
    (h0 : s.reg (hi S 0) = .ptr (c.nodes.address (.line i)))
    (h1 : s.reg (hi S 1) = Registry.Native.page c dest) :
    let z := BucketMemory.editHome db i dest
    ∃ t owned',
      (polyEditHome S).Runs s t 172 (s.size + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      BucketRep S c e page point owned' resSet m z.ret ∧
      nonFleet owned' resSet m = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m owned owned' ∧
      (∀ k : Fin 16, k.val < 15 → t.reg (hi S k) = s.reg (hi S k)) := by
  let s1 := (s.put (embReg S 0) (s.reg (hi S 0))).put (embReg S 1) (s.reg (hi S 1))
  have hev1 : (prepReg01 S).exec s = some s1 := by
    have hne : hi S 1 ≠ embReg S 0 := hi_ne_embReg S 1 0
    simp [prepReg01, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      Function.update_of_ne hne, s1]
  have step1 := ((prepReg01 S).sound (hi S 15) hev1).1
  have hcost1 : (prepReg01 S).cost ≤ 4 := by simp [prepReg01, ops, Script.cost]
  have hs1_r0 : (RegisterMap.gather (embReg S) s1).reg 0 = .ptr (c.nodes.address (.line i)) := by
    simp [RegisterMap.gather, s1, Store.put, h0]
  have hs1_r1 : (RegisterMap.gather (embReg S) s1).reg 1 = Registry.Native.page c dest := by
    simp [RegisterMap.gather, s1, Store.put, h1]
  obtain ⟨tSub, owned', runSub, hth, hdis', hreg', hkeys', hkeep, _, _⟩ :=
    regEdit12_runs .canonical (RegisterMap.gather (embReg S) s1) hheap hdis hrep.reg hrep.regIn
      hrep.closed6 hline dest hroom hs1_r0 hs1_r1
  have runLift := RegisterMap.runs (regEdit12 .canonical) (embReg S) s1.reg runSub
  rw [RegisterMap.store_gather] at runLift
  let t := RegisterMap.store (embReg S) s1.reg tSub
  have hwhole := Routine.seq_runs (hi S 15) step1 runLift
  obtain ⟨hrep', hnf', hkept'⟩ := hrep.after_regEdit hline hroom hreg' hkeys' hkeep
  refine ⟨t, owned', hwhole.mono (by omega) (by simp [s1, Store.size, Store.put, RegisterMap.gather]),
    hth, hdis', hrep', hnf', hkept', ?_⟩
  intro k _
  have h1' : t.reg (hi S k) = s1.reg (hi S k) :=
    RegisterMap.outside (embReg S) s1.reg tSub.reg (fun j => (hi_ne_embReg S k j).symm)
  rw [h1']
  simp [s1, Store.put, Function.update_of_ne (hi_ne_embReg S k 1), Function.update_of_ne (hi_ne_embReg S k 0)]

/-! #### 4d. `polyPlace`: attach an unassigned line `i` to bucket `u` -/

def placePrepS (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.read (hi S 1) 3 (embS S ⟨0, by have := S.hregs; omega⟩),
       .read (hi S 0) 4 (embS S ⟨1, by have := S.hregs; omega⟩),
       .read (hi S 0) 5 (embS S ⟨2, by have := S.hregs; omega⟩)]

/-- Polymorphic 12-field `BucketMemory.place` (for `dest = some u`):
`hi 0 = ptr (line i)`, `hi 1 = ptr (head u)`. Preserves `hi 0 .. hi 14` and `frame`. -/
def polyPlace (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((prepReg01 S).code (hi S 15))
    (.seq (hi S 15) (RegisterMap.program (regEdit12 .actual) (embReg S))
      (.seq (hi S 15) ((placePrepS S).code (hi S 15))
        (RegisterMap.program S.insert (embS S))))

private theorem place_eq_insert {point : ℕ → Point} {db : BucketMemory.State V} {i u : ℕ}
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hnotMem : point i ∉ BucketMemory.contents db u) :
    let z := (BucketMemory.place hp.toVerticalHeap point db i (some u)).ret
    let zC := BucketMemory.place (costHeap D) point (shadowDB db) i (some u)
    (z.heaps u).heap = (hp.insert (db.heaps u).heap (point i)).ret ∧
    (z.heaps u).epoch.history = (db.heaps u).epoch.history + 1 ∧
    Columns.Dictionary.contents (z.heaps u).members = Insert.insert (point i) (BucketMemory.contents db u) ∧
    logBudget ((db.heaps u).epoch.history + 1) + 4 ≤ zC.time := by
  have hlu := (SecondaryStore.lookup_ok (point i) (db.heaps u).members (hval.2.1 u).1).1
  have hfalse : (SecondaryStore.lookup (toLex (point i)) (db.heaps u).members).ret.isSome = false :=
    Bool.eq_false_iff.mpr (mt hlu.mp hnotMem)
  have hcont := (Columns.Dictionary.insert_correct (db.heaps u).members (hval.2.1 u).1 (point i)).2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [BucketMemory.place, SecondaryStore.put, hfalse, SecondaryStore.insert]
  · simp [BucketMemory.place, SecondaryStore.put, hfalse, SecondaryStore.insert, Rebuild.Epoch.insert]
  · simp only [BucketMemory.place, SecondaryStore.put, hfalse, Bool.false_eq_true, ↓reduceIte,
      SecondaryStore.insert, BucketMemory.contents, Function.update_self, Columns.Tree.insert]
    exact hcont
  · simp only [BucketMemory.place, shadowDB, shadowStore, SecondaryStore.put, hfalse,
      Bool.false_eq_true, ↓reduceIte, SecondaryStore.insert]
    have ht : ((costHeap D).insert (Columns.Dictionary.contents (db.heaps u).members, (db.heaps u).epoch.history)
        (point i)).time = logBudget ((db.heaps u).epoch.history + 1) := rfl
    rw [ht]; omega

theorem polyPlace_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db i u}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : BucketRep S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hfresh : db.links.actual.owner i = none)
    (hline : Incidence.Ref.line i ∈ c.nodes.live)
    (hhead : Incidence.Ref.head u ∈ c.nodes.live)
    (h0 : s.reg (hi S 0) = .ptr (c.nodes.address (.line i)))
    (h1 : s.reg (hi S 1) = .ptr (c.nodes.address (.head u))) :
    let z := BucketMemory.place hp.toVerticalHeap point db i (some u)
    let zC := BucketMemory.place (costHeap D) point (shadowDB db) i (some u)
    ∃ t owned' m' work,
      (polyPlace S).Runs s t work (frame.keys.card + nonFleet owned resSet m + fleetCap resSet m' + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      BucketRep S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      fleetCap resSet m ≤ fleetCap resSet m' ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + (S.rate + 180) * zC.time ∧
      (∀ k : Fin 16, k.val < 15 → t.reg (hi S k) = s.reg (hi S k)) := by
  have hroom : Registry.Native.Room c (some u) := fun v hv => by cases hv; exact hhead
  have hnotMem : point i ∉ BucketMemory.contents db u := hrep.not_mem_of_none hval hfresh hline
  -- Step 1: copy `hi 0, hi 1` → `embReg 0, embReg 1`
  let s1 := (s.put (embReg S 0) (s.reg (hi S 0))).put (embReg S 1) (s.reg (hi S 1))
  have hev1 : (prepReg01 S).exec s = some s1 := by
    have hne : hi S 1 ≠ embReg S 0 := hi_ne_embReg S 1 0
    simp [prepReg01, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, Function.update_of_ne hne, s1]
  have step1 := ((prepReg01 S).sound (hi S 15) hev1).1
  have hcost1 : (prepReg01 S).cost ≤ 4 := by simp [prepReg01, ops, Script.cost]
  have hs1_r0 : (RegisterMap.gather (embReg S) s1).reg 0 = .ptr (c.nodes.address (.line i)) := by
    simp [RegisterMap.gather, s1, Store.put, h0]
  have hs1_r1 : (RegisterMap.gather (embReg S) s1).reg 1 = Registry.Native.page c (some u) := by
    simp [RegisterMap.gather, s1, Store.put, h1, Registry.Native.page, Incidence.Native.ownerWord]
  -- Step 2: `regEdit12 .actual`
  obtain ⟨tSub, owned1, runReg, ht2h, hdis1, hreg1, hkeys1, hkeep1, _, _⟩ :=
    regEdit12_runs .actual (RegisterMap.gather (embReg S) s1) hheap hdis hrep.reg hrep.regIn
      hrep.closed6 hline (some u) hroom hs1_r0 hs1_r1
  have runRegL := RegisterMap.runs (regEdit12 .actual) (embReg S) s1.reg runReg
  rw [RegisterMap.store_gather] at runRegL
  let s2 := RegisterMap.store (embReg S) s1.reg tSub
  obtain ⟨hrep1, hnf1, hkept1⟩ := hrep.after_regEdit hline hroom hreg1 hkeys1 hkeep1
  have hs2hi : ∀ k : Fin 16, s2.reg (hi S k) = s.reg (hi S k) := fun k => by
    have h1' : s2.reg (hi S k) = s1.reg (hi S k) :=
      RegisterMap.outside (embReg S) s1.reg tSub.reg (fun j => (hi_ne_embReg S k j).symm)
    rw [h1']; simp [s1, Store.put, Function.update_of_ne (hi_ne_embReg S k 1), Function.update_of_ne (hi_ne_embReg S k 0)]
  -- Step 3: `placePrepS` reads `r = page u`, `(point i).1`, `(point i).2` into `embS 0..2`
  obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, hmU, hpU, hhU⟩ := hrep1.pages u hhead
  obtain ⟨lRow, lRd, l4, l5⟩ := hrep1.lines i hline
  have hlkH : s2.heap.lookup (c.nodes.address (.head u)) = some hRow := by
    change tSub.heap.lookup (c.nodes.address (.head u)) = some hRow
    rw [ht2h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hRd)), hRd]
  have hlkL : s2.heap.lookup (c.nodes.address (.line i)) = some lRow := by
    change tSub.heap.lookup (c.nodes.address (.line i)) = some lRow
    rw [ht2h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lRd)), lRd]
  let r := page u
  let s3a := s2.put (embS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)
  let s3b := s3a.put (embS S ⟨1, by have := S.hregs; omega⟩) (.scalar (point i).1)
  let s3 := s3b.put (embS S ⟨2, by have := S.hregs; omega⟩) (.scalar (point i).2)
  have hev3 : (placePrepS S).exec s2 = some s3 := by
    have ha : (Atom.read (hi S 1) 3 (embS S ⟨0, by have := S.hregs; omega⟩) : Atom (R S) 12).exec s2 = some s3a := by
      simp [Atom.exec, hs2hi 1, h1, hlkH, h3, s3a, r]
    have hb : (Atom.read (hi S 0) 4 (embS S ⟨1, by have := S.hregs; omega⟩) : Atom (R S) 12).exec s3a = some s3b := by
      have hr0 : s3a.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
        simp [s3a, Store.put, Function.update_of_ne (hi_ne_embS S 0 ⟨0, by have := S.hregs; omega⟩), hs2hi 0, h0]
      simp [Atom.exec, hr0, show s3a.heap = s2.heap from rfl, hlkL, l4, s3b]
    have hc : (Atom.read (hi S 0) 5 (embS S ⟨2, by have := S.hregs; omega⟩) : Atom (R S) 12).exec s3b = some s3 := by
      have hr0 : s3b.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
        simp [s3b, s3a, Store.put, Function.update_of_ne (hi_ne_embS S 0 ⟨1, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne_embS S 0 ⟨0, by have := S.hregs; omega⟩), hs2hi 0, h0]
      simp [Atom.exec, hr0, show s3b.heap = s2.heap from rfl, hlkL, l5, s3]
    simp [placePrepS, ops, Script.exec, ha, hb, hc]
  have step3 := ((placePrepS S).sound (hi S 15) hev3).1
  have hcost3 : (placePrepS S).cost ≤ 6 := by simp [placePrepS, ops, Script.cost]
  -- Step 4: `S.insert` on `r = page u`
  obtain ⟨hsplit, hdisMR, _, _⟩ := slot_split hrep1.fleet hrIn hdis1
  have hat3 : S.At (RegisterMap.gather (embS S) s3).heap r (m r).header (m r).state (m r).owned := by
    change S.At tSub.heap r (m r).header (m r).state (m r).owned
    rw [ht2h]; exact slot_at_union hrep1.fleet hrIn
  have hs3h : (RegisterMap.gather (embS S) s3).heap = (m r).owned ∪ (dropKeys owned1 (m r).owned.keys ∪ frame) := by
    change tSub.heap = _; rw [ht2h]; exact hsplit
  have hne01 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨1, by have := S.hregs; omega⟩ := by
    intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
  have hne02 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
    intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
  have hne12 : embS S ⟨1, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
    intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
  obtain ⟨tS, ownedS', st', wS, runS, htSh, hdisS, hatS, hmodS, hptsS, hhistS, hpresS, hworkS⟩ :=
    S.insert_runs (RegisterMap.gather (embS S) s3) (m r).owned (dropKeys owned1 (m r).owned.keys ∪ frame)
      r (m r).header (m r).state (point i) hs3h hdisMR hat3 (hpU.symm ▸ hnotMem)
      (by simp [RegisterMap.gather, s3, s3b, s3a, Store.put, hne02, hne01])
      (by simp [RegisterMap.gather, s3, s3b, Store.put, hne12])
      (by simp [RegisterMap.gather, s3, Store.put])
  have runSL := RegisterMap.runs S.insert (embS S) s3.reg runS
  rw [RegisterMap.store_gather] at runSL
  let t := RegisterMap.store (embS S) s3.reg tS
  obtain ⟨hatOwn', hdisRest', hdisOwnF'⟩ := slot_drop_frame hrep1.fleet hrIn hdis1 hdisS (htSh ▸ hatS)
  obtain ⟨hmodZ, hhistZ, hcontZ, htimeC⟩ := place_eq_insert (D := D) hval hnotMem
  have hmodEq : S.model st' = ((BucketMemory.place hp.toVerticalHeap point db i (some u)).ret.heaps u).heap := by
    rw [hmodS, hmU, hmodZ]
  have hptsEq : S.points st' = Columns.Dictionary.contents ((BucketMemory.place hp.toVerticalHeap point db i (some u)).ret.heaps u).members := by
    rw [hptsS, hpU, hcontZ]; rfl
  have hhistEq : S.history st' = ((BucketMemory.place hp.toVerticalHeap point db i (some u)).ret.heaps u).epoch.history := by
    rw [hhistS, hhU, hhistZ]
  obtain ⟨hrep', hcred', hnf', hkept'⟩ := hrep1.after_slot hhead hdisRest' hatOwn' hpresS hmodEq hptsEq hhistEq
  let owned' := ownedS' ∪ dropKeys owned1 (m r).owned.keys
  let m' := Function.update m r ⟨(m r).header, st', ownedS'⟩
  have hcapGe : fleetCap resSet m ≤ fleetCap resSet m' :=
    fleetCap_update_ge hrIn ⟨(m r).header, st', ownedS'⟩ (by simp [hhistS, r])
  have hpeakS : S.spaceC * (1 + S.history (m r).state + 1) + (dropKeys owned1 (m r).owned.keys ∪ frame).keys.card ≤
      frame.keys.card + nonFleet owned resSet m + fleetCap resSet m' := by
    have hsp := slot_peak_le hrep1 hrIn hdis1 ⟨(m r).header, st', ownedS'⟩
    simp only [hhistS, hnf1] at hsp
    change S.spaceC * (1 + S.history (m r).state + 1) + _ ≤ _
    have hadd : 1 + S.history (m r).state + 1 = 1 + (S.history (m r).state + 1) := by omega
    rw [hadd]; exact hsp
  have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
    change s.heap.keys.card ≤ _
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hrep.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2; exact hdis x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)
  have hs2Sz : s2.size = s.size := by
    change tSub.heap.keys.card = s.heap.keys.card
    rw [ht2h, hheap, Finmap.keys_union, Finmap.keys_union, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, hkeys1]
    · rw [Finset.disjoint_left]; intro x hx1 hx2; exact hdis x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)
    · rw [Finset.disjoint_left]; intro x hx1 hx2; exact hdis1 x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)
  have hwhole := Routine.seq_runs (hi S 15) step1
    (Routine.seq_runs (hi S 15) runRegL (Routine.seq_runs (hi S 15) step3 runSL))
  refine ⟨t, owned', m', _,
    hwhole.mono le_rfl (by
      have h1s : s1.size = s.size := rfl
      have h3s : s3.size = s2.size := rfl
      have hgSz : (RegisterMap.gather (embReg S) s1).size = s.size := rfl
      omega),
    by change tS.heap = _; rw [htSh, Finmap.union_assoc], hdisOwnF',
    by simpa [BucketMemory.place] using hrep', hnf'.trans hnf1, hkept1.trans hkept', hcapGe, ?_, ?_⟩
  · have hposC : 1 ≤ (BucketMemory.place (costHeap D) point (shadowDB db) i (some u)).time := by omega
    have hhU' : S.history (m r).state = (db.heaps u).epoch.history := hhU
    have hcredR : fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit st' := hcred'
    have hlogC : logBudget (S.history (m r).state + 1) ≤
        (BucketMemory.place (costHeap D) point (shadowDB db) i (some u)).time := by rw [hhU']; omega
    have hmulR : S.rate * logBudget (S.history (m r).state + 1) ≤
        S.rate * (BucketMemory.place (costHeap D) point (shadowDB db) i (some u)).time :=
      Nat.mul_le_mul_left _ hlogC
    have hmulC : 180 ≤ 180 * (BucketMemory.place (costHeap D) point (shadowDB db) i (some u)).time := by omega
    rw [Nat.add_mul]
    omega
  · intro k _
    have htOut : t.reg (hi S k) = s3.reg (hi S k) :=
      RegisterMap.outside (embS S) s3.reg tS.reg (fun j => (hi_ne_embS S k j).symm)
    rw [htOut]
    simp only [s3, s3b, s3a, Store.put,
      Function.update_of_ne (hi_ne_embS S k ⟨2, by have := S.hregs; omega⟩),
      Function.update_of_ne (hi_ne_embS S k ⟨1, by have := S.hregs; omega⟩),
      Function.update_of_ne (hi_ne_embS S k ⟨0, by have := S.hregs; omega⟩), hs2hi k]

/-! #### 4e. `polyClear`: enumerate & unlink bucket `u` and clear its `S` resident -/

def clearPrepEnum (S : PhysSecondary hp X) : Script (R S) 12 :=
  assign (.copy (hi S 1) (embReg S 0))

def clearLoopInit (S : PhysSecondary hp X) : Script (R S) 12 :=
  .seq (ops [.assignment (.copy (embReg S 4) (hi S 2)),
             .assignment (.copy (hi S 2) (hi S 3)),
             .assignment (.clear (hi S 4))])
    (setNeNilR S (hi S 3) (hi S 4) (hi S 14))

def clearLoopPrep (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.read (hi S 3) 0 (embReg S 0),
       .assignment (.clear (embReg S 1))]

def clearLoopAdv (S : PhysSecondary hp X) : Script (R S) 12 :=
  .seq (.atom (.read (hi S 3) 1 (hi S 3)))
    (setNeNilR S (hi S 3) (hi S 4) (hi S 14))

def clearLoopBody (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((clearLoopPrep S).code (hi S 15))
    (.seq (hi S 15) (RegisterMap.program (regEdit12 .actual) (embReg S))
      ((clearLoopAdv S).code (hi S 15)))

def clearPrepS (S : PhysSecondary hp X) : Script (R S) 12 :=
  .atom (.read (hi S 1) 3 (embS S ⟨0, by have := S.hregs; omega⟩))

/-- Polymorphic 12-field `BucketMemory.clear`:
`hi 1 = ptr (head u)` → `hi 2 = pktHead` (`ListAt` of `enumerate .actual u`).
Preserves `hi 1` and `hi 5 .. hi 13`. -/
def polyClear (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((clearPrepEnum S).code (hi S 15))
    (.seq (hi S 15) (RegisterMap.program (regEnum12 .actual) (embReg S))
      (.seq (hi S 15) ((clearLoopInit S).code (hi S 15))
        (.seq (hi S 15) (.repeatWhile (.equal (hi S 14) (hi S 4)) (hi S 15) (clearLoopBody S))
          (.seq (hi S 15) ((clearPrepS S).code (hi S 15))
            (RegisterMap.program S.clear (embS S))))))

/-- Self-contained packet-chain predicate purely on `pktRows`, invariant across all
updates to `owned` and `frame`! -/
def PktChain (pktRows : Rows 12) (c : Registry.Native.Directory) : Word → List Registry.Native.Entry → Prop
  | w, [] => w = .nil
  | w, x :: xs =>
      w = .ptr x.address ∧
      (∃ row, pktRows.lookup x.address = some row ∧
        row 0 = .ptr (c.nodes.address x.site) ∧
        row 1 = Arena.front (xs.map Registry.Native.Entry.address) .nil) ∧
      PktChain pktRows c (Arena.front (xs.map Registry.Native.Entry.address) .nil) xs

private theorem pktChain_erase {pktRows : Rows 12} {c : Registry.Native.Directory}
    {a : ℕ} {w : Word} {xs : List Registry.Native.Entry}
    (hch : PktChain pktRows c w xs) (hnot : a ∉ xs.map Registry.Native.Entry.address) :
    PktChain (pktRows.erase a) c w xs := by
  induction xs generalizing w with
  | nil => exact hch
  | cons y ys ih =>
    obtain ⟨hw, ⟨row, rd, r0, r1⟩, tail⟩ := hch
    have hne : y.address ≠ a := fun eq => hnot (eq ▸ .head _)
    have hnot' : a ∉ ys.map Registry.Native.Entry.address := fun hm => hnot (.tail _ hm)
    exact ⟨hw, ⟨row, (Finmap.lookup_erase_ne hne).trans rd, r0, r1⟩, ih tail hnot'⟩

private theorem pktChain_of_listAt {pktRows rest : Rows 12} {c : Registry.Native.Directory}
    {pt : ℕ → Point} {w : Word} {xs : List Registry.Native.Entry}
    (hpktKeys : pktRows.keys = (xs.map Registry.Native.Entry.address).toFinset)
    (hnd : (xs.map Registry.Native.Entry.address).Nodup)
    (hl : ListAt (pktRows ∪ rest)
      (fun a => match xs.find? (fun x => x.address = a) with | some x => c.nodes.address x.site | none => 0)
      pt w (xs.map Registry.Native.Entry.address)) :
    PktChain pktRows c w xs := by
  have hfind : ∀ x ∈ xs, xs.find? (fun y => y.address = x.address) = some x := by
    intro x hx
    clear * - hx hnd
    induction xs with
    | nil => cases hx
    | cons y ys ih =>
      obtain ⟨hyNot, hnd'⟩ := List.nodup_cons.mp hnd
      rcases List.mem_cons.mp hx with rfl | hmem
      · simp
      · have hne : y.address ≠ x.address := fun eq => hyNot (eq ▸ List.mem_map_of_mem hmem)
        simp [hne, ih hnd' hmem]
  have haux : ∀ (ys : List Registry.Native.Entry) (w0 : Word),
      (∀ y ∈ ys, y ∈ xs) →
      ListAt (pktRows ∪ rest)
        (fun a => match xs.find? (fun x => x.address = a) with | some x => c.nodes.address x.site | none => 0)
        pt w0 (ys.map Registry.Native.Entry.address) →
      PktChain pktRows c w0 ys := by
    intro ys
    induction ys with
    | nil => intro w0 _ h; exact h
    | cons y ys' ih =>
      intro w0 hsub h
      obtain ⟨hw0, ⟨⟨row, rd, r0, r1⟩, _⟩, tail⟩ := h
      have hyXs : y ∈ xs := hsub y (.head _)
      have hyPkt : y.address ∈ pktRows := Finmap.mem_keys.mp (hpktKeys ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hyXs))
      rw [Finmap.lookup_union_left hyPkt] at rd
      have hr0 : row 0 = .ptr (c.nodes.address y.site) := by
        simpa [hfind y hyXs] using r0
      exact ⟨hw0, ⟨row, rd, hr0, r1⟩, ih _ (fun z hz => hsub z (.tail _ hz)) tail⟩
  exact haux xs w (fun _ h => h) hl

private theorem clearLoop_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame pktRows resSet m db}
    (xs : List Registry.Native.Entry) (is : List ℕ)
    (hheap : s.heap = owned ∪ (pktRows ∪ frame))
    (hdisOP : owned.Disjoint (pktRows ∪ frame))
    (hrep : BucketRep S c e page point owned resSet m db)
    (hxs : xs.map Registry.Native.Entry.site = is.map Incidence.Ref.line)
    (hlive : ∀ i ∈ is, Incidence.Ref.line i ∈ c.nodes.live)
    (hpktCh : PktChain pktRows c (s.reg (hi S 3)) xs)
    (h4 : s.reg (hi S 4) = .nil)
    (h14 : s.reg (hi S 14) = (if s.reg (hi S 3) = .nil then .scalar 1 else .nil)) :
    let links' := (BucketMemory.removeLinks db.links is).ret
    ∃ t owned',
      (Routine.repeatWhile (.equal (hi S 14) (hi S 4)) (hi S 15) (clearLoopBody S)).Runs s t
        (185 * is.length + 1) (s.size + 1) ∧
      t.heap = owned' ∪ (pktRows ∪ frame) ∧ owned'.Disjoint (pktRows ∪ frame) ∧
      BucketRep S c e page point owned' resSet m { db with links := links' } ∧
      nonFleet owned' resSet m = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m owned owned' ∧
      owned'.keys = owned.keys ∧
      (∀ k : Fin 16, k ≠ 3 → k ≠ 14 → k ≠ 15 → t.reg (hi S k) = s.reg (hi S k)) := by
  induction xs generalizing s owned db is with
  | nil =>
    cases is with
    | cons _ _ => simp at hxs
    | nil =>
      have h3 : s.reg (hi S 3) = .nil := hpktCh
      have hstop : (Comparison.equal (hi S 14) (hi S 4)).target s = some false := by
        simp [Comparison.target, h14, h3, h4]
      exact ⟨s, owned, (Routine.while_done hstop).mono (by simp) (Nat.le_succ _),
        hheap, hdisOP, hrep, rfl, NonFleetKept.refl .., rfl, fun _ _ _ _ => rfl⟩
  | cons x xs' ih =>
    cases is with
    | nil => simp at hxs
    | cons i is' =>
      simp only [List.map_cons, List.cons.injEq] at hxs
      obtain ⟨hxSite, hxs'⟩ := hxs
      obtain ⟨h3, ⟨pRow, pRd, p0, p1⟩, hpktTail⟩ := hpktCh
      have hgo : (Comparison.equal (hi S 14) (hi S 4)).target s = some true := by
        simp [Comparison.target, h14, h3, h4]
      have hp0_eq : pRow 0 = .ptr (c.nodes.address (.line i)) := by simpa [hxSite] using p0
      have hxInPF : x.address ∈ pktRows ∪ frame := Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)))
      have hxNotOwn : x.address ∉ owned := fun hm => hdisOP x.address hm hxInPF
      have hlkP : s.heap.lookup x.address = some pRow := by
        rw [hheap, Finmap.lookup_union_right hxNotOwn,
          Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)), pRd]
      -- Prep: read `desc = pRow 0` into `embReg 0`, clear `embReg 1`
      let s1 := (s.put (embReg S 0) (.ptr (c.nodes.address (.line i)))).put (embReg S 1) .nil
      have hev1 : (clearLoopPrep S).exec s = some s1 := by
        simp [clearLoopPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
          h3, hlkP, hp0_eq, s1]
      have step1 := ((clearLoopPrep S).sound (hi S 15) hev1).1
      have hcost1 : (clearLoopPrep S).cost ≤ 4 := by simp [clearLoopPrep, ops, Script.cost]
      have hs1_r0 : (RegisterMap.gather (embReg S) s1).reg 0 = .ptr (c.nodes.address (.line i)) := by
        simp [RegisterMap.gather, s1, Store.put]
      have hs1_r1 : (RegisterMap.gather (embReg S) s1).reg 1 = Registry.Native.page c none := by
        simp [RegisterMap.gather, s1, Store.put, Registry.Native.page, Incidence.Native.ownerWord]
      have hiLive : Incidence.Ref.line i ∈ c.nodes.live := hlive i (.head _)
      obtain ⟨tSub, owned1, runReg, ht2h, hdis1, hreg1, hkeys1, hkeep1, _, _⟩ :=
        regEdit12_runs .actual (RegisterMap.gather (embReg S) s1) hheap hdisOP hrep.reg hrep.regIn
          hrep.closed6 hiLive none (fun _ h => by cases h) hs1_r0 hs1_r1
      have runRegL := RegisterMap.runs (regEdit12 .actual) (embReg S) s1.reg runReg
      rw [RegisterMap.store_gather] at runRegL
      let s2 := RegisterMap.store (embReg S) s1.reg tSub
      obtain ⟨hrep1, hnf1, hkept1⟩ := hrep.after_regEdit hiLive (fun _ h => by cases h) hreg1 hkeys1 hkeep1
      have hs2hi : ∀ k : Fin 16, s2.reg (hi S k) = s.reg (hi S k) := fun k => by
        have h1' : s2.reg (hi S k) = s1.reg (hi S k) :=
          RegisterMap.outside (embReg S) s1.reg tSub.reg (fun j => (hi_ne_embReg S k j).symm)
        rw [h1']; simp [s1, Store.put, Function.update_of_ne (hi_ne_embReg S k 1), Function.update_of_ne (hi_ne_embReg S k 0)]
      -- Advance cursor: `hi 3 := pRow 1`, update flag `hi 14`
      have hxNotOwn1 : x.address ∉ owned1 := fun hm => hdis1 x.address hm hxInPF
      have hlkP2 : s2.heap.lookup x.address = some pRow := by
        change tSub.heap.lookup x.address = some pRow
        rw [ht2h, Finmap.lookup_union_right hxNotOwn1,
          Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)), pRd]
      let nxtW := Arena.front (xs'.map Registry.Native.Entry.address) .nil
      let s3 := (s2.put (hi S 3) nxtW).put (hi S 14) (if nxtW = .nil then .scalar 1 else .nil)
      have hev3 : (clearLoopAdv S).exec s2 = some s3 := by
        have ha : (Atom.read (hi S 3) 1 (hi S 3) : Atom (R S) 12).exec s2 = some (s2.put (hi S 3) nxtW) := by
          simp [Atom.exec, hs2hi 3, h3, hlkP2, p1, nxtW]
        have h4m : (s2.put (hi S 3) nxtW).reg (hi S 4) = .nil := by
          simp [Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 3)), hs2hi 4, h4]
        have h3m : (s2.put (hi S 3) nxtW).reg (hi S 3) = nxtW := Function.update_self ..
        simp only [clearLoopAdv, Script.exec, ha, Option.bind_some,
          setNeNilR_exec S _ (hi S 3) (hi S 4) (hi S 14) h4m, h3m, s3]
      have step3 := ((clearLoopAdv S).sound (hi S 15) hev3).1
      have hcost3 : (clearLoopAdv S).cost ≤ 6 := by simp [clearLoopAdv, setNeNilR, assign, Script.cost]
      have hbody := Routine.seq_runs (hi S 15) step1 (Routine.seq_runs (hi S 15) runRegL step3)
      have hs2Sz : s2.size = s.size := by
        change tSub.heap.keys.card = s.heap.keys.card
        rw [ht2h, hheap, card_union_disj hdis1, card_union_disj hdisOP, hkeys1]
      have hs3_3 : s3.reg (hi S 3) = nxtW := by
        simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (3 : Fin 16) ≠ 14))]
      have hs3_4 : s3.reg (hi S 4) = .nil := by
        simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14)),
          Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 3)), hs2hi 4, h4]
      have hs3_14 : s3.reg (hi S 14) = (if s3.reg (hi S 3) = .nil then .scalar 1 else .nil) := by
        rw [hs3_3]; exact Function.update_self ..
      obtain ⟨t, owned', runRest, hth, hdis', hrep', hnf', hkept', hkeys', htkeep⟩ :=
        ih s3 (owned := owned1) (db := { db with links := (Registry.edit .actual db.links i none).ret })
          is' ht2h hdis1 hrep1 hxs' (fun j hj => hlive j (.tail _ hj)) (hs3_3.symm ▸ hpktTail) hs3_4 hs3_14
      have htot := Routine.while_step hgo hbody runRest
      have hs1Sz : s1.size = s.size := rfl
      have hgSz : (RegisterMap.gather (embReg S) s1).size = s.size := rfl
      have hs3Sz : s3.size = s.size := hs2Sz
      refine ⟨t, owned', htot.mono (by simp only [List.length_cons]; omega) (by omega),
        hth, hdis', hrep', hnf'.trans hnf1, hkept1.trans hkept', hkeys'.trans hkeys1, ?_⟩
      intro k hk3 hk14 hk15
      refine (htkeep k hk3 hk14 hk15).trans ?_
      simp [s3, Store.put, Function.update_of_ne (hi_ne hk14), Function.update_of_ne (hi_ne hk3), hs2hi k]

theorem polyClear_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db u}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : BucketRep S c e page point owned resSet m db)
    (_hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hhead : Incidence.Ref.head u ∈ c.nodes.live)
    (h1 : s.reg (hi S 1) = .ptr (c.nodes.address (.head u))) :
    let z := BucketMemory.clear hp.toVerticalHeap db u
    let zC := BucketMemory.clear (costHeap D) (shadowDB db) u
    ∃ t pktRows owned' m' xs work,
      (polyClear S).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1) ∧
      t.heap = pktRows ∪ (owned' ∪ frame) ∧
      pktRows.Disjoint owned' ∧ pktRows.Disjoint frame ∧ owned'.Disjoint frame ∧
      pktRows.keys = (xs.map Registry.Native.Entry.address).toFinset ∧
      (xs.map Registry.Native.Entry.address).Nodup ∧
      xs.map Registry.Native.Entry.site = z.ret.2.map Incidence.Ref.line ∧
      PktChain pktRows c (t.reg (hi S 2)) xs ∧
      BucketRep S c e page point owned' resSet m' z.ret.1 ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      fleetCap resSet m' ≤ fleetCap resSet m ∧
      fleetCredit resSet m' ≤ fleetCredit resSet m ∧
      work ≤ (S.clearC * (S.spaceC + 1) + 300) * zC.time ∧
      (∀ k : Fin 16, k = 1 ∨ (5 ≤ k.val ∧ k.val ≤ 13) → t.reg (hi S k) = s.reg (hi S k)) := by
  -- Step 1: copy `hi 1` → `embReg 0`
  let s1 := s.put (embReg S 0) (s.reg (hi S 1))
  have step1 := ((clearPrepEnum S).sound (hi S 15) (s := s) (t := s1) rfl).1
  have hcost1 : (clearPrepEnum S).cost ≤ 2 := by simp [clearPrepEnum, assign, Script.cost]
  -- Step 2: `regEnum12 .actual`
  obtain ⟨book, hrepBook, hscopeBook⟩ := hrep.reg.books .actual
  have hlines' : ∀ i, Incidence.Ref.line i ∈ c.nodes.live →
      ∃ lRow, owned.lookup (c.nodes.address (.line i)) = some lRow ∧
        lRow 4 = .scalar (point i).1 ∧ lRow 5 = .scalar (point i).2 := hrep.lines
  obtain ⟨tEnum, pktRows, xs, runEnum, htEnumH, hpktDisOwn, hpktDisFrame, hpktKeys, hxsNd,
      horder, htEnum4, _, _, hlistAt⟩ :=
    regEnum12_runs .actual (RegisterMap.gather (embReg S) s1) hheap hdis hrep.reg hrep.regIn
      hrep.closed6 hrepBook hscopeBook hlines' hhead (by simp [RegisterMap.gather, s1, Store.put, h1])
  have runEnumL := RegisterMap.runs (regEnum12 .actual) (embReg S) s1.reg runEnum
  rw [RegisterMap.store_gather] at runEnumL
  let s2 := RegisterMap.store (embReg S) s1.reg tEnum
  have hs2hi : ∀ k : Fin 16, s2.reg (hi S k) = s.reg (hi S k) := fun k => by
    have h1' : s2.reg (hi S k) = s1.reg (hi S k) :=
      RegisterMap.outside (embReg S) s1.reg tEnum.reg (fun j => (hi_ne_embReg S k j).symm)
    rw [h1']; simp [s1, Store.put, Function.update_of_ne (hi_ne_embReg S k 0)]
  have hs2_e4 : s2.reg (embReg S 4) = Arena.front (xs.map Registry.Native.Entry.address) .nil := by
    change RegisterMap.words (embReg S) s1.reg tEnum.reg (embReg S 4) = _
    rw [RegisterMap.inside]; exact htEnum4
  have hpktCh : PktChain pktRows c (Arena.front (xs.map Registry.Native.Entry.address) .nil) xs :=
    pktChain_of_listAt hpktKeys hxsNd (by simpa [htEnumH, htEnum4] using hlistAt)
  have hbookEq : (Incidence.enumerate db.links.actual u).ret = book u :=
    (Incidence.enumerate_ok hrepBook u).1
  have hxsLen : xs.length = db.links.actual.count u := by
    have h1' := congrArg List.length horder
    simp only [List.length_map] at h1'
    exact h1'.trans (hrepBook.size u).symm
  -- Step 3: `clearLoopInit`
  let frontW := Arena.front (xs.map Registry.Native.Entry.address) .nil
  let s3 := (((s2.put (hi S 2) frontW).put (hi S 3) frontW).put (hi S 4) .nil).put (hi S 14)
    (if frontW = .nil then .scalar 1 else .nil)
  have hev3 : (clearLoopInit S).exec s2 = some s3 := by
    let sm1 := s2.put (hi S 2) frontW
    let sm2 := sm1.put (hi S 3) frontW
    let sm := sm2.put (hi S 4) .nil
    have ha1 : (Atom.assignment (.copy (embReg S 4) (hi S 2)) : Atom (R S) 12).exec s2 = some sm1 := by
      simp [Atom.exec, Assignment.eval, hs2_e4, sm1, frontW]
    have ha2 : (Atom.assignment (.copy (hi S 2) (hi S 3)) : Atom (R S) 12).exec sm1 = some sm2 := by
      simp [Atom.exec, Assignment.eval, sm1, Store.put, sm2]
    have ha3 : (Atom.assignment (.clear (hi S 4)) : Atom (R S) 12).exec sm2 = some sm := rfl
    have ha : (ops [.assignment (.copy (embReg S 4) (hi S 2)), .assignment (.copy (hi S 2) (hi S 3)),
        .assignment (.clear (hi S 4))] : Script (R S) 12).exec s2 = some sm := by
      simp only [ops, Script.exec, ha1, ha2, ha3, Option.bind_some]
    have h4m : sm.reg (hi S 4) = .nil := Function.update_self ..
    have h3m : sm.reg (hi S 3) = frontW := by
      simp [sm, sm2, Store.put, Function.update_of_ne (hi_ne (by decide : (3 : Fin 16) ≠ 4))]
    simp only [clearLoopInit, Script.exec, ha, Option.bind_some,
      setNeNilR_exec S sm (hi S 3) (hi S 4) (hi S 14) h4m, h3m, s3, sm, sm2, sm1]
  have step3 := ((clearLoopInit S).sound (hi S 15) hev3).1
  have hcost3 : (clearLoopInit S).cost ≤ 10 := by simp [clearLoopInit, ops, setNeNilR, assign, Script.cost]
  -- Reassociate heap: `pktRows ∪ (owned ∪ frame) = owned ∪ (pktRows ∪ frame)`
  have hdisOP : owned.Disjoint (pktRows ∪ frame) := by
    intro a h1 h2
    rw [Finmap.mem_union] at h2
    rcases h2 with h2a | h2b
    · exact hpktDisOwn a h2a h1
    · exact hdis a h1 h2b
  have hs3h : s3.heap = owned ∪ (pktRows ∪ frame) := by
    change tEnum.heap = _
    rw [htEnumH]
    apply Finmap.ext_lookup
    intro a
    by_cases h1a : a ∈ pktRows
    · have hno : a ∉ owned := fun hm => hpktDisOwn a h1a hm
      rw [Finmap.lookup_union_left h1a, Finmap.lookup_union_right hno, Finmap.lookup_union_left h1a]
    · by_cases h2a : a ∈ owned
      · rw [Finmap.lookup_union_right h1a, Finmap.lookup_union_left h2a, Finmap.lookup_union_left h2a]
      · rw [Finmap.lookup_union_right h1a, Finmap.lookup_union_right h2a, Finmap.lookup_union_right h2a,
          Finmap.lookup_union_right h1a]
  -- Step 4: `clearLoop`
  have hs3_3 : s3.reg (hi S 3) = frontW := by
    simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (3 : Fin 16) ≠ 14)),
      Function.update_of_ne (hi_ne (by decide : (3 : Fin 16) ≠ 4))]
  have hs3_4 : s3.reg (hi S 4) = .nil := by
    simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14))]
  have hs3_14 : s3.reg (hi S 14) = (if s3.reg (hi S 3) = .nil then .scalar 1 else .nil) := by
    rw [hs3_3]; exact Function.update_self ..
  obtain ⟨s4, owned1, runLoop, hs4h, hdis1, hrep1, hnf1, hkept1, hkeys1, hs4keep⟩ :=
    clearLoop_runs S s3 xs (book u) hs3h hdisOP hrep horder
      (fun i hi => (hscopeBook u i hi).2) (hs3_3.symm ▸ hpktCh) hs3_4 hs3_14
  -- Step 5: `clearPrepS` + `S.clear`
  obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, _, _, hhU⟩ := hrep1.pages u hhead
  have hs4_1 : s4.reg (hi S 1) = .ptr (c.nodes.address (.head u)) := by
    refine (hs4keep 1 (by decide) (by decide) (by decide)).trans ?_
    simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 14)),
      Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 4)),
      Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 3)),
      Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 2)), hs2hi 1, h1]
  have hlkH : s4.heap.lookup (c.nodes.address (.head u)) = some hRow := by
    rw [hs4h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hRd)), hRd]
  let r := page u
  let s5 := s4.put (embS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)
  have hev5 : (clearPrepS S).exec s4 = some s5 := by
    simp [clearPrepS, Script.exec, Atom.exec, hs4_1, hlkH, h3, s5, r]
  have step5 := ((clearPrepS S).sound (hi S 15) hev5).1
  have hcost5 : (clearPrepS S).cost ≤ 2 := by simp [clearPrepS, Script.cost]
  obtain ⟨hsplit, hdisMR, _, _⟩ := slot_split hrep1.fleet hrIn hdis1
  have hat5 : S.At (RegisterMap.gather (embS S) s5).heap r (m r).header (m r).state (m r).owned := by
    change S.At s4.heap r (m r).header (m r).state (m r).owned
    rw [hs4h]; exact slot_at_union hrep1.fleet hrIn
  have hs5h : (RegisterMap.gather (embS S) s5).heap =
      (m r).owned ∪ (dropKeys owned1 (m r).owned.keys ∪ (pktRows ∪ frame)) := by
    change s4.heap = _; rw [hs4h]; exact hsplit
  obtain ⟨tS, ownedS', wClear, runClear, htSh, hdisS, hatS, hpresS, hwClear⟩ :=
    S.clear_runs (RegisterMap.gather (embS S) s5) (m r).owned
      (dropKeys owned1 (m r).owned.keys ∪ (pktRows ∪ frame))
      r (m r).header (m r).state hs5h hdisMR hat5
      (by simp [RegisterMap.gather, s5, Store.put])
  have runClearL := RegisterMap.runs S.clear (embS S) s5.reg runClear
  rw [RegisterMap.store_gather] at runClearL
  let t := RegisterMap.store (embS S) s5.reg tS
  obtain ⟨hatOwn', hdisRest', hdisOwnPF'⟩ := slot_drop_frame hrep1.fleet hrIn hdis1 hdisS (htSh ▸ hatS)
  obtain ⟨hrep', hcred', hnf', hkept'⟩ := hrep1.after_slot (hNew := SecondaryStore.empty hp.toVerticalHeap)
    hhead hdisRest' hatOwn' hpresS
    (by simp [S.empty_spec.1, SecondaryStore.empty])
    (by simp [S.empty_spec.2.1, SecondaryStore.empty, Columns.Dictionary.contents])
    (by simp [S.empty_spec.2.2.1, SecondaryStore.empty])
  let owned' := ownedS' ∪ dropKeys owned1 (m r).owned.keys
  let m' := Function.update m r ⟨(m r).header, S.emptyState, ownedS'⟩
  have hpktDisOwn' : pktRows.Disjoint owned' := fun a h1a h2a =>
    hdisOwnPF' a h2a (Finmap.mem_union.mpr (.inl h1a))
  have hdisOF' : owned'.Disjoint frame := fun a h1a h2a =>
    hdisOwnPF' a h1a (Finmap.mem_union.mpr (.inr h2a))
  have hth : t.heap = pktRows ∪ (owned' ∪ frame) := by
    change tS.heap = _
    rw [htSh, ← Finmap.union_assoc]
    change (owned' ∪ (pktRows ∪ frame)) = pktRows ∪ (owned' ∪ frame)
    apply Finmap.ext_lookup
    intro a
    by_cases h1a : a ∈ pktRows
    · have hno : a ∉ owned' := fun hm => hpktDisOwn' a h1a hm
      rw [Finmap.lookup_union_right hno, Finmap.lookup_union_left h1a, Finmap.lookup_union_left h1a]
    · by_cases h2a : a ∈ owned'
      · rw [Finmap.lookup_union_left h2a, Finmap.lookup_union_right h1a, Finmap.lookup_union_left h2a]
      · rw [Finmap.lookup_union_right h2a, Finmap.lookup_union_right h1a, Finmap.lookup_union_right h1a,
          Finmap.lookup_union_right h2a]
  -- Size and cost accounting
  have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
    change s.heap.keys.card ≤ _
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hrep.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdis a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
  have hpktCard : pktRows.keys.card = db.links.actual.count u := by
    rw [hpktKeys, List.toFinset_card_of_nodup hxsNd, List.length_map, hxsLen]
  have hs2Sz : s2.size = s.size + db.links.actual.count u := by
    change tEnum.heap.keys.card = s.heap.keys.card + _
    rw [htEnumH, ← hheap, Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard, Nat.add_comm]
    rw [Finset.disjoint_left]
    intro a h1a h2a
    rw [hheap, Finmap.keys_union, Finset.mem_union] at h2a
    rcases h2a with h2o | h2f
    · exact hpktDisOwn a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2o)
    · exact hpktDisFrame a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2f)
  have hs4Sz : s4.size = s2.size := by
    change s4.heap.keys.card = s2.heap.keys.card
    rw [hs4h, show s2.heap = owned ∪ (pktRows ∪ frame) from hs3h,
      card_union_disj hdis1, card_union_disj hdisOP, hkeys1]
  have hcapLe : fleetCap resSet m' ≤ fleetCap resSet m := by
    have h1' := fleetCap_update (m := m) hrIn ⟨(m r).header, S.emptyState, ownedS'⟩
    have h0 : S.history S.emptyState = 0 := S.empty_spec.2.2.1
    have hmul : S.spaceC * (1 + 0) ≤ S.spaceC * (1 + S.history (m r).state) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [h0] at h1'; dsimp only [m', r] at h1' hmul ⊢; omega
  have hcredLe : fleetCredit resSet m' ≤ fleetCredit resSet m := by
    have h0 : S.credit S.emptyState = 0 := S.empty_spec.2.2.2
    have hcredR : fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit S.emptyState := hcred'
    omega
  have ht2 : t.reg (hi S 2) = frontW := by
    have h1' : t.reg (hi S 2) = s5.reg (hi S 2) :=
      RegisterMap.outside (embS S) s5.reg tS.reg (fun j => (hi_ne_embS S 2 j).symm)
    rw [h1']
    simp only [s5, Store.put, Function.update_of_ne (hi_ne_embS S 2 ⟨0, by have := S.hregs; omega⟩)]
    refine (hs4keep 2 (by decide) (by decide) (by decide)).trans ?_
    simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 14)),
      Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 4)),
      Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 3))]
  have hwhole := Routine.seq_runs (hi S 15) step1
    (Routine.seq_runs (hi S 15) runEnumL
      (Routine.seq_runs (hi S 15) step3
        (Routine.seq_runs (hi S 15) runLoop
          (Routine.seq_runs (hi S 15) step5 runClearL))))
  have hbookLen : (book u).length = db.links.actual.count u := (hrepBook.size u).symm
  -- Cost bound vs `BucketMemory.clear (costHeap D) (shadowDB db) u`
  have hzC : db.links.actual.count u + (1 + (db.heaps u).epoch.history) + 4 ≤
      (BucketMemory.clear (costHeap D) (shadowDB db) u).time := by
    have hremGe : ∀ (st : Registry.State) (l : List ℕ), l.length + 1 ≤ (BucketMemory.removeLinks st l).time := by
      intro st l
      induction l generalizing st with
      | nil => simp [BucketMemory.removeLinks]
      | cons x xs ih =>
        simp only [BucketMemory.removeLinks, List.length_cons]
        have := ih (Registry.edit .actual st x none).ret; omega
    have hrem := hremGe db.links (Incidence.enumerate db.links.actual u).ret
    rw [hbookEq, hbookLen] at hrem
    have hsp : (costHeap D).space (shadowStore (db.heaps u)).heap = 1 + (db.heaps u).epoch.history := rfl
    simp only [BucketMemory.clear, shadowDB]
    rw [hbookEq, hsp]; omega
  have hslotCard : (m r).owned.keys.card ≤ S.spaceC * (1 + (db.heaps u).epoch.history) := by
    have hhU' : S.history (m r).state = (db.heaps u).epoch.history := hhU
    rw [← hhU']; exact S.live_space (hrep.fleet.slots r hrIn)
  have hwClearBnd : wClear ≤ S.clearC * (S.spaceC + 1) * (1 + (db.heaps u).epoch.history) := by
    have h1' : 1 + (m r).owned.keys.card ≤ (S.spaceC + 1) * (1 + (db.heaps u).epoch.history) := by
      have hpos : 1 ≤ 1 + (db.heaps u).epoch.history := by omega
      nlinarith only [hslotCard, hpos]
    calc wClear ≤ S.clearC * (1 + (m r).owned.keys.card) := hwClear
      _ ≤ S.clearC * ((S.spaceC + 1) * (1 + (db.heaps u).epoch.history)) := Nat.mul_le_mul_left _ h1'
      _ = S.clearC * (S.spaceC + 1) * (1 + (db.heaps u).epoch.history) := by ring
  refine ⟨t, pktRows, owned', m', xs, _,
    hwhole.mono le_rfl (by
      have h1s : s1.size = s.size := rfl
      have h3s : s3.size = s2.size := rfl
      have h5s : s5.size = s4.size := rfl
      have hg1 : (RegisterMap.gather (embReg S) s1).size = s.size := rfl
      have hg5 : (RegisterMap.gather (embS S) s5).size = s4.size := rfl
      omega),
    hth, hpktDisOwn', hpktDisFrame, hdisOF', hpktKeys, hxsNd,
    by simpa [BucketMemory.clear, hbookEq] using horder,
    ht2.symm ▸ hpktCh,
    by simpa [BucketMemory.clear, hbookEq] using hrep',
    hnf'.trans hnf1, hkept1.trans hkept', hcapLe, hcredLe, ?_, ?_⟩
  · have hz1 : 1 + (db.heaps u).epoch.history ≤ (BucketMemory.clear (costHeap D) (shadowDB db) u).time := by omega
    have hz2 : db.links.actual.count u + 1 ≤ (BucketMemory.clear (costHeap D) (shadowDB db) u).time := by omega
    have hm1 : S.clearC * (S.spaceC + 1) * (1 + (db.heaps u).epoch.history) ≤
        S.clearC * (S.spaceC + 1) * (BucketMemory.clear (costHeap D) (shadowDB db) u).time :=
      Nat.mul_le_mul_left _ hz1
    have hm2 : 300 * (db.links.actual.count u + 1) ≤
        300 * (BucketMemory.clear (costHeap D) (shadowDB db) u).time :=
      Nat.mul_le_mul_left _ hz2
    rw [Nat.add_mul]
    rw [hbookLen]
    omega
  · intro k hk
    have h1' : t.reg (hi S k) = s5.reg (hi S k) :=
      RegisterMap.outside (embS S) s5.reg tS.reg (fun j => (hi_ne_embS S k j).symm)
    rw [h1']
    simp only [s5, Store.put, Function.update_of_ne (hi_ne_embS S k ⟨0, by have := S.hregs; omega⟩)]
    have hkVal : k.val = 1 ∨ 5 ≤ k.val ∧ k.val ≤ 13 := hk.imp (congrArg Fin.val) id
    have hk3 : k ≠ 3 := fun eq => by rw [eq] at hkVal; omega
    have hk14 : k ≠ 14 := fun eq => by rw [eq] at hkVal; omega
    have hk15 : k ≠ 15 := fun eq => by rw [eq] at hkVal; omega
    have hk2 : k ≠ 2 := fun eq => by rw [eq] at hkVal; omega
    have hk4 : k ≠ 4 := fun eq => by rw [eq] at hkVal; omega
    refine (hs4keep k hk3 hk14 hk15).trans ?_
    simp [s3, Store.put, Function.update_of_ne (hi_ne hk14), Function.update_of_ne (hi_ne hk4),
      Function.update_of_ne (hi_ne hk3), Function.update_of_ne (hi_ne hk2), hs2hi k]

/-! #### 4f. `polyReplenish`, `polyClean`, and `polyRepair` -/

def repInit (S : PhysSecondary hp X) : Script (R S) 12 :=
  .seq (.atom (.assignment (.clear (hi S 4)))) (setNeNilR S (hi S 2) (hi S 4) (hi S 14))

def repPop (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.read (hi S 2) 0 (hi S 0), .read (hi S 2) 1 (hi S 3)]

def repAfterFree (S : PhysSecondary hp X) : Script (R S) 12 :=
  .seq (.atom (.assignment (.copy (hi S 3) (hi S 2)))) (readOwner12 S .canonical)

def repBody (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((repPop S).code (hi S 15))
    (.seq (hi S 15) (Barrier.freeReg (hi S 2))
      (.seq (hi S 15) ((repAfterFree S).code (hi S 15))
        (.seq (hi S 15) (.branch (.equal (hi S 1) (hi S 4)) (Routine.skip (R S) 12) (polyPlace S))
          ((setNeNilR S (hi S 2) (hi S 4) (hi S 14)).code (hi S 15)))))

/-- Polymorphic 12-field `BucketMemory.replenish`:
consumes and hardware-`.release`s every packet cell in `hi 2` (`pktRows`),
re-placing each line at its canonical owner! Preserves `hi 5 .. hi 13` and `frame`. -/
def polyReplenish (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((repInit S).code (hi S 15))
    (.repeatWhile (.equal (hi S 14) (hi S 4)) (hi S 15) (repBody S))

private theorem repLoop_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame pktRows resSet m db}
    (xs : List Registry.Native.Entry) (is : List ℕ)
    (hheap : s.heap = pktRows ∪ (owned ∪ frame))
    (hpktDisO : pktRows.Disjoint owned) (hpktDisF : pktRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hpktKeys : pktRows.keys = (xs.map Registry.Native.Entry.address).toFinset)
    (hxsNd : (xs.map Registry.Native.Entry.address).Nodup)
    (hrep : BucketRep S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hxs : xs.map Registry.Native.Entry.site = is.map Incidence.Ref.line)
    (hisNd : is.Nodup)
    (hfresh : ∀ i ∈ is, db.links.actual.owner i = none)
    (hlive : ∀ i ∈ is, Incidence.Ref.line i ∈ c.nodes.live)
    (hpktCh : PktChain pktRows c (s.reg (hi S 2)) xs)
    (h4 : s.reg (hi S 4) = .nil)
    (h14 : s.reg (hi S 14) = (if s.reg (hi S 2) = .nil then .scalar 1 else .nil)) :
    let z := BucketMemory.replenish hp.toVerticalHeap point db is
    let zC := BucketMemory.replenish (costHeap D) point (shadowDB db) is
    ∃ t owned' m' work,
      (Routine.repeatWhile (.equal (hi S 14) (hi S 4)) (hi S 15) (repBody S)).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + fleetCap resSet m' + xs.length + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      BucketRep S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      fleetCap resSet m ≤ fleetCap resSet m' ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + (S.rate + 250) * zC.time ∧
      (∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → t.reg (hi S k) = s.reg (hi S k)) := by
  induction xs generalizing s pktRows owned m db is with
  | nil =>
    cases is with
    | cons _ _ => simp at hxs
    | nil =>
      have h2 : s.reg (hi S 2) = .nil := hpktCh
      have hstop : (Comparison.equal (hi S 14) (hi S 4)).target s = some false := by
        simp [Comparison.target, h14, h2, h4]
      have hpktEmpty : pktRows = ∅ := finmap_eq_empty_of_keys (by rw [hpktKeys]; simp)
      have hsz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + 0 + 1 := by
        change s.heap.keys.card ≤ _
        rw [hheap, hpktEmpty, Finmap.empty_union, Finmap.keys_union, Finset.card_union_of_disjoint]
        · have := hrep.owned_card_le; omega
        · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdisOF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
      exact ⟨s, owned, m, 1, (Routine.while_done hstop).mono le_rfl hsz,
        by simpa [hpktEmpty] using hheap, hdisOF, hrep, rfl, NonFleetKept.refl .., le_rfl,
        by simp [BucketMemory.replenish]; omega, fun _ _ => rfl⟩
  | cons x xs' ih =>
    cases is with
    | nil => simp at hxs
    | cons i is' =>
      simp only [List.map_cons, List.cons.injEq] at hxs
      obtain ⟨hxSite, hxs'⟩ := hxs
      obtain ⟨hxNot, hnd'⟩ := List.nodup_cons.mp hxsNd
      obtain ⟨hiNotIs, hisNd'⟩ := List.nodup_cons.mp hisNd
      obtain ⟨h2, ⟨pRow, pRd, p0, p1⟩, hpktTail⟩ := hpktCh
      have hgo : (Comparison.equal (hi S 14) (hi S 4)).target s = some true := by
        simp [Comparison.target, h14, h2, h4]
      have hp0_eq : pRow 0 = .ptr (c.nodes.address (.line i)) := by simpa [hxSite] using p0
      have hxInPkt : x.address ∈ pktRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)
      have hlkP : s.heap.lookup x.address = some pRow := by
        rw [hheap, Finmap.lookup_union_left hxInPkt, pRd]
      -- Step 1: `repPop` (`hi 0 := line i`, `hi 3 := nextPkt`)
      let nxtW := Arena.front (xs'.map Registry.Native.Entry.address) .nil
      let s1 := (s.put (hi S 0) (.ptr (c.nodes.address (.line i)))).put (hi S 3) nxtW
      have hev1 : (repPop S).exec s = some s1 := by
        simp [repPop, ops, Script.exec, Atom.exec, Store.put,
          Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 0)),
          h2, hlkP, hp0_eq, p1, s1, nxtW]
      have step1 := ((repPop S).sound (hi S 15) hev1).1
      have hcost1 : (repPop S).cost ≤ 4 := by simp [repPop, ops, Script.cost]
      -- Step 2: hardware `.release` `hi 2` (`x.address`)!
      have hs1_2 : s1.reg (hi S 2) = .ptr x.address := by
        simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 3)),
          Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 0)), h2]
      have hxLiveS1 : x.address ∈ s1.heap := by
        change x.address ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl hxInPkt)
      have stepFree := Barrier.freeReg_runs s1 (hi S 2) hs1_2 hxLiveS1
      let s2 : Store (R S) 12 := ⟨s1.reg, s1.heap.erase x.address⟩
      let pkt' := pktRows.erase x.address
      have hpktKeys' : pkt'.keys = (xs'.map Registry.Native.Entry.address).toFinset := by
        rw [Finmap.keys_erase, hpktKeys, List.map_cons, List.toFinset_cons, Finset.erase_insert]
        simpa [List.mem_toFinset] using hxNot
      have hpktDisO' : pkt'.Disjoint owned := fun a h1a h2a =>
        hpktDisO a (mem_of_mem_erase h1a) h2a
      have hpktDisF' : pkt'.Disjoint frame := fun a h1a h2a =>
        hpktDisF a (mem_of_mem_erase h1a) h2a
      have hs2h : s2.heap = pkt' ∪ (owned ∪ frame) := by
        change s.heap.erase x.address = _
        rw [hheap]
        apply Finmap.ext_lookup
        intro a
        by_cases ha : a = x.address
        · rcases ha with rfl
          have hnoP : x.address ∉ pkt' := fun h => (Finmap.mem_erase.mp h).1 rfl
          have hnoOF : x.address ∉ owned ∪ frame := by
            intro hm; rw [Finmap.mem_union] at hm
            rcases hm with h1 | h2
            · exact hpktDisO _ hxInPkt h1
            · exact hpktDisF _ hxInPkt h2
          rw [Finmap.lookup_erase, Finmap.lookup_union_right hnoP, Finmap.lookup_eq_none.mpr hnoOF]
        · rw [Finmap.lookup_erase_ne ha]
          by_cases hp : a ∈ pktRows
          · have hp' : a ∈ pkt' := Finmap.mem_erase.mpr ⟨ha, hp⟩
            rw [Finmap.lookup_union_left hp, Finmap.lookup_union_left hp', Finmap.lookup_erase_ne ha]
          · have hp' : a ∉ pkt' := fun h => hp (mem_of_mem_erase h)
            rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right hp']
      have hs2h_own : s2.heap = owned ∪ (pkt' ∪ frame) := by
        rw [hs2h]
        apply Finmap.ext_lookup
        intro a
        by_cases hp : a ∈ pkt'
        · have hno : a ∉ owned := fun h => hpktDisO' a hp h
          rw [Finmap.lookup_union_left hp, Finmap.lookup_union_right hno, Finmap.lookup_union_left hp]
        · by_cases ho : a ∈ owned
          · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_left ho, Finmap.lookup_union_left ho]
          · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right ho, Finmap.lookup_union_right ho,
              Finmap.lookup_union_right hp]
      have hdisOPF' : owned.Disjoint (pkt' ∪ frame) := fun a h1a h2a => by
        rw [Finmap.mem_union] at h2a
        rcases h2a with h2p | h2f
        · exact hpktDisO' a h2p h1a
        · exact hdisOF a h1a h2f
      -- Step 3: `repAfterFree` (`hi 2 := hi 3`, then `readOwner12 .canonical`)
      let s2b := s2.put (hi S 2) nxtW
      have hs2b_0 : s2b.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
        simp [s2b, s2, s1, Store.put, Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 2)),
          Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 3))]
      obtain ⟨s3, hevRead, hs3h, hs3_1, hs3keep⟩ :=
        readOwner12_exec S .canonical s2b hs2h_own hrep.reg (hlive i (.head _)) hs2b_0
      have hev3 : (repAfterFree S).exec s2 = some s3 := by
        have ha : (Atom.assignment (.copy (hi S 3) (hi S 2)) : Atom (R S) 12).exec s2 = some s2b := by
          simp [Atom.exec, Assignment.eval, s2b, s2, s1, Store.put]
        simp only [repAfterFree, Script.exec, ha, Option.bind_some, hevRead]
      have step3 := ((repAfterFree S).sound (hi S 15) hev3).1
      have hcost3 : (repAfterFree S).cost ≤ 12 := by simp [repAfterFree, readOwner12, ops, Script.cost]
      have hs3_4 : s3.reg (hi S 4) = .nil := by
        refine (hs3keep (hi S 4) (hi_ne (by decide)) (hi_ne (by decide)) (hi_ne (by decide))).trans ?_
        simp [s2b, s2, s1, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 2)),
          Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 3)),
          Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 0)), h4]
      have hs3_2 : s3.reg (hi S 2) = nxtW := by
        refine (hs3keep (hi S 2) (hi_ne (by decide)) (hi_ne (by decide)) (hi_ne (by decide))).trans ?_
        exact Function.update_self ..
      have hs3_0 : s3.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
        refine (hs3keep (hi S 0) (hi_ne (by decide)) (hi_ne (by decide)) (hi_ne (by decide))).trans hs2b_0
      have hs3_hi513 : ∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → s3.reg (hi S k) = s.reg (hi S k) := by
        intro k ⟨hlo, hhi⟩
        refine (hs3keep (hi S k) (hi_ne (by intro eq; subst eq; omega)) (hi_ne (by intro eq; subst eq; omega))
          (hi_ne (by intro eq; subst eq; omega))).trans ?_
        simp [s2b, s2, s1, Store.put,
          Function.update_of_ne (hi_ne (show k ≠ 2 by intro eq; subst eq; omega)),
          Function.update_of_ne (hi_ne (show k ≠ 3 by intro eq; subst eq; omega)),
          Function.update_of_ne (hi_ne (show k ≠ 0 by intro eq; subst eq; omega))]
      -- Step 4: branch on `hi 1 = hi 4` (`db.links.canonical.owner i`)
      let db1 := (BucketMemory.place hp.toVerticalHeap point db i (db.links.canonical.owner i)).ret
      let pC := BucketMemory.place (costHeap D) point (shadowDB db) i (db.links.canonical.owner i)
      have hbranch : ∃ s4 owned1 m1 wPlace,
          (Routine.branch (.equal (hi S 1) (hi S 4)) (Routine.skip (R S) 12) (polyPlace S)).Runs s3 s4 wPlace
            ((pkt' ∪ frame).keys.card + nonFleet owned resSet m + fleetCap resSet m1 + 1) ∧
          s4.heap = owned1 ∪ (pkt' ∪ frame) ∧ owned1.Disjoint (pkt' ∪ frame) ∧
          BucketRep S c e page point owned1 resSet m1 db1 ∧
          nonFleet owned1 resSet m1 = nonFleet owned resSet m ∧
          NonFleetKept c resSet m m1 owned owned1 ∧
          fleetCap resSet m ≤ fleetCap resSet m1 ∧
          wPlace + fleetCredit resSet m1 ≤ fleetCredit resSet m + (S.rate + 185) * pC.time ∧
          s4.reg (hi S 2) = nxtW ∧ s4.reg (hi S 4) = .nil ∧
          (∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → s4.reg (hi S k) = s.reg (hi S k)) := by
        cases hcan : db.links.canonical.owner i with
        | none =>
          have hbr : (Comparison.equal (hi S 1) (hi S 4)).target s3 = some true := by
            simp [Comparison.target, hs3_1, Registry.Native.Lane.get, hcan, Registry.Native.page,
              Incidence.Native.ownerWord, hs3_4]
          have hsz3 : s3.size ≤ (pkt' ∪ frame).keys.card + nonFleet owned resSet m + fleetCap resSet m + 1 := by
            change s3.heap.keys.card ≤ _
            rw [hs3h, show s2b.heap = owned ∪ (pkt' ∪ frame) from hs2h_own, Finmap.keys_union, Finset.card_union_of_disjoint]
            · have := hrep.owned_card_le; omega
            · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdisOPF' a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
          have hrun := Routine.branch_runs (Q := polyPlace S) hbr (Routine.skip_runs s3)
          refine ⟨s3, owned, m, 1, hrun.mono le_rfl (by omega), hs3h.trans hs2h_own, hdisOPF',
            by simpa [db1, BucketMemory.place, hcan] using hrep, rfl, NonFleetKept.refl .., le_rfl,
            by simp [pC, BucketMemory.place, shadowDB, hcan]; omega, hs3_2, hs3_4, hs3_hi513⟩
        | some u =>
          have hbr : (Comparison.equal (hi S 1) (hi S 4)).target s3 = some false := by
            simp [Comparison.target, hs3_1, Registry.Native.Lane.get, hcan, Registry.Native.page,
              Incidence.Native.ownerWord, hs3_4]
          have huLive : Incidence.Ref.head u ∈ c.nodes.live := hrep.reg.room .canonical i u hcan
          have hs3_1u : s3.reg (hi S 1) = .ptr (c.nodes.address (.head u)) := by
            simpa [Registry.Native.Lane.get, hcan, Registry.Native.page, Incidence.Native.ownerWord] using hs3_1
          obtain ⟨s4, owned1, m1, wPl, runPl, hs4h, hdis1, hrep1, hnf1, hkept1, hcap1, hcred1, hs4keep⟩ :=
            polyPlace_runs S s3 (hs3h.trans hs2h_own) hdisOPF' hrep hval (hfresh i (.head _))
              (hlive i (.head _)) huLive hs3_0 hs3_1u
          have hrun := Routine.branch_runs (P := Routine.skip (R S) 12) hbr runPl
          have hs3Sz : s3.size ≤ (pkt' ∪ frame).keys.card + nonFleet owned resSet m + fleetCap resSet m1 + 1 := by
            change s3.heap.keys.card ≤ _
            rw [hs3h, show s2b.heap = owned ∪ (pkt' ∪ frame) from hs2h_own, Finmap.keys_union, Finset.card_union_of_disjoint]
            · have := hrep.owned_card_le; omega
            · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdisOPF' a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
          have hposP : 1 ≤ pC.time := by
            simp [pC, BucketMemory.place, shadowDB, hcan]
          refine ⟨s4, owned1, m1, wPl + 1, hrun.mono le_rfl (by omega), hs4h, hdis1,
            by simpa [db1, hcan] using hrep1, hnf1, hkept1, hcap1, ?_,
            (hs4keep 2 (by decide)).trans hs3_2, (hs4keep 4 (by decide)).trans hs3_4,
            fun k hk => (hs4keep k (by omega)).trans (hs3_hi513 k hk)⟩
          have hpEq : pC = BucketMemory.place (costHeap D) point (shadowDB db) i (some u) := by
            simp [pC, hcan]
          rw [hpEq] at hposP ⊢
          nlinarith only [hcred1, hposP]
      obtain ⟨s4, owned1, m1, wPlace, runBr, hs4h, hdis1, hrep1, hnf1, hkept1, hcap1, hcred1, hs4_2, hs4_4, hs4_513⟩ := hbranch
      -- Step 5: refresh loop flag `hi 14`
      let s5 := s4.put (hi S 14) (if nxtW = .nil then .scalar 1 else .nil)
      have hev5 : (setNeNilR S (hi S 2) (hi S 4) (hi S 14)).exec s4 = some s5 := by
        simpa [hs4_2, s5] using setNeNilR_exec S s4 (hi S 2) (hi S 4) (hi S 14) hs4_4
      have step5 := ((setNeNilR S (hi S 2) (hi S 4) (hi S 14)).sound (hi S 15) hev5).1
      have hcost5 : (setNeNilR S (hi S 2) (hi S 4) (hi S 14)).cost ≤ 4 := by simp [setNeNilR, assign, Script.cost]
      have hbody := Routine.seq_runs (hi S 15) step1
        (Routine.seq_runs (hi S 15) stepFree
          (Routine.seq_runs (hi S 15) step3
            (Routine.seq_runs (hi S 15) runBr step5)))
      -- Step 6: inductive call on `xs'`, `is'`
      have hplaceOk := BucketMemory.place_ok hp.toVerticalHeap point db hval i (hfresh i (.head _))
        (db.links.canonical.owner i)
      have hfresh' : ∀ j ∈ is', db1.links.actual.owner j = none := by
        intro j hj
        have hne : j ≠ i := fun eq => hiNotIs (eq ▸ hj)
        change (BucketMemory.place hp.toVerticalHeap point db i _).ret.links.actual.owner j = none
        rw [hplaceOk.2.2.1, Function.update_of_ne hne]
        exact hfresh j (.tail _ hj)
      have hpktDisO1 : pkt'.Disjoint owned1 := fun a h1a h2a => hdis1 a h2a (Finmap.mem_union.mpr (.inl h1a))
      have hdisOF1 : owned1.Disjoint frame := fun a h1a h2a => hdis1 a h1a (Finmap.mem_union.mpr (.inr h2a))
      have hs5h : s5.heap = pkt' ∪ (owned1 ∪ frame) := by
        change s4.heap = _
        rw [hs4h]
        apply Finmap.ext_lookup
        intro a
        by_cases hp : a ∈ pkt'
        · have hno : a ∉ owned1 := fun h => hpktDisO1 a hp h
          rw [Finmap.lookup_union_right hno, Finmap.lookup_union_left hp, Finmap.lookup_union_left hp]
        · by_cases ho : a ∈ owned1
          · rw [Finmap.lookup_union_left ho, Finmap.lookup_union_right hp, Finmap.lookup_union_left ho]
          · rw [Finmap.lookup_union_right ho, Finmap.lookup_union_right hp, Finmap.lookup_union_right hp,
              Finmap.lookup_union_right ho]
      have hs5_2 : s5.reg (hi S 2) = nxtW := by
        simp [s5, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 14)), hs4_2]
      have hs5_4 : s5.reg (hi S 4) = .nil := by
        simp [s5, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14)), hs4_4]
      have hs5_14 : s5.reg (hi S 14) = (if s5.reg (hi S 2) = .nil then .scalar 1 else .nil) := by
        rw [hs5_2]; exact Function.update_self ..
      obtain ⟨t, owned', m', wRest, runRest, hth, hdis', hrep', hnf', hkept', hcap', hcred', htkeep⟩ :=
        ih s5 is' hs5h hpktDisO1 hpktDisF' hdisOF1 hpktKeys' hnd' hrep1 hplaceOk.1 hxs' hisNd' hfresh'
          (fun j hj => hlive j (.tail _ hj)) (hs5_2.symm ▸ pktChain_erase hpktTail hxNot) hs5_4 hs5_14
      have htot := Routine.while_step hgo hbody runRest
      -- Peak and work accounting
      have hpktCard : pktRows.keys.card = (x :: xs').length := by
        rw [hpktKeys, List.toFinset_card_of_nodup hxsNd, List.length_map]
      have hpktCard' : pkt'.keys.card = xs'.length := by
        rw [hpktKeys', List.toFinset_card_of_nodup hnd', List.length_map]
      have hpfCard' : (pkt' ∪ frame).keys.card = frame.keys.card + xs'.length := by
        rw [Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard', Nat.add_comm]
        rw [Finset.disjoint_left]; intro a h1a h2a; exact hpktDisF' a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
      have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + (x :: xs').length := by
        change s.heap.keys.card ≤ _
        rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint, Finmap.keys_union, Finset.card_union_of_disjoint,
          hpktCard]
        · have := hrep.owned_card_le; omega
        · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdisOF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
        · rw [Finset.disjoint_left]; intro a h1a h2a
          rw [Finmap.keys_union, Finset.mem_union] at h2a
          rcases h2a with h2o | h2f
          · exact hpktDisO a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2o)
          · exact hpktDisF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2f)
      have hs2Sz : s2.size ≤ s.size := by
        change (s.heap.erase x.address).keys.card ≤ s.heap.keys.card
        rw [Finmap.keys_erase]; exact Finset.card_erase_le
      have hs4Sz : s4.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m1 + xs'.length := by
        change s4.heap.keys.card ≤ _
        rw [hs4h, Finmap.keys_union, Finset.card_union_of_disjoint, hpfCard']
        · have := hrep1.owned_card_le; omega
        · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdis1 a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
      -- Shadow equivalence: `shadowDB db1 = pC.ret`!
      have hshDb1 : shadowDB db1 = pC.ret := by
        cases hcan : db.links.canonical.owner i with
        | none => simp [db1, pC, BucketMemory.place, shadowDB, hcan]
        | some u =>
          simp only [db1, pC, BucketMemory.place, shadowDB, hcan]
          congr 1; funext v
          by_cases hvu : v = u
          · subst hvu
            simpa using shadowStore_put hp.toVerticalHeap (db.heaps v) (hval.2.1 v).1 (point i)
          · simp [hvu]
      have hzC_eq : (BucketMemory.replenish (costHeap D) point (shadowDB db) (i :: is')).time =
          pC.time + (BucketMemory.replenish (costHeap D) point (shadowDB db1) is').time + 2 := by
        change pC.time + (BucketMemory.replenish (costHeap D) point pC.ret is').time + 2 = _
        rw [hshDb1]
      refine ⟨t, owned', m', _,
        htot.mono le_rfl (by
          have h1s : s1.size = s.size := rfl
          have h3s : s3.size = s2.size := congrArg (fun h : Rows 12 => h.keys.card) hs3h
          have h5s : s5.size = s4.size := rfl
          simp only [List.length_cons] at hsSz ⊢
          omega),
        hth, hdis', hrep', hnf'.trans hnf1, hkept1.trans hkept', hcap1.trans hcap', ?_, ?_⟩
      · rw [hzC_eq]
        have hposP : 1 ≤ pC.time := by
          cases hcan : db.links.canonical.owner i <;> simp [pC, BucketMemory.place, shadowDB, hcan]
        have hstepC : (S.rate + 185) * pC.time + 30 ≤ (S.rate + 250) * pC.time + (S.rate + 250) * 2 := by nlinarith
        rw [Nat.mul_add, Nat.mul_add]
        omega
      · intro k hk
        refine (htkeep k hk).trans ?_
        have hk14 : k ≠ 14 := by intro eq; subst eq; omega
        simp [s5, Store.put, Function.update_of_ne (hi_ne hk14), hs4_513 k hk]

theorem polyReplenish_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame pktRows resSet m db}
    (xs : List Registry.Native.Entry) (is : List ℕ)
    (hheap : s.heap = pktRows ∪ (owned ∪ frame))
    (hpktDisO : pktRows.Disjoint owned) (hpktDisF : pktRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hpktKeys : pktRows.keys = (xs.map Registry.Native.Entry.address).toFinset)
    (hxsNd : (xs.map Registry.Native.Entry.address).Nodup)
    (hrep : BucketRep S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hxs : xs.map Registry.Native.Entry.site = is.map Incidence.Ref.line)
    (hisNd : is.Nodup)
    (hfresh : ∀ i ∈ is, db.links.actual.owner i = none)
    (hlive : ∀ i ∈ is, Incidence.Ref.line i ∈ c.nodes.live)
    (hpktCh : PktChain pktRows c (s.reg (hi S 2)) xs) :
    let z := BucketMemory.replenish hp.toVerticalHeap point db is
    let zC := BucketMemory.replenish (costHeap D) point (shadowDB db) is
    ∃ t owned' m' work,
      (polyReplenish S).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + fleetCap resSet m' + xs.length + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      BucketRep S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      fleetCap resSet m ≤ fleetCap resSet m' ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + (S.rate + 260) * zC.time ∧
      (∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → t.reg (hi S k) = s.reg (hi S k)) := by
  let s1 := (s.put (hi S 4) .nil).put (hi S 14) (if s.reg (hi S 2) = .nil then .scalar 1 else .nil)
  have hev1 : (repInit S).exec s = some s1 := by
    have h4 : (s.put (hi S 4) .nil).reg (hi S 4) = .nil := Function.update_self ..
    have h2 : (s.put (hi S 4) .nil).reg (hi S 2) = s.reg (hi S 2) :=
      Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 4)) ..
    simp only [repInit, Script.exec, Atom.exec, Assignment.eval, Option.bind_some,
      setNeNilR_exec S (s.put (hi S 4) .nil) (hi S 2) (hi S 4) (hi S 14) h4, h2, s1]
  have step1 := ((repInit S).sound (hi S 15) hev1).1
  have hcost1 : (repInit S).cost ≤ 6 := by simp [repInit, setNeNilR, assign, Script.cost]
  have hs1_2 : s1.reg (hi S 2) = s.reg (hi S 2) := by
    simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 14)),
      Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 4))]
  have hs1_4 : s1.reg (hi S 4) = .nil := by
    simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14))]
  have hs1_14 : s1.reg (hi S 14) = (if s1.reg (hi S 2) = .nil then .scalar 1 else .nil) := by
    rw [hs1_2]; exact Function.update_self ..
  obtain ⟨t, owned', m', wLoop, runLoop, hth, hdis', hrep', hnf', hkept', hcap', hcred', htkeep⟩ :=
    repLoop_runs S s1 xs is hheap hpktDisO hpktDisF hdisOF hpktKeys hxsNd hrep hval hxs hisNd hfresh
      hlive (hs1_2.symm ▸ hpktCh) hs1_4 hs1_14
  have hwhole := Routine.seq_runs (hi S 15) step1 runLoop
  have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m' + xs.length + 1 := by
    change s.heap.keys.card ≤ _
    have hpktCard : pktRows.keys.card = xs.length := by
      rw [hpktKeys, List.toFinset_card_of_nodup hxsNd, List.length_map]
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint, Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard]
    · have := hrep.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdisOF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
    · rw [Finset.disjoint_left]; intro a h1a h2a
      rw [Finmap.keys_union, Finset.mem_union] at h2a
      rcases h2a with h2o | h2f
      · exact hpktDisO a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2o)
      · exact hpktDisF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2f)
  have hposC : 1 ≤ (BucketMemory.replenish (costHeap D) point (shadowDB db) is).time := by
    cases is <;> simp [BucketMemory.replenish]
  refine ⟨t, owned', m', _, hwhole.mono le_rfl (by omega), hth, hdis', hrep', hnf', hkept', hcap', ?_, ?_⟩
  · have h10 : 10 ≤ 10 * (BucketMemory.replenish (costHeap D) point (shadowDB db) is).time := by omega
    nlinarith only [hcred', hcost1, h10]
  · intro k hk
    refine (htkeep k hk).trans ?_
    simp [s1, Store.put, Function.update_of_ne (hi_ne (show k ≠ 14 by intro eq; subst eq; omega)),
      Function.update_of_ne (hi_ne (show k ≠ 4 by intro eq; subst eq; omega))]

/-- Polymorphic 12-field `BucketMemory.clean`: `polyClear` followed by `polyReplenish`.
Input: `hi 1 = ptr (head u)`. Preserves `hi 5 .. hi 13` and `frame`. -/
def polyClean (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) (polyClear S) (polyReplenish S)

theorem polyClean_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db u}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : BucketRep S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hhead : Incidence.Ref.head u ∈ c.nodes.live)
    (h1 : s.reg (hi S 1) = .ptr (c.nodes.address (.head u))) :
    let z := BucketMemory.clean hp.toVerticalHeap point db u
    let zC := BucketMemory.clean (costHeap D) point (shadowDB db) u
    ∃ t owned' m' work,
      (polyClean S).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + max (fleetCap resSet m) (fleetCap resSet m') +
          db.links.actual.count u + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      BucketRep S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + polyRate S * zC.time ∧
      (∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → t.reg (hi S k) = s.reg (hi S k)) := by
  obtain ⟨s1, pktRows, owned1, m1, xs, wClr, runClr, hs1h, hpktDisO1, hpktDisF, hdisOF1,
      hpktKeys, hxsNd, horder, hpktCh, hrep1, hnf1, hkept1, hcap1, hcred1, hwClr, hs1keep⟩ :=
    polyClear_runs S s hheap hdis hrep hval hhead h1
  have hclrOk := BucketMemory.clear_ok hp.toVerticalHeap point db hval u
  let old := BucketMemory.clear hp.toVerticalHeap db u
  have hfresh : ∀ i ∈ old.ret.2, old.ret.1.links.actual.owner i = none := by
    intro i hi
    have := hclrOk.2.2.2.2.2.1 i
    rw [this, ite_eq_left ((hclrOk.2.2.2.2.1 i).mp hi)]
  have hlive : ∀ i ∈ old.ret.2, Incidence.Ref.line i ∈ c.nodes.live := by
    intro i hi
    obtain ⟨b, rb, sb⟩ := hrep.reg.books .actual
    exact (sb u i ((rb.owns i u).mp ((hclrOk.2.2.2.2.1 i).mp hi))).2
  obtain ⟨t, owned', m', wRep, runRep, hth, hdis', hrep', hnf', hkept', hcap', hcred', htkeep⟩ :=
    polyReplenish_runs S s1 xs old.ret.2 hs1h hpktDisO1 hpktDisF hdisOF1 hpktKeys hxsNd
      hrep1 hclrOk.1 horder hclrOk.2.2.1 hfresh hlive hpktCh
  have hxsLen : xs.length = db.links.actual.count u := by
    have h1' := congrArg List.length horder
    simp only [List.length_map] at h1'
    exact h1'.trans hclrOk.2.2.2.1
  have hshOld : shadowDB old.ret.1 = (BucketMemory.clear (costHeap D) (shadowDB db) u).ret.1 := by
    simp only [old, BucketMemory.clear, shadowDB]
    congr 1; funext v
    by_cases hvu : v = u
    · subst hvu; simpa using shadowStore_empty hp.toVerticalHeap
    · simp [hvu]
  have hold2Eq : old.ret.2 = (BucketMemory.clear (costHeap D) (shadowDB db) u).ret.2 := rfl
  have hzC_eq : (BucketMemory.clean (costHeap D) point (shadowDB db) u).time =
      (BucketMemory.clear (costHeap D) (shadowDB db) u).time +
      (BucketMemory.replenish (costHeap D) point (shadowDB old.ret.1) old.ret.2).time + 1 := by
    simp only [BucketMemory.clean, hshOld, hold2Eq]
  have hwhole := Routine.seq_runs (hi S 15) runClr runRep
  refine ⟨t, owned', m', _,
    hwhole.mono le_rfl (by rw [hnf1, hxsLen]; omega),
    hth, hdis', hrep', hnf'.trans hnf1, hkept1.trans hkept', ?_,
    fun k hk => (htkeep k hk).trans (hs1keep k (.inr hk))⟩
  rw [hzC_eq]
  have hR1 : S.clearC * (S.spaceC + 1) + 300 ≤ polyRate S := by dsimp [polyRate]; omega
  have hR2 : S.rate + 260 ≤ polyRate S := by dsimp [polyRate]; omega
  have hR3 : 1 ≤ polyRate S := by dsimp [polyRate]; omega
  have hm1 := Nat.mul_le_mul_right (BucketMemory.clear (costHeap D) (shadowDB db) u).time hR1
  have hm2 := Nat.mul_le_mul_right (BucketMemory.replenish (costHeap D) point (shadowDB old.ret.1) old.ret.2).time hR2
  rw [Nat.mul_add, Nat.mul_add]
  dsimp only [old] at hcred' hm2 ⊢
  omega

/-- Polymorphic 12-field `BucketMemory.repair`:
tests `dirty u` on `hi 1 = ptr (head u)`; if dirty runs `polyClean`, else `.skip`.
Preserves `hi 5 .. hi 13` and `frame`. -/
def polyRepair (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((readDirty12 S).code (hi S 15))
    (.branch (.less (hi S 15) (hi S 14)) (polyClean S) (Routine.skip (R S) 12))

theorem polyRepair_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db u}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : BucketRep S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hhead : Incidence.Ref.head u ∈ c.nodes.live)
    (h1 : s.reg (hi S 1) = .ptr (c.nodes.address (.head u))) :
    let z := BucketMemory.repair hp.toVerticalHeap point db u
    let zC := BucketMemory.repair (costHeap D) point (shadowDB db) u
    ∃ t owned' m' work,
      (polyRepair S).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + max (fleetCap resSet m) (fleetCap resSet m') +
          db.links.actual.count u + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      BucketRep S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + polyRate S * zC.time ∧
      (∀ k : Fin 16, 5 ≤ k.val ∧ k.val ≤ 13 → t.reg (hi S k) = s.reg (hi S k)) := by
  obtain ⟨s1, hev1, hs1h, hcmp, hs1keep⟩ := readDirty12_exec S s hheap hrep.reg hhead h1
  have step1 := ((readDirty12 S).sound (hi S 15) hev1).1
  have hcost1 : (readDirty12 S).cost ≤ 12 := by simp [readDirty12, ops, Script.cost]
  have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
    change s.heap.keys.card ≤ _
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hrep.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdis a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
  have hs1Sz : s1.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs1h
  by_cases hdirty : db.links.dirty u
  · have hbr : (Comparison.less (hi S 15) (hi S 14)).target s1 = some true := by
      simpa [hdirty] using hcmp
    have hs1_1 : s1.reg (hi S 1) = .ptr (c.nodes.address (.head u)) :=
      (hs1keep (hi S 1) (hi_ne (by decide)) (hi_ne (by decide))).trans h1
    obtain ⟨t, owned', m', wCln, runCln, hth, hdis', hrep', hnf', hkept', hcred', htkeep⟩ :=
      polyClean_runs S s1 (hs1h.trans hheap) hdis hrep hval hhead hs1_1
    have hwhole := Routine.seq_runs (hi S 15) step1 (Routine.branch_runs (Q := Routine.skip (R S) 12) hbr runCln)
    have hzC : (BucketMemory.repair (costHeap D) point (shadowDB db) u).time =
        (BucketMemory.clean (costHeap D) point (shadowDB db) u).time + 3 := by
      simp [BucketMemory.repair, shadowDB, hdirty]
    refine ⟨t, owned', m', _, hwhole.mono le_rfl (by omega), hth, hdis',
      by simpa [BucketMemory.repair, hdirty] using hrep', hnf', hkept', ?_, ?_⟩
    · rw [hzC, Nat.mul_add]
      have h1000 : 1000 ≤ polyRate S := by dsimp [polyRate]; omega
      omega
    · intro k hk
      refine (htkeep k hk).trans ?_
      exact hs1keep (hi S k) (hi_ne (by intro eq; subst eq; omega)) (hi_ne (by intro eq; subst eq; omega))
  · have hbr : (Comparison.less (hi S 15) (hi S 14)).target s1 = some false := by
      simpa [hdirty] using hcmp
    have hwhole := Routine.seq_runs (hi S 15) step1 (Routine.branch_runs (P := polyClean S) hbr (Routine.skip_runs s1))
    have hzC : (BucketMemory.repair (costHeap D) point (shadowDB db) u).time = 3 := by
      simp [BucketMemory.repair, shadowDB, hdirty]
    refine ⟨s1, owned, m, _, hwhole.mono le_rfl (by omega), hs1h.trans hheap, hdis,
      by simpa [BucketMemory.repair, hdirty] using hrep, rfl, NonFleetKept.refl .., ?_, ?_⟩
    · rw [hzC]; have h1000 : 1000 ≤ polyRate S := by dsimp [polyRate]; omega
      omega
    · intro k hk
      exact hs1keep (hi S k) (hi_ne (by intro eq; subst eq; omega)) (hi_ne (by intro eq; subst eq; omega))

/-! #### 4g. `polyErase`: exact polymorphic `BucketMemory.erase` with half-density sorted rebuild -/

def eraseEnter (S : PhysSecondary hp X) : Script (R S) 12 :=
  .seq (readOwner12 S .actual) (.atom (.assignment (.clear (hi S 4))))

def eraseUnlinkPrep (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.assignment (.copy (hi S 0) (hi S 5)),
       .assignment (.copy (hi S 1) (hi S 6)),
       .assignment (.copy (hi S 5) (embReg S 0)),
       .assignment (.clear (embReg S 1))]

def eraseDensityCheck (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.read (hi S 6) 3 (hi S 7),
       .read (hi S 7) 1 (hi S 13),
       .read (hi S 13) 4 (hi S 13),
       .read (hi S 6) 0 (hi S 14),
       .read (hi S 14) 2 (hi S 14),
       .assignment (.arithmetic .add (hi S 14) (hi S 14) (hi S 14))]

def eraseDirectPrep (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.assignment (.copy (hi S 7) (embS S ⟨0, by have := S.hregs; omega⟩)),
       .read (hi S 5) 4 (embS S ⟨1, by have := S.hregs; omega⟩),
       .read (hi S 5) 5 (embS S ⟨2, by have := S.hregs; omega⟩)]

def eraseDirect (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((eraseDirectPrep S).code (hi S 15))
    (RegisterMap.program S.delete (embS S))

def eraseEnumPrep (S : PhysSecondary hp X) : Script (R S) 12 :=
  assign (.copy (hi S 6) (embReg S 0))

def eraseSortPrep (S : PhysSecondary hp X) : Script (R S) 12 :=
  assign (.copy (embReg S 4) (embSort S 0))

def eraseClearPrep (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.assignment (.copy (embSort S 0) (hi S 2)),
       .assignment (.copy (hi S 7) (embS S ⟨0, by have := S.hregs; omega⟩))]

def loadInit (S : PhysSecondary hp X) : Script (R S) 12 :=
  setNeNilR S (hi S 2) (hi S 4) (hi S 14)

def loadStepPrep (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.read (hi S 2) 0 (hi S 0), .read (hi S 2) 1 (hi S 3)]

def loadStepInsertPrep (S : PhysSecondary hp X) : Script (R S) 12 :=
  ops [.assignment (.copy (hi S 3) (hi S 2)),
       .assignment (.copy (hi S 7) (embS S ⟨0, by have := S.hregs; omega⟩)),
       .read (hi S 0) 4 (embS S ⟨1, by have := S.hregs; omega⟩),
       .read (hi S 0) 5 (embS S ⟨2, by have := S.hregs; omega⟩)]

def loadStepBody (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((loadStepPrep S).code (hi S 15))
    (.seq (hi S 15) (Barrier.freeReg (hi S 2))
      (.seq (hi S 15) ((loadStepInsertPrep S).code (hi S 15))
        (.seq (hi S 15) (RegisterMap.program S.insert (embS S))
          ((setNeNilR S (hi S 2) (hi S 4) (hi S 14)).code (hi S 15)))))

def eraseRebuild (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((eraseEnumPrep S).code (hi S 15))
    (.seq (hi S 15) (RegisterMap.program (regEnum12 .actual) (embReg S))
      (.seq (hi S 15) ((eraseSortPrep S).code (hi S 15))
        (.seq (hi S 15) (RegisterMap.program mergeSort12 (embSort S))
          (.seq (hi S 15) ((eraseClearPrep S).code (hi S 15))
            (.seq (hi S 15) (RegisterMap.program S.clear (embS S))
              (.seq (hi S 15) ((loadInit S).code (hi S 15))
                (.repeatWhile (.equal (hi S 14) (hi S 4)) (hi S 15) (loadStepBody S))))))))

def eraseLiveBody (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((eraseUnlinkPrep S).code (hi S 15))
    (.seq (hi S 15) (RegisterMap.program (regEdit12 .actual) (embReg S))
      (.seq (hi S 15) ((eraseDensityCheck S).code (hi S 15))
        (.branch (.less (hi S 13) (hi S 14)) (eraseDirect S) (eraseRebuild S))))

/-- Polymorphic 12-field `BucketMemory.erase`:
Input: `hi 0 = ptr (line i)`. Preserves `hi 8 .. hi 12` and `frame`.
Executes `S.delete` when `¬ rebuildDue`, and executes `regEnum12 .actual` → `mergeSort12`
→ `S.clear` → sorted `S.insert` + hardware `.release` loop when `rebuildDue`! -/
def polyErase (S : PhysSecondary hp X) : Routine (R S) 12 :=
  .seq (hi S 15) ((eraseEnter S).code (hi S 15))
    (.branch (.equal (hi S 1) (hi S 4)) (Routine.skip (R S) 12) (eraseLiveBody S))

/-- Self-contained sorted packet-chain predicate purely on `pktRows` for the `rebuildDue` load loop. -/
def SortedChain (pktRows : Rows 12) (desc : ℕ → ℕ) : Word → List ℕ → Prop
  | w, [] => w = .nil
  | w, a :: as =>
      w = .ptr a ∧
      (∃ row, pktRows.lookup a = some row ∧ row 0 = .ptr (desc a) ∧ row 1 = Arena.front as .nil) ∧
      SortedChain pktRows desc (Arena.front as .nil) as

private theorem sortedChain_erase {pktRows : Rows 12} {desc : ℕ → ℕ} {a : ℕ} {w : Word} {as : List ℕ}
    (hch : SortedChain pktRows desc w as) (hnot : a ∉ as) :
    SortedChain (pktRows.erase a) desc w as := by
  induction as generalizing w with
  | nil => exact hch
  | cons b bs ih =>
    obtain ⟨hw, ⟨row, rd, r0, r1⟩, tail⟩ := hch
    have hne : b ≠ a := fun eq => hnot (eq ▸ .head _)
    have hnot' : a ∉ bs := fun hm => hnot (.tail _ hm)
    exact ⟨hw, ⟨row, (Finmap.lookup_erase_ne hne).trans rd, r0, r1⟩, ih tail hnot'⟩

private theorem sortedChain_of_listAt {pktRows rest : Rows 12} {desc : ℕ → ℕ} {pt : ℕ → Point}
    {w : Word} {as : List ℕ}
    (hpktSub : ∀ a ∈ as, a ∈ pktRows)
    (hl : ListAt (pktRows ∪ rest) desc pt w as) :
    SortedChain pktRows desc w as := by
  induction as generalizing w with
  | nil => exact hl
  | cons a as' ih =>
    obtain ⟨hw, ⟨⟨row, rd, r0, r1⟩, _⟩, tail⟩ := hl
    rw [Finmap.lookup_union_left (hpktSub a (.head _))] at rd
    exact ⟨hw, ⟨row, rd, r0, r1⟩, ih (fun b hb => hpktSub b (.tail _ hb)) tail⟩

/-- Load loop for the `rebuildDue` branch of `polyErase`: pops and hardware-`.release`s each
sorted packet cell, inserting its point into resident `r` (`a`) via `S.insert` over a completely
static outer heap `rest ∪ frame`! -/
private theorem loadLoop_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {r a : ℕ} {slotOwned rest frame pktRows : Rows 12} {st : S.State}
    (desc : ℕ → ℕ) (pt : ℕ → Point) (as : List ℕ)
    (hheap : s.heap = pktRows ∪ (slotOwned ∪ (rest ∪ frame)))
    (hpktDisS : pktRows.Disjoint slotOwned) (hpktDisR : pktRows.Disjoint rest) (hpktDisF : pktRows.Disjoint frame)
    (hslotDisR : slotOwned.Disjoint rest) (hslotDisF : slotOwned.Disjoint frame) (_hrestDisF : rest.Disjoint frame)
    (hpktKeys : pktRows.keys = as.toFinset)
    (hasNd : as.Nodup)
    (hat : S.At (slotOwned ∪ rest) r a st slotOwned)
    (hdescPt : ∀ x ∈ as, ∃ dRow, rest.lookup (desc x) = some dRow ∧
      dRow 4 = .scalar (pt x).1 ∧ dRow 5 = .scalar (pt x).2)
    (hptNd : (as.map pt).Nodup)
    (hptFresh : ∀ x ∈ as, pt x ∉ S.points st)
    (hch : SortedChain pktRows desc (s.reg (hi S 2)) as)
    (h4 : s.reg (hi S 4) = .nil)
    (h7 : s.reg (hi S 7) = .ptr r)
    (h14 : s.reg (hi S 14) = (if s.reg (hi S 2) = .nil then .scalar 1 else .nil)) :
    let loadV := SecondaryStore.load hp.toVerticalHeap (S.model st) (as.map pt)
    let loadC := SecondaryStore.load (costHeap D) (S.points st, S.history st) (as.map pt)
    ∃ t slotOwned' st' work,
      (Routine.repeatWhile (.equal (hi S 14) (hi S 4)) (hi S 15) (loadStepBody S)).Runs s t work
        ((rest ∪ frame).keys.card + S.spaceC * (1 + S.history st + as.length) + as.length + 1) ∧
      t.heap = slotOwned' ∪ (rest ∪ frame) ∧
      slotOwned'.Disjoint rest ∧ slotOwned'.Disjoint frame ∧
      S.At (slotOwned' ∪ rest) r a st' slotOwned' ∧
      (∀ oldA newA, slotOwned.lookup a = some oldA → slotOwned'.lookup a = some newA →
        newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11) ∧
      S.model st' = loadV.ret ∧
      S.points st' = S.points st ∪ (as.map pt).toFinset ∧
      S.history st' = S.history st + as.length ∧
      work + S.credit st' ≤ S.credit st + (S.rate + 25) * loadC.time ∧
      (∀ k : Fin 16, 8 ≤ k.val ∧ k.val ≤ 12 → t.reg (hi S k) = s.reg (hi S k)) := by
  induction as generalizing s pktRows slotOwned st with
  | nil =>
    have h2 : s.reg (hi S 2) = .nil := hch
    have hstop : (Comparison.equal (hi S 14) (hi S 4)).target s = some false := by
      simp [Comparison.target, h14, h2, h4]
    have hpktEmpty : pktRows = ∅ := finmap_eq_empty_of_keys (by rw [hpktKeys]; simp)
    have hliveS := S.live_space hat
    have hdisSRF : slotOwned.Disjoint (rest ∪ frame) := fun x h1 h2 => by
      rw [Finmap.mem_union] at h2; rcases h2 with h2r | h2f
      · exact hslotDisR x h1 h2r
      · exact hslotDisF x h1 h2f
    have hsSz : s.size ≤ (rest ∪ frame).keys.card + S.spaceC * (1 + S.history st + 0) + 0 + 1 := by
      change s.heap.keys.card ≤ _
      rw [hheap, hpktEmpty, Finmap.empty_union, Finmap.keys_union, Finset.card_union_of_disjoint]
      · simp only [Nat.add_zero]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2; exact hdisSRF x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)
    refine ⟨s, slotOwned, st, 1,
      (Routine.while_done hstop).mono le_rfl hsSz,
      by simpa [hpktEmpty] using hheap, hslotDisR, hslotDisF, hat,
      fun oldA newA r1 r2 => by obtain rfl := Option.some.inj (r1.symm.trans r2); exact ⟨rfl, rfl, rfl, rfl⟩,
      rfl, by simp, by simp, by simp [SecondaryStore.load]; omega, fun _ _ => rfl⟩
  | cons x xs' ih =>
    obtain ⟨hxNot, hasNd'⟩ := List.nodup_cons.mp hasNd
    obtain ⟨hptNot, hptNd'⟩ := List.nodup_cons.mp (List.map_cons ▸ hptNd)
    obtain ⟨h2, ⟨pRow, pRd, p0, p1⟩, hchTail⟩ := hch
    have hgo : (Comparison.equal (hi S 14) (hi S 4)).target s = some true := by
      simp [Comparison.target, h14, h2, h4]
    have hxInPkt : x ∈ pktRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)
    have hlkP : s.heap.lookup x = some pRow := by rw [hheap, Finmap.lookup_union_left hxInPkt, pRd]
    -- Step 1: `loadStepPrep` (`hi 0 := desc x`, `hi 3 := next`)
    let nxtW := Arena.front xs' .nil
    let s1 := (s.put (hi S 0) (.ptr (desc x))).put (hi S 3) nxtW
    have hev1 : (loadStepPrep S).exec s = some s1 := by
      simp [loadStepPrep, ops, Script.exec, Atom.exec, Store.put,
        Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 0)),
        h2, hlkP, p0, p1, s1, nxtW]
    have step1 := ((loadStepPrep S).sound (hi S 15) hev1).1
    have hcost1 : (loadStepPrep S).cost ≤ 4 := by simp [loadStepPrep, ops, Script.cost]
    -- Step 2: hardware `.release` `hi 2` (`x`)!
    have hs1_2 : s1.reg (hi S 2) = .ptr x := by
      simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 3)),
        Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 0)), h2]
    have hxLiveS1 : x ∈ s1.heap := by change x ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl hxInPkt)
    have stepFree := Barrier.freeReg_runs s1 (hi S 2) hs1_2 hxLiveS1
    let s2 : Store (R S) 12 := ⟨s1.reg, s1.heap.erase x⟩
    let pkt' := pktRows.erase x
    have hpktKeys' : pkt'.keys = xs'.toFinset := by
      rw [Finmap.keys_erase, hpktKeys, List.toFinset_cons, Finset.erase_insert]
      simpa [List.mem_toFinset] using hxNot
    have hpktDisS' : pkt'.Disjoint slotOwned := fun y h1y h2y => hpktDisS y (mem_of_mem_erase h1y) h2y
    have hpktDisR' : pkt'.Disjoint rest := fun y h1y h2y => hpktDisR y (mem_of_mem_erase h1y) h2y
    have hpktDisF' : pkt'.Disjoint frame := fun y h1y h2y => hpktDisF y (mem_of_mem_erase h1y) h2y
    have hdisS_PRF : slotOwned.Disjoint (pkt' ∪ (rest ∪ frame)) := fun y h1y h2y => by
      rw [Finmap.mem_union, Finmap.mem_union] at h2y
      rcases h2y with hp | hr | hf
      · exact hpktDisS' y hp h1y
      · exact hslotDisR y h1y hr
      · exact hslotDisF y h1y hf
    have hs2h_slot : s2.heap = slotOwned ∪ (pkt' ∪ (rest ∪ frame)) := by
      change s.heap.erase x = _
      rw [hheap]
      apply Finmap.ext_lookup
      intro y
      by_cases hyx : y = x
      · rcases hyx with rfl
        have hnoP : y ∉ pkt' := fun h => (Finmap.mem_erase.mp h).1 rfl
        have hnoS : y ∉ slotOwned := fun h => hpktDisS y hxInPkt h
        have hnoR : y ∉ rest := fun h => hpktDisR y hxInPkt h
        have hnoF : y ∉ frame := fun h => hpktDisF y hxInPkt h
        rw [Finmap.lookup_erase, Finmap.lookup_union_right hnoS, Finmap.lookup_union_right hnoP,
          Finmap.lookup_union_right hnoR, Finmap.lookup_eq_none.mpr hnoF]
      · rw [Finmap.lookup_erase_ne hyx]
        by_cases hp : y ∈ pktRows
        · have hp' : y ∈ pkt' := Finmap.mem_erase.mpr ⟨hyx, hp⟩
          have hnoS : y ∉ slotOwned := fun h => hpktDisS y hp h
          rw [Finmap.lookup_union_left hp, Finmap.lookup_union_right hnoS, Finmap.lookup_union_left hp',
            Finmap.lookup_erase_ne hyx]
        · have hp' : y ∉ pkt' := fun h => hp (mem_of_mem_erase h)
          rw [Finmap.lookup_union_right hp]
          by_cases hs : y ∈ slotOwned
          · rw [Finmap.lookup_union_left hs, Finmap.lookup_union_left hs]
          · rw [Finmap.lookup_union_right hs, Finmap.lookup_union_right hs, Finmap.lookup_union_right hp']
    -- Step 3: `loadStepInsertPrep`
    obtain ⟨dRow, dRd, d4, d5⟩ := hdescPt x (.head _)
    have hdInR : desc x ∈ rest := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some dRd)
    have hdNotS : desc x ∉ slotOwned := fun h => hslotDisR _ h hdInR
    have hdNotP' : desc x ∉ pkt' := fun h => hpktDisR' _ h hdInR
    have hlkD : s2.heap.lookup (desc x) = some dRow := by
      rw [hs2h_slot, Finmap.lookup_union_right hdNotS, Finmap.lookup_union_right hdNotP',
        Finmap.lookup_union_left hdInR, dRd]
    let s3 := (((s2.put (hi S 2) nxtW).put (embS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)).put
      (embS S ⟨1, by have := S.hregs; omega⟩) (.scalar (pt x).1)).put
      (embS S ⟨2, by have := S.hregs; omega⟩) (.scalar (pt x).2)
    have hs2_3 : s2.reg (hi S 3) = nxtW := Function.update_self ..
    have hs2_7 : s2.reg (hi S 7) = .ptr r := by
      simp [s2, s1, Store.put, Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 3)),
        Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 0)), h7]
    have hs2_0 : s2.reg (hi S 0) = .ptr (desc x) := by
      simp [s2, s1, Store.put, Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 3))]
    have hev3 : (loadStepInsertPrep S).exec s2 = some s3 := by
      simp [loadStepInsertPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 2)),
        Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 2)),
        Function.update_of_ne (hi_ne_embS S 0 ⟨0, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 0 ⟨1, by have := S.hregs; omega⟩),
        hs2_3, hs2_7, hs2_0, hlkD, d4, d5, s3]
    have step3 := ((loadStepInsertPrep S).sound (hi S 15) hev3).1
    have hcost3 : (loadStepInsertPrep S).cost ≤ 8 := by simp [loadStepInsertPrep, ops, Script.cost]
    -- Step 4: `S.insert` on `r`
    obtain ⟨_, hrNotSlot, ⟨rRow, rRd, r1, r2⟩, _⟩ := S.header_mem hat
    have hrInR : r ∈ rest := by
      rw [Finmap.lookup_union_right (fun h => hrNotSlot (Finmap.mem_keys.mpr h))] at rRd
      exact Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd)
    have hrRdRest : rest.lookup r = some rRow := by
      rwa [Finmap.lookup_union_right (fun h => hrNotSlot (Finmap.mem_keys.mpr h))] at rRd
    have hrNotP' : r ∉ pkt' := fun h => hpktDisR' r h hrInR
    have hrLkS2 : s2.heap.lookup r = some rRow := by
      rw [hs2h_slot, Finmap.lookup_union_right (fun h => hrNotSlot (Finmap.mem_keys.mpr h)),
        Finmap.lookup_union_right hrNotP', Finmap.lookup_union_left hrInR, hrRdRest]
    have hat3 : S.At (RegisterMap.gather (embS S) s3).heap r a st slotOwned :=
      S.at_congr hat ⟨rRow, hrLkS2, r1, r2⟩ (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
    have hne01 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨1, by have := S.hregs; omega⟩ := by
      intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
    have hne02 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
      intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
    have hne12 : embS S ⟨1, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
      intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
    obtain ⟨tS, slotOwned1, st1, wIns, runIns, htSh, hdisS1, hatS1, hmod1, hpts1, hhist1, hpres1, hwIns⟩ :=
      S.insert_runs (RegisterMap.gather (embS S) s3) slotOwned (pkt' ∪ (rest ∪ frame))
        r a st (pt x) hs2h_slot hdisS_PRF hat3 (hptFresh x (.head _))
        (by simp [RegisterMap.gather, s3, Store.put, hne02, hne01])
        (by simp [RegisterMap.gather, s3, Store.put, hne12])
        (by simp [RegisterMap.gather, s3, Store.put])
    have runInsL := RegisterMap.runs S.insert (embS S) s3.reg runIns
    rw [RegisterMap.store_gather] at runInsL
    let s4 := RegisterMap.store (embS S) s3.reg tS
    have hpktDisS1 : pkt'.Disjoint slotOwned1 := fun y h1y h2y =>
      hdisS1 y h2y (Finmap.mem_union.mpr (.inl h1y))
    have hslotDisR1 : slotOwned1.Disjoint rest := fun y h1y h2y =>
      hdisS1 y h1y (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h2y))))
    have hslotDisF1 : slotOwned1.Disjoint frame := fun y h1y h2y =>
      hdisS1 y h1y (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2y))))
    have hrNotSlot1 : r ∉ slotOwned1 := fun h => hslotDisR1 r h hrInR
    have hat1 : S.At (slotOwned1 ∪ rest) r a st1 slotOwned1 :=
      S.at_congr hatS1 ⟨rRow, by rw [Finmap.lookup_union_right hrNotSlot1, hrRdRest], r1, r2⟩
        (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
    -- Step 5: refresh loop flag `hi 14`
    have hs4hi : ∀ k : Fin 16, s4.reg (hi S k) = s3.reg (hi S k) := fun k =>
      RegisterMap.outside (embS S) s3.reg tS.reg (fun j => (hi_ne_embS S k j).symm)
    have hs4_2 : s4.reg (hi S 2) = nxtW := by
      rw [hs4hi 2]; simp [s3, Store.put,
        Function.update_of_ne (hi_ne_embS S 2 ⟨2, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 2 ⟨1, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 2 ⟨0, by have := S.hregs; omega⟩)]
    have hs4_4 : s4.reg (hi S 4) = .nil := by
      rw [hs4hi 4]; simp [s3, s2, s1, Store.put,
        Function.update_of_ne (hi_ne_embS S 4 ⟨2, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 4 ⟨1, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 4 ⟨0, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 2)),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 3)),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 0)), h4]
    have hs4_7 : s4.reg (hi S 7) = .ptr r := by
      rw [hs4hi 7]; simp [s3, Store.put,
        Function.update_of_ne (hi_ne_embS S 7 ⟨2, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 7 ⟨1, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 7 ⟨0, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 2)), hs2_7]
    let s5 := s4.put (hi S 14) (if nxtW = .nil then .scalar 1 else .nil)
    have hev5 : (setNeNilR S (hi S 2) (hi S 4) (hi S 14)).exec s4 = some s5 := by
      simpa [hs4_2, s5] using setNeNilR_exec S s4 (hi S 2) (hi S 4) (hi S 14) hs4_4
    have step5 := ((setNeNilR S (hi S 2) (hi S 4) (hi S 14)).sound (hi S 15) hev5).1
    have hcost5 : (setNeNilR S (hi S 2) (hi S 4) (hi S 14)).cost ≤ 4 := by simp [setNeNilR, assign, Script.cost]
    have hbody := Routine.seq_runs (hi S 15) step1
      (Routine.seq_runs (hi S 15) stepFree
        (Routine.seq_runs (hi S 15) step3
          (Routine.seq_runs (hi S 15) runInsL step5)))
    -- Step 6: inductive call on `xs'`
    have hs5h : s5.heap = pkt' ∪ (slotOwned1 ∪ (rest ∪ frame)) := by
      change tS.heap = _
      rw [htSh]
      apply Finmap.ext_lookup
      intro y
      by_cases hp : y ∈ pkt'
      · have hnoS1 : y ∉ slotOwned1 := fun h => hpktDisS1 y hp h
        rw [Finmap.lookup_union_right hnoS1, Finmap.lookup_union_left hp, Finmap.lookup_union_left hp]
      · by_cases hs1 : y ∈ slotOwned1
        · rw [Finmap.lookup_union_left hs1, Finmap.lookup_union_right hp, Finmap.lookup_union_left hs1]
        · rw [Finmap.lookup_union_right hs1, Finmap.lookup_union_right hp, Finmap.lookup_union_right hp,
            Finmap.lookup_union_right hs1]
    have hs5_2 : s5.reg (hi S 2) = nxtW := by
      simp [s5, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 14)), hs4_2]
    have hs5_4 : s5.reg (hi S 4) = .nil := by
      simp [s5, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14)), hs4_4]
    have hs5_7 : s5.reg (hi S 7) = .ptr r := by
      simp [s5, Store.put, Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 14)), hs4_7]
    have hs5_14 : s5.reg (hi S 14) = (if s5.reg (hi S 2) = .nil then .scalar 1 else .nil) := by
      rw [hs5_2]; exact Function.update_self ..
    have hptFresh' : ∀ y ∈ xs', pt y ∉ S.points st1 := by
      intro y hy
      rw [hpts1, Finset.mem_insert, not_or]
      exact ⟨fun eq => hptNot (eq ▸ List.mem_map_of_mem hy), hptFresh y (.tail _ hy)⟩
    obtain ⟨t, slotOwned', st', wRest, runRest, hth, hdisR', hdisF', hat', hpresRest, hmod', hpts', hhist', hwRest, htkeep⟩ :=
      ih s5 (pktRows := pkt') (slotOwned := slotOwned1) (st := st1) hs5h hpktDisS1 hpktDisR' hpktDisF'
        hslotDisR1 hslotDisF1 hpktKeys' hasNd' hat1 (fun y hy => hdescPt y (.tail _ hy))
        hptNd' hptFresh' (hs5_2.symm ▸ sortedChain_erase hchTail hxNot) hs5_4 hs5_7 hs5_14
    have htot := Routine.while_step hgo hbody runRest
    -- Size and cost accounting
    have hpktCard : pktRows.keys.card = (x :: xs').length := by
      rw [hpktKeys, List.toFinset_card_of_nodup hasNd]
    have hpktCard' : pkt'.keys.card = xs'.length := by
      rw [hpktKeys', List.toFinset_card_of_nodup hasNd']
    have hprfCard' : (pkt' ∪ (rest ∪ frame)).keys.card = (rest ∪ frame).keys.card + xs'.length := by
      rw [Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard', Nat.add_comm]
      rw [Finset.disjoint_left]; intro y h1y h2y
      rw [Finmap.keys_union, Finset.mem_union] at h2y
      rcases h2y with hr | hf
      · exact hpktDisR' y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp hr)
      · exact hpktDisF' y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp hf)
    have hsSz : s.size ≤ (rest ∪ frame).keys.card + S.spaceC * (1 + S.history st + (x :: xs').length) + (x :: xs').length := by
      change s.heap.keys.card ≤ _
      have hliveS := S.live_space hat
      have hdisSRF : slotOwned.Disjoint (rest ∪ frame) := fun y h1y h2y => by
        rw [Finmap.mem_union] at h2y; rcases h2y with hr | hf
        · exact hslotDisR y h1y hr
        · exact hslotDisF y h1y hf
      rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint, Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard]
      · have hle : S.spaceC * (1 + S.history st) ≤ S.spaceC * (1 + S.history st + (x :: xs').length) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      · rw [Finset.disjoint_left]; intro y h1y h2y; exact hdisSRF y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp h2y)
      · rw [Finset.disjoint_left]; intro y h1y h2y
        rw [Finmap.keys_union, Finmap.keys_union, Finset.mem_union, Finset.mem_union] at h2y
        rcases h2y with hs | hr | hf
        · exact hpktDisS y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp hs)
        · exact hpktDisR y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp hr)
        · exact hpktDisF y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp hf)
    have hs2Sz : s2.size ≤ s.size := by
      change (s.heap.erase x).keys.card ≤ s.heap.keys.card
      rw [Finmap.keys_erase]; exact Finset.card_erase_le
    have hs4Sz : s4.size ≤ (rest ∪ frame).keys.card + S.spaceC * (1 + S.history st + (x :: xs').length) + xs'.length := by
      change tS.heap.keys.card ≤ _
      have hliveS1 := S.live_space hat1
      rw [htSh, Finmap.keys_union, Finset.card_union_of_disjoint, hprfCard']
      · have hle : S.spaceC * (1 + S.history st1) ≤ S.spaceC * (1 + S.history st + (x :: xs').length) := by
          rw [hhist1]; exact Nat.mul_le_mul_left _ (by simp; omega)
        omega
      · rw [Finset.disjoint_left]; intro y h1y h2y; exact hdisS1 y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp h2y)
    have hpresAll : ∀ oldA newA, slotOwned.lookup a = some oldA → slotOwned'.lookup a = some newA →
        newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11 := by
      intro oldA newA r1 r2
      obtain ⟨_, _, _, ⟨midA, midRd, _, _⟩⟩ := S.header_mem hat1
      have p1 := hpres1 oldA midA r1 midRd
      have p2 := hpresRest midA newA midRd r2
      exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.1.trans p1.2.2.1, p2.2.2.2.trans p1.2.2.2⟩
    have hloadC_eq : (SecondaryStore.load (costHeap D) (S.points st, S.history st) ((x :: xs').map pt)).time =
        logBudget (S.history st + 1) +
        (SecondaryStore.load (costHeap D) (S.points st1, S.history st1) (xs'.map pt)).time + 1 := by
      simp only [List.map_cons, SecondaryStore.load]
      have hret : ((costHeap D).insert (S.points st, S.history st) (pt x)).ret = (S.points st1, S.history st1) := by
        simp only [hpts1, hhist1]; rfl
      have htm : ((costHeap D).insert (S.points st, S.history st) (pt x)).time = logBudget (S.history st + 1) := rfl
      rw [hret, htm]
    refine ⟨t, slotOwned', st', _,
      htot.mono le_rfl (by
        have h1s : s1.size = s.size := rfl
        have h3s : s3.size = s2.size := rfl
        have h5s : s5.size = s4.size := rfl
        have hmul1 : S.spaceC * (1 + S.history st + 1) ≤ S.spaceC * (1 + S.history st + (x :: xs').length) :=
          Nat.mul_le_mul_left _ (by simp)
        have hmul2 : S.spaceC * (1 + S.history st1 + xs'.length) = S.spaceC * (1 + S.history st + (x :: xs').length) := by
          rw [hhist1]; congr 1; simp; omega
        rw [hprfCard', hmul2]
        simp only [List.length_cons] at hsSz hs4Sz hmul1 ⊢
        omega),
      hth, hdisR', hdisF', hat', hpresAll,
      by simp only [List.map_cons, SecondaryStore.load, ← hmod1]; exact hmod',
      by rw [hpts', hpts1]; simp [List.map_cons, Finset.union_insert],
      by rw [hhist', hhist1]; simp; omega, ?_, ?_⟩
    · rw [hloadC_eq, Nat.mul_add, Nat.mul_add]
      have hlog1 : 1 ≤ logBudget (S.history st + 1) := Nat.le_add_right 1 _
      have hstep : S.rate * logBudget (S.history st + 1) + 25 ≤
          (S.rate + 25) * logBudget (S.history st + 1) + (S.rate + 25) * 1 := by nlinarith
      omega
    · intro k ⟨hlo, hhi⟩
      refine (htkeep k ⟨hlo, hhi⟩).trans ?_
      have hk14 : k ≠ 14 := by intro eq; subst eq; omega
      have hk2 : k ≠ 2 := by intro eq; subst eq; omega
      have hk3 : k ≠ 3 := by intro eq; subst eq; omega
      have hk0 : k ≠ 0 := by intro eq; subst eq; omega
      simp only [s5, Store.put, Function.update_of_ne (hi_ne hk14), hs4hi k, s3,
        Function.update_of_ne (hi_ne_embS S k ⟨2, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S k ⟨1, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S k ⟨0, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne hk2), s2, s1,
        Function.update_of_ne (hi_ne hk3), Function.update_of_ne (hi_ne hk0)]

theorem polyErase_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db i}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : BucketRep S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hline : Incidence.Ref.line i ∈ c.nodes.live)
    (h0 : s.reg (hi S 0) = .ptr (c.nodes.address (.line i))) :
    let z := BucketMemory.erase hp.toVerticalHeap point db i
    let zC := BucketMemory.erase (costHeap D) point (shadowDB db) i
    ∃ t owned' m' work,
      (polyErase S).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + fleetCap resSet m +
          (db.links.actual.owner i).elim 0 (fun u => db.links.actual.count u) + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      BucketRep S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      fleetCap resSet m' ≤ fleetCap resSet m ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + polyRate S * zC.time ∧
      (∀ k : Fin 16, 8 ≤ k.val ∧ k.val ≤ 12 → t.reg (hi S k) = s.reg (hi S k)) := by
  have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
    change s.heap.keys.card ≤ _
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hrep.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2; exact hdis x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)
  -- Step 1: `eraseEnter` (`readOwner12 .actual`, `hi 4 := nil`)
  obtain ⟨s0, hevR, hs0h, hs0_1, hs0keep⟩ := readOwner12_exec S .actual s hheap hrep.reg hline h0
  let s1 := s0.put (hi S 4) .nil
  have hev1 : (eraseEnter S).exec s = some s1 := by
    simp [eraseEnter, Script.exec, hevR, Atom.exec, Assignment.eval, s1]
  have step1 := ((eraseEnter S).sound (hi S 15) hev1).1
  have hcost1 : (eraseEnter S).cost ≤ 12 := by simp [eraseEnter, readOwner12, ops, Script.cost]
  have hs1h : s1.heap = owned ∪ frame := hs0h.trans hheap
  have hs1_1 : s1.reg (hi S 1) = Registry.Native.page c (db.links.actual.owner i) := by
    simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 4)), hs0_1, Registry.Native.Lane.get]
  have hs1_4 : s1.reg (hi S 4) = .nil := Function.update_self ..
  have hs1_0 : s1.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
    simp only [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 4))]
    exact (hs0keep (hi S 0) (hi_ne (by decide)) (hi_ne (by decide)) (hi_ne (by decide))).trans h0
  have hs1_812 : ∀ k : Fin 16, 8 ≤ k.val ∧ k.val ≤ 12 → s1.reg (hi S k) = s.reg (hi S k) := by
    intro k ⟨hlo, hhi⟩
    simp only [s1, Store.put, Function.update_of_ne (hi_ne (show k ≠ 4 by intro eq; subst eq; omega))]
    exact hs0keep (hi S k) (hi_ne (by intro eq; subst eq; omega))
      (hi_ne (by intro eq; subst eq; omega)) (hi_ne (by intro eq; subst eq; omega))
  -- Split on `db.links.actual.owner i`
  cases hown : db.links.actual.owner i with
  | none =>
    have hbr : (Comparison.equal (hi S 1) (hi S 4)).target s1 = some true := by
      simp [Comparison.target, hs1_1, hown, Registry.Native.page, Incidence.Native.ownerWord, hs1_4]
    have hwhole := Routine.seq_runs (hi S 15) step1 (Routine.branch_runs (Q := eraseLiveBody S) hbr (Routine.skip_runs s1))
    have hs1Sz : s1.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs0h
    refine ⟨s1, owned, m, _, hwhole.mono le_rfl (by omega), hs1h, hdis,
      by simpa [BucketMemory.erase, hown] using hrep, rfl, NonFleetKept.refl .., le_rfl,
      by simp [BucketMemory.erase, shadowDB, hown, polyRate]; omega, hs1_812⟩
  | some u =>
    have huLive : Incidence.Ref.head u ∈ c.nodes.live := hrep.reg.room .actual i u hown
    have hbrLive : (Comparison.equal (hi S 1) (hi S 4)).target s1 = some false := by
      simp [Comparison.target, hs1_1, hown, Registry.Native.page, Incidence.Native.ownerWord, hs1_4]
    have hs1_1u : s1.reg (hi S 1) = .ptr (c.nodes.address (.head u)) := by
      simpa [hown, Registry.Native.page, Incidence.Native.ownerWord] using hs1_1
    -- Step 2: `eraseUnlinkPrep` + `regEdit12 .actual` (`line i → none`)
    let s2 := (((s1.put (hi S 5) (.ptr (c.nodes.address (.line i)))).put
      (hi S 6) (.ptr (c.nodes.address (.head u)))).put
      (embReg S 0) (.ptr (c.nodes.address (.line i)))).put (embReg S 1) .nil
    have hev2 : (eraseUnlinkPrep S).exec s1 = some s2 := by
      simp [eraseUnlinkPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 5)),
        Function.update_of_ne (hi_ne (by decide : (5 : Fin 16) ≠ 6)),
        hs1_0, hs1_1u, s2]
    have step2 := ((eraseUnlinkPrep S).sound (hi S 15) hev2).1
    have hcost2 : (eraseUnlinkPrep S).cost ≤ 8 := by simp [eraseUnlinkPrep, ops, Script.cost]
    have hs2_r0 : (RegisterMap.gather (embReg S) s2).reg 0 = .ptr (c.nodes.address (.line i)) := by
      simp [RegisterMap.gather, s2, Store.put]
    have hs2_r1 : (RegisterMap.gather (embReg S) s2).reg 1 = Registry.Native.page c none := by
      simp [RegisterMap.gather, s2, Store.put, Registry.Native.page, Incidence.Native.ownerWord]
    obtain ⟨tReg, owned1, runReg, htRegH, hdis1, hreg1, hkeys1, hkeep1, _, _⟩ :=
      regEdit12_runs .actual (RegisterMap.gather (embReg S) s2) hs1h hdis hrep.reg hrep.regIn
        hrep.closed6 hline none (fun _ h => by cases h) hs2_r0 hs2_r1
    have runRegL := RegisterMap.runs (regEdit12 .actual) (embReg S) s2.reg runReg
    rw [RegisterMap.store_gather] at runRegL
    let s3 := RegisterMap.store (embReg S) s2.reg tReg
    have hs3h : s3.heap = owned1 ∪ frame := htRegH
    obtain ⟨hrep1, hnf1, hkept1⟩ := hrep.after_regEdit hline (fun _ h => by cases h) hreg1 hkeys1 hkeep1
    have hs3hi : ∀ k : Fin 16, s3.reg (hi S k) = s2.reg (hi S k) := fun k =>
      RegisterMap.outside (embReg S) s2.reg tReg.reg (fun j => (hi_ne_embReg S k j).symm)
    have hs3_4 : s3.reg (hi S 4) = .nil := by
      rw [hs3hi 4]; simp [s2, Store.put,
        Function.update_of_ne (hi_ne_embReg S 4 1), Function.update_of_ne (hi_ne_embReg S 4 0),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 6)),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 5)), hs1_4]
    have hs3_5 : s3.reg (hi S 5) = .ptr (c.nodes.address (.line i)) := by
      rw [hs3hi 5]; simp [s2, Store.put,
        Function.update_of_ne (hi_ne_embReg S 5 1), Function.update_of_ne (hi_ne_embReg S 5 0),
        Function.update_of_ne (hi_ne (by decide : (5 : Fin 16) ≠ 6))]
    have hs3_6 : s3.reg (hi S 6) = .ptr (c.nodes.address (.head u)) := by
      rw [hs3hi 6]; simp [s2, Store.put,
        Function.update_of_ne (hi_ne_embReg S 6 1), Function.update_of_ne (hi_ne_embReg S 6 0)]
    have hs3_812 : ∀ k : Fin 16, 8 ≤ k.val ∧ k.val ≤ 12 → s3.reg (hi S k) = s.reg (hi S k) := by
      intro k ⟨hlo, hhi⟩
      rw [hs3hi k]; simp only [s2, Store.put,
        Function.update_of_ne (hi_ne_embReg S k 1), Function.update_of_ne (hi_ne_embReg S k 0),
        Function.update_of_ne (hi_ne (show k ≠ 6 by intro eq; subst eq; omega)),
        Function.update_of_ne (hi_ne (show k ≠ 5 by intro eq; subst eq; omega))]
      exact hs1_812 k ⟨hlo, hhi⟩
    -- Compute `live' = (db.heaps u).epoch.live - 1` from `actual.count u` after unlink!
    have hcntOld : db.links.actual.count u = (db.heaps u).epoch.live := hrep.count_eq_live hval
    have hmemPt : point i ∈ BucketMemory.contents db u := (hval.2.2 (point i) u).mpr ⟨i, hown, rfl⟩
    have hposLive : 0 < (db.heaps u).epoch.live := (hval.2.1 u).2.1 ▸ Finset.card_pos.mpr ⟨point i, hmemPt⟩
    have hcntNew : (Registry.edit .actual db.links i none).ret.actual.count u = (db.heaps u).epoch.live - 1 := by
      have hed := Registry.edit_ok .actual db.links hval.1 i none
      have hpopOld := Registry.populations hval.1 u
      have hpopNew := Registry.populations hed.1 u
      have hoccNew : Registry.occupants (Registry.edit .actual db.links i none).ret.actual u =
          (Registry.occupants db.links.actual u).erase i := by
        obtain ⟨b1, rb1⟩ := hval.1.1
        obtain ⟨b2, rb2⟩ := hed.1.1
        ext j
        rw [Finset.mem_erase, (Registry.occupants_ok rb2 u).2, (Registry.occupants_ok rb1 u).2, hed.2.2.1]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have hiInOcc : i ∈ Registry.occupants db.links.actual u := by
        obtain ⟨b1, rb1⟩ := hval.1.1; exact (Registry.occupants_ok rb1 u).2 i |>.mpr hown
      rw [← hpopNew.1, hoccNew, Finset.card_erase_of_mem hiInOcc, hpopOld.1, hcntOld]
    -- Step 3: `eraseDensityCheck` reads `r = page u`, `hist = a[4]`, `2 * live'`
    let r := page u
    obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, hmU, hpU, hhU⟩ := hrep1.pages u huLive
    obtain ⟨_, _, ⟨rRow, rRd, r1, r2⟩, ⟨aRow, aRd, a4, _⟩⟩ := S.header_mem (hrep1.fleet.slots r hrIn)
    have hlkH : s3.heap.lookup (c.nodes.address (.head u)) = some hRow := by
      rw [hs3h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hRd)), hRd]
    have hlkR : s3.heap.lookup r = some rRow := by
      rw [hs3h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd)), rRd]
    have hlkA : s3.heap.lookup (m r).header = some aRow := by
      have haO := hrep1.fleet.sub r hrIn (m r).header aRow aRd
      rw [hs3h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some haO)), haO]
    obtain ⟨hRow6, hRd6, hPorts⟩ := hrep1.reg.descriptors (.head u) huLive
    have hRow0 : hRow 0 = .ptr (c.link .actual (.head u)) := by
      rw [Barrier.projectN_lookup, hRd, Option.map_some] at hRd6
      obtain rfl := Option.some.inj hRd6
      exact hPorts .actual
    have hactLane := hrep1.reg.lanes .actual (.head u) huLive
    rw [Barrier.projectN_lookup] at hactLane
    obtain ⟨act12, ard12, haEq⟩ := Option.map_eq_some_iff.mp hactLane
    have hlkAct : s3.heap.lookup (c.link .actual (.head u)) = some act12 := by
      change s3.heap.lookup ((c.sites .actual).address (.head u)) = some act12
      rw [hs3h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some ard12)), ard12]
    have ha2 : act12 2 = .scalar (((db.heaps u).epoch.live - 1 : ℕ) : ℝ) := by
      have := congrFun haEq 2
      simpa [Barrier.projectRow, Incidence.Native.values, Incidence.Native.aux, Registry.Native.Lane.get, hcntNew] using this
    let hist := (db.heaps u).epoch.history
    let live' := (db.heaps u).epoch.live - 1
    let s4 := (((s3.put (hi S 7) (.ptr r)).put (hi S 13) (.scalar (hist : ℝ))).put
      (hi S 14) (.scalar ((live' : ℝ) + (live' : ℝ))))
    have hev4 : (eraseDensityCheck S).exec s3 = some s4 := by
      have hhU' : S.history (m r).state = hist := hhU
      have ha4 : aRow 4 = .scalar (hist : ℝ) := by simpa [hhU'] using a4
      let sa := s3.put (hi S 7) (.ptr r)
      let sb := sa.put (hi S 13) (.ptr (m r).header)
      let sc := sb.put (hi S 13) (.scalar (hist : ℝ))
      let sd := sc.put (hi S 14) (.ptr (c.link .actual (.head u)))
      let se := sd.put (hi S 14) (.scalar (live' : ℝ))
      let sf := se.put (hi S 14) (.scalar ((live' : ℝ) + (live' : ℝ)))
      have hs3_7a : (Atom.read (hi S 6) 3 (hi S 7) : Atom (R S) 12).exec s3 = some sa := by
        simp [Atom.exec, hs3_6, hlkH, h3, sa, r]
      have hs3_13a : (Atom.read (hi S 7) 1 (hi S 13) : Atom (R S) 12).exec sa = some sb := by
        simp [Atom.exec, sa, Store.put, hlkR, r1, sb]
      have hs3_13b : (Atom.read (hi S 13) 4 (hi S 13) : Atom (R S) 12).exec sb = some sc := by
        have h13 : sb.reg (hi S 13) = .ptr (m r).header := Function.update_self ..
        have hhb : sb.heap = s3.heap := rfl
        simp [Atom.exec, h13, hhb, hlkA, ha4, sc, Store.put]
      have hsc_6 : sc.reg (hi S 6) = .ptr (c.nodes.address (.head u)) := by
        simp [sc, sb, sa, Store.put, Function.update_of_ne (hi_ne (by decide : (6 : Fin 16) ≠ 13)),
          Function.update_of_ne (hi_ne (by decide : (6 : Fin 16) ≠ 7)), hs3_6]
      have hs3_14a : (Atom.read (hi S 6) 0 (hi S 14) : Atom (R S) 12).exec sc = some sd := by
        simp [Atom.exec, hsc_6, show sc.heap = s3.heap from rfl, hlkH, hRow0, sd]
      have hs3_14b : (Atom.read (hi S 14) 2 (hi S 14) : Atom (R S) 12).exec sd = some se := by
        have h14 : sd.reg (hi S 14) = .ptr (c.link .actual (.head u)) := Function.update_self ..
        have hhd : sd.heap = s3.heap := rfl
        simp [Atom.exec, h14, hhd, hlkAct, ha2, live', se, Store.put]
      have hs3_14c : (Atom.assignment (.arithmetic .add (hi S 14) (hi S 14) (hi S 14)) : Atom (R S) 12).exec se =
          some sf := by
        simp [Atom.exec, Assignment.eval, Arithmetic.eval, se, Store.put, sf]
      have hsfEq : sf = s4 := by
        cases s3 with | mk reg hp =>
        simp [sf, se, sd, sc, sb, sa, s4, Store.put]
      simp only [eraseDensityCheck, ops, Script.exec, hs3_7a, Option.bind_some, hs3_13a, hs3_13b,
        hs3_14a, hs3_14b, hs3_14c, hsfEq]
    have step4 := ((eraseDensityCheck S).sound (hi S 15) hev4).1
    have hcost4 : (eraseDensityCheck S).cost ≤ 12 := by simp [eraseDensityCheck, ops, Script.cost]
    have hs4h : s4.heap = owned1 ∪ frame := hs3h
    have hs4_4 : s4.reg (hi S 4) = .nil := by
      simp [s4, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14)),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 13)),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 7)), hs3_4]
    have hs4_5 : s4.reg (hi S 5) = .ptr (c.nodes.address (.line i)) := by
      simp [s4, Store.put, Function.update_of_ne (hi_ne (by decide : (5 : Fin 16) ≠ 14)),
        Function.update_of_ne (hi_ne (by decide : (5 : Fin 16) ≠ 13)),
        Function.update_of_ne (hi_ne (by decide : (5 : Fin 16) ≠ 7)), hs3_5]
    have hs4_6 : s4.reg (hi S 6) = .ptr (c.nodes.address (.head u)) := by
      simp [s4, Store.put, Function.update_of_ne (hi_ne (by decide : (6 : Fin 16) ≠ 14)),
        Function.update_of_ne (hi_ne (by decide : (6 : Fin 16) ≠ 13)),
        Function.update_of_ne (hi_ne (by decide : (6 : Fin 16) ≠ 7)), hs3_6]
    have hs4_7 : s4.reg (hi S 7) = .ptr r := by
      simp [s4, Store.put, Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 14)),
        Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 13))]
    have hs4_13 : s4.reg (hi S 13) = .scalar (hist : ℝ) := by
      simp [s4, Store.put, Function.update_of_ne (hi_ne (by decide : (13 : Fin 16) ≠ 14))]
    have hs4_14 : s4.reg (hi S 14) = .scalar ((live' : ℝ) + (live' : ℝ)) := Function.update_self ..
    have hs4_812 : ∀ k : Fin 16, 8 ≤ k.val ∧ k.val ≤ 12 → s4.reg (hi S k) = s.reg (hi S k) := by
      intro k ⟨hlo, hhi⟩
      simp only [s4, Store.put,
        Function.update_of_ne (hi_ne (show k ≠ 14 by intro eq; subst eq; omega)),
        Function.update_of_ne (hi_ne (show k ≠ 13 by intro eq; subst eq; omega)),
        Function.update_of_ne (hi_ne (show k ≠ 7 by intro eq; subst eq; omega))]
      exact hs3_812 k ⟨hlo, hhi⟩
    have hs1Sz : s1.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs0h
    have hs3Sz : s3.size = s.size := by
      change s3.heap.keys.card = s.heap.keys.card
      rw [hs3h, hheap, Finmap.keys_union, Finmap.keys_union, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint, hkeys1]
      · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdis a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
      · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdis1 a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
    -- Now branch on `rebuildDue` (`2 * live' ≤ hist` vs `hist < 2 * live'`)!
    obtain ⟨hwfE, hcontE, _⟩ := Columns.Dictionary.erase_correct (db.heaps u).members (hval.2.1 u).1 (point i)
    change (Columns.Tree.erase (compare (toLex (point i))) (db.heaps u).members).1.WF compare at hwfE
    change Columns.Dictionary.contents (Columns.Tree.erase (compare (toLex (point i))) (db.heaps u).members).1 =
      (BucketMemory.contents db u).erase (point i) at hcontE
    by_cases hdue : (db.heaps u).epoch.rebuildDue
    · -- CASE A: `rebuildDue` (`2 * live' ≤ hist`, so `¬ (hist < 2 * live')`) → `eraseRebuild`!
      have hnotLt : ¬ ((hist : ℝ) < (live' : ℝ) + (live' : ℝ)) := by
        have hle : 2 * live' ≤ hist := hdue
        have : ¬ hist < live' + live' := by omega
        exact_mod_cast this
      have hbrDue : (Comparison.less (hi S 13) (hi S 14)).target s4 = some false := by
        simp only [Comparison.target, hs4_13, hs4_14, decide_eq_false hnotLt]; rfl
      -- A1: `eraseEnumPrep` + `regEnum12 .actual` on `head u`
      let s5 := s4.put (embReg S 0) (s4.reg (hi S 6))
      have step5 := ((eraseEnumPrep S).sound (hi S 15) (s := s4) (t := s5) rfl).1
      have hcost5 : (eraseEnumPrep S).cost ≤ 2 := by simp [eraseEnumPrep, assign, Script.cost]
      obtain ⟨book1, hrepB1, hscopeB1⟩ := hrep1.reg.books .actual
      obtain ⟨tEnum, pktRows, xs, runEnum, htEnumH, hpktDisO1, hpktDisF, hpktKeys, hxsNd,
          horder, htEnum4, _, _, hlistAt⟩ :=
        regEnum12_runs .actual (RegisterMap.gather (embReg S) s5) hs4h hdis1 hrep1.reg hrep1.regIn
          hrep1.closed6 hrepB1 hscopeB1 hrep1.lines huLive (by simp [RegisterMap.gather, s5, Store.put, hs4_6])
      have runEnumL := RegisterMap.runs (regEnum12 .actual) (embReg S) s5.reg runEnum
      rw [RegisterMap.store_gather] at runEnumL
      let s6 := RegisterMap.store (embReg S) s5.reg tEnum
      have hs6hi : ∀ k : Fin 16, s6.reg (hi S k) = s4.reg (hi S k) := fun k => by
        have h1' : s6.reg (hi S k) = s5.reg (hi S k) :=
          RegisterMap.outside (embReg S) s5.reg tEnum.reg (fun j => (hi_ne_embReg S k j).symm)
        rw [h1']; simp [s5, Store.put, Function.update_of_ne (hi_ne_embReg S k 0)]
      have hs6_e4 : s6.reg (embReg S 4) = Arena.front (xs.map Registry.Native.Entry.address) .nil := by
        change RegisterMap.words (embReg S) s5.reg tEnum.reg (embReg S 4) = _
        rw [RegisterMap.inside]; exact htEnum4
      -- A2: `eraseSortPrep` + `mergeSort12`!
      let s7 := s6.put (embSort S 0) (s6.reg (embReg S 4))
      have step7 := ((eraseSortPrep S).sound (hi S 15) (s := s6) (t := s7) rfl).1
      have hcost7 : (eraseSortPrep S).cost ≤ 2 := by simp [eraseSortPrep, assign, Script.cost]
      let descFn : ℕ → ℕ := fun a => match xs.find? (fun x => x.address = a) with
        | some x => c.nodes.address x.site | none => 0
      let ptFn : ℕ → Point := fun a => match xs.find? (fun x => x.address = a) with
        | some x => (match x.site with | .line idx => point idx | .head _ => (0, 0))
        | none => (0, 0)
      have hfindXs : ∀ x ∈ xs, xs.find? (fun y => y.address = x.address) = some x := by
        intro x hx
        clear * - hx hxsNd
        induction xs with
        | nil => cases hx
        | cons y ys ih =>
          obtain ⟨hyNot, hnd'⟩ := List.nodup_cons.mp hxsNd
          rcases List.mem_cons.mp hx with rfl | hm
          · simp
          · have hne : y.address ≠ x.address := fun eq => hyNot (eq ▸ List.mem_map_of_mem hm)
            simp [hne, ih hnd' hm]
      have hxsLive : ∀ x ∈ xs, ∃ idx, x.site = .line idx ∧ idx ∈ book1 u ∧ Incidence.Ref.line idx ∈ c.nodes.live := by
        intro x hx
        have hm : x.site ∈ (book1 u).map Incidence.Ref.line := horder ▸ List.mem_map_of_mem hx
        obtain ⟨idx, hidx, hsite⟩ := List.mem_map.mp hm
        exact ⟨idx, hsite.symm, hidx, (hscopeB1 u idx hidx).2⟩
      have hdescNotIn : ∀ a ∈ xs.map Registry.Native.Entry.address, descFn a ∉ xs.map Registry.Native.Entry.address := by
        intro a ha hbad
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
        obtain ⟨idx, hsite, _, hidxL⟩ := hxsLive x hx
        have hdEq : descFn x.address = c.nodes.address (.line idx) := by simp [descFn, hfindXs x hx, hsite]
        rw [hdEq] at hbad
        have hinP : c.nodes.address (.line idx) ∈ pktRows := Finmap.mem_keys.mp (hpktKeys ▸ List.mem_toFinset.mpr hbad)
        have hinO : c.nodes.address (.line idx) ∈ owned1 := Finmap.mem_keys.mp (hrep1.regIn none (.line idx) hidxL)
        exact hpktDisO1 _ hinP hinO
      obtain ⟨tSort, xs', runSort, hmodSort, hpermSort, hpwSort, hlistSort⟩ :=
        mergeSort12_runs (RegisterMap.gather (embSort S) s7) (xs.map Registry.Native.Entry.address)
          hxsNd hdescNotIn (by
            have h0s : (RegisterMap.gather (embSort S) s7).reg 0 = Arena.front (xs.map Registry.Native.Entry.address) .nil := by
              simp [RegisterMap.gather, s7, Store.put, hs6_e4]
            rw [h0s]
            change ListAt tEnum.heap descFn ptFn (Arena.front (xs.map Registry.Native.Entry.address) .nil) _
            rw [← htEnum4]; exact hlistAt)
      have runSortL := RegisterMap.runs mergeSort12 (embSort S) s7.reg runSort
      rw [RegisterMap.store_gather] at runSortL
      let s8 := RegisterMap.store (embSort S) s7.reg tSort
      have hs8hi : ∀ k : Fin 16, s8.reg (hi S k) = s4.reg (hi S k) := fun k => by
        have h1' : s8.reg (hi S k) = s7.reg (hi S k) :=
          RegisterMap.outside (embSort S) s7.reg tSort.reg (fun j => (hi_ne_embSort S k j).symm)
        rw [h1']; simp [s7, Store.put, Function.update_of_ne (hi_ne_embSort S k 0), hs6hi k]
      -- Reconstruct `pktRowsS` (same keys as `pktRows`, modified only in field 1!)
      let pktRowsS : Rows 12 := Arena.clearedRows tSort.heap (owned1 ∪ frame).keys.toList
      have hkeysSort : tSort.heap.keys = pktRows.keys ∪ (owned1 ∪ frame).keys := by
        rw [hmodSort.1]; change tEnum.heap.keys = _; rw [htEnumH, Finmap.keys_union]
      have hpktSKeys : pktRowsS.keys = xs'.toFinset := by
        rw [Arena.clearedRows_keys, hkeysSort]
        ext a; simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, Finset.mem_toList]
        constructor
        · rintro ⟨hp | hof, hnof⟩
          · exact hpermSort.mem_iff.mpr (List.mem_toFinset.mp (hpktKeys ▸ hp))
          · exact (hnof hof).elim
        · intro ha
          have hp : a ∈ pktRows.keys := hpktKeys ▸ List.mem_toFinset.mpr (hpermSort.mem_iff.mp ha)
          refine ⟨.inl hp, fun hof => ?_⟩
          rw [Finmap.keys_union, Finset.mem_union] at hof
          rcases hof with ho | hf
          · exact hpktDisO1 a (Finmap.mem_keys.mp hp) (Finmap.mem_keys.mp ho)
          · exact hpktDisF a (Finmap.mem_keys.mp hp) (Finmap.mem_keys.mp hf)
      have hpktSDisO1 : pktRowsS.Disjoint owned1 := fun a h1a h2a => by
        have hp : a ∈ pktRows := Finmap.mem_keys.mp (hpktKeys ▸ List.mem_toFinset.mpr
          (hpermSort.mem_iff.mp (List.mem_toFinset.mp (hpktSKeys ▸ Finmap.mem_keys.mpr h1a))))
        exact hpktDisO1 a hp h2a
      have hpktSDisF : pktRowsS.Disjoint frame := fun a h1a h2a => by
        have hp : a ∈ pktRows := Finmap.mem_keys.mp (hpktKeys ▸ List.mem_toFinset.mpr
          (hpermSort.mem_iff.mp (List.mem_toFinset.mp (hpktSKeys ▸ Finmap.mem_keys.mpr h1a))))
        exact hpktDisF a hp h2a
      have hs8h : s8.heap = pktRowsS ∪ (owned1 ∪ frame) := by
        change tSort.heap = _
        apply Finmap.ext_lookup
        intro a
        by_cases hp : a ∈ pktRowsS
        · have hnoOF : a ∉ (owned1 ∪ frame).keys := by
            intro hof; rw [Finmap.keys_union, Finset.mem_union] at hof
            rcases hof with ho | hf
            · exact hpktSDisO1 a hp (Finmap.mem_keys.mp ho)
            · exact hpktSDisF a hp (Finmap.mem_keys.mp hf)
          rw [Finmap.lookup_union_left hp, Arena.clearedRows_lookup]
          simp [hnoOF]
        · have hnoPkt : a ∉ (xs.map Registry.Native.Entry.address).toFinset := by
            intro hm; apply hp; rw [← Finmap.mem_keys, hpktSKeys, List.mem_toFinset]
            exact hpermSort.mem_iff.mpr (List.mem_toFinset.mp hm)
          rw [Finmap.lookup_union_right hp, hmodSort.2.1 a hnoPkt]
          change tEnum.heap.lookup a = _
          rw [htEnumH, Finmap.lookup_union_right (fun hm => hnoPkt (hpktKeys ▸ Finmap.mem_keys.mpr hm))]
      have hsch : SortedChain pktRowsS descFn (tSort.reg 0) xs' :=
        sortedChain_of_listAt (fun a ha => Finmap.mem_keys.mp (hpktSKeys ▸ List.mem_toFinset.mpr ha))
          (hs8h ▸ hlistSort)
      -- A3: `eraseClearPrep` + `S.clear` on `r = page u`!
      let s9 := (s8.put (hi S 2) (tSort.reg 0)).put (embS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)
      have hs8_s0 : s8.reg (embSort S 0) = tSort.reg 0 := by
        change RegisterMap.words (embSort S) s7.reg tSort.reg (embSort S 0) = _
        rw [RegisterMap.inside]
      have hev9 : (eraseClearPrep S).exec s8 = some s9 := by
        simp [eraseClearPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
          Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 2)),
          hs8_s0, hs8hi 7, hs4_7, s9]
      have step9 := ((eraseClearPrep S).sound (hi S 15) hev9).1
      have hcost9 : (eraseClearPrep S).cost ≤ 4 := by simp [eraseClearPrep, ops, Script.cost]
      let rest := dropKeys owned1 (m r).owned.keys
      obtain ⟨hsplit1, hdisMR1, hrestDisF, _⟩ := slot_split hrep1.fleet hrIn hdis1
      have hslotDisR : (m r).owned.Disjoint rest := (split_union (hrep1.fleet.sub r hrIn)).2
      have hslotDisF : (m r).owned.Disjoint frame := fun a h1a h2a => hdisMR1 a h1a (Finmap.mem_union.mpr (.inr h2a))
      have hpktSDisSlot : pktRowsS.Disjoint (m r).owned := fun a h1a h2a => by
        obtain ⟨row, rd⟩ := Finmap.mem_iff.mp h2a
        exact hpktSDisO1 a h1a (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some (hrep1.fleet.sub r hrIn a row rd)))
      have hpktSDisRest : pktRowsS.Disjoint rest := fun a h1a h2a => by
        have hk : a ∈ rest.keys := Finmap.mem_keys.mpr h2a
        rw [dropKeys_keys, Finset.mem_sdiff] at hk
        exact hpktSDisO1 a h1a (Finmap.mem_keys.mp hk.1)
      have hdisMR_PRF : (m r).owned.Disjoint (pktRowsS ∪ (rest ∪ frame)) := fun a h1a h2a => by
        rw [Finmap.mem_union, Finmap.mem_union] at h2a
        rcases h2a with hp | hr' | hf
        · exact hpktSDisSlot a hp h1a
        · exact hslotDisR a h1a hr'
        · exact hslotDisF a h1a hf
      have hs9h_slot : (RegisterMap.gather (embS S) s9).heap = (m r).owned ∪ (pktRowsS ∪ (rest ∪ frame)) := by
        change s8.heap = _
        rw [hs8h, hsplit1]
        apply Finmap.ext_lookup
        intro a
        by_cases hp : a ∈ pktRowsS
        · have hno : a ∉ (m r).owned := fun h => hpktSDisSlot a hp h
          rw [Finmap.lookup_union_left hp, Finmap.lookup_union_right hno, Finmap.lookup_union_left hp]
        · by_cases hs : a ∈ (m r).owned
          · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_left hs, Finmap.lookup_union_left hs]
          · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right hs, Finmap.lookup_union_right hs,
              Finmap.lookup_union_right hp]
      have hat9 : S.At (RegisterMap.gather (embS S) s9).heap r (m r).header (m r).state (m r).owned := by
        have hrNotP : r ∉ pktRowsS := fun h => hpktSDisO1 r h (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd))
        have hrLk9 : s8.heap.lookup r = some rRow := by
          rw [hs8h, Finmap.lookup_union_right hrNotP,
            Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd)), rRd]
        exact S.at_congr (hrep1.fleet.slots r hrIn) ⟨rRow, hrLk9, r1, r2⟩
          (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
      obtain ⟨tClr, ownedClr, wClr, runClr, htClrH, hdisClr, hatClr, hpresClr, hwClr⟩ :=
        S.clear_runs (RegisterMap.gather (embS S) s9) (m r).owned (pktRowsS ∪ (rest ∪ frame))
          r (m r).header (m r).state hs9h_slot hdisMR_PRF hat9 (by simp [RegisterMap.gather, s9, Store.put])
      have runClrL := RegisterMap.runs S.clear (embS S) s9.reg runClr
      rw [RegisterMap.store_gather] at runClrL
      let s10 := RegisterMap.store (embS S) s9.reg tClr
      have hpktSDisClr : pktRowsS.Disjoint ownedClr := fun a h1a h2a => hdisClr a h2a (Finmap.mem_union.mpr (.inl h1a))
      have hclrDisR : ownedClr.Disjoint rest := fun a h1a h2a => hdisClr a h1a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h2a))))
      have hclrDisF : ownedClr.Disjoint frame := fun a h1a h2a => hdisClr a h1a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2a))))
      have hrNotClr : r ∉ ownedClr := fun h => hclrDisR r h (by
        rw [← Finmap.mem_keys, dropKeys_keys, Finset.mem_sdiff]
        exact ⟨Finmap.mem_of_lookup_eq_some rRd, hrep1.fleet.noDir r hrIn r hrIn⟩)
      have hrRdRest : rest.lookup r = some rRow := by
        rw [dropKeys_lookup, ite_eq_right (hrep1.fleet.noDir r hrIn r hrIn), rRd]
      have hatClrRest : S.At (ownedClr ∪ rest) r (m r).header S.emptyState ownedClr :=
        S.at_congr hatClr ⟨rRow, by rw [Finmap.lookup_union_right hrNotClr, hrRdRest], r1, r2⟩
          (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
      -- A4: `loadInit` + `loadLoop` on `xs'`!
      have hs10hi : ∀ k : Fin 16, s10.reg (hi S k) = s9.reg (hi S k) := fun k =>
        RegisterMap.outside (embS S) s9.reg tClr.reg (fun j => (hi_ne_embS S k j).symm)
      have hs10_2 : s10.reg (hi S 2) = tSort.reg 0 := by
        rw [hs10hi 2]; simp [s9, Store.put, Function.update_of_ne (hi_ne_embS S 2 ⟨0, by have := S.hregs; omega⟩)]
      have hs10_4 : s10.reg (hi S 4) = .nil := by
        rw [hs10hi 4]; simp [s9, Store.put, Function.update_of_ne (hi_ne_embS S 4 ⟨0, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 2)), hs8hi 4, hs4_4]
      have hs10_7 : s10.reg (hi S 7) = .ptr r := by
        rw [hs10hi 7]; simp [s9, Store.put, Function.update_of_ne (hi_ne_embS S 7 ⟨0, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 2)), hs8hi 7, hs4_7]
      let s11 := s10.put (hi S 14) (if tSort.reg 0 = .nil then .scalar 1 else .nil)
      have hev11 : (loadInit S).exec s10 = some s11 := by
        simpa [loadInit, hs10_2, s11] using setNeNilR_exec S s10 (hi S 2) (hi S 4) (hi S 14) hs10_4
      have step11 := ((loadInit S).sound (hi S 15) hev11).1
      have hcost11 : (loadInit S).cost ≤ 4 := by simp [loadInit, setNeNilR, assign, Script.cost]
      have hs11h : s11.heap = pktRowsS ∪ (ownedClr ∪ (rest ∪ frame)) := by
        change tClr.heap = _
        rw [htClrH]
        apply Finmap.ext_lookup
        intro a
        by_cases hp : a ∈ pktRowsS
        · have hno : a ∉ ownedClr := fun h => hpktSDisClr a hp h
          rw [Finmap.lookup_union_right hno, Finmap.lookup_union_left hp, Finmap.lookup_union_left hp]
        · by_cases hc : a ∈ ownedClr
          · rw [Finmap.lookup_union_left hc, Finmap.lookup_union_right hp, Finmap.lookup_union_left hc]
          · rw [Finmap.lookup_union_right hc, Finmap.lookup_union_right hp, Finmap.lookup_union_right hp,
              Finmap.lookup_union_right hc]
      have hxs'Nd : xs'.Nodup := hpermSort.nodup_iff.mpr hxsNd
      -- Prove `xs'.map ptFn` is `Nodup`, `ptLE`-sorted, and has `toFinset = contents dict.1`!
      have hxs'Desc : ∀ a ∈ xs', ∃ dRow, rest.lookup (descFn a) = some dRow ∧
          dRow 4 = .scalar (ptFn a).1 ∧ dRow 5 = .scalar (ptFn a).2 := by
        intro a ha
        obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hpermSort.mem_iff.mp ha)
        obtain ⟨idx, hsite, _, hidxL⟩ := hxsLive x hx
        obtain ⟨lRow, lRd, l4, l5⟩ := hrep1.lines idx hidxL
        have hnotMR : c.nodes.address (.line idx) ∉ (m r).owned.keys := fun hm =>
          hrep1.disjRegFleet none (.line idx) hidxL (Finset.mem_biUnion.mpr ⟨r, hrIn, hm⟩)
        refine ⟨lRow, ?_, ?_, ?_⟩
        · have hd : descFn x.address = c.nodes.address (.line idx) := by simp [descFn, hfindXs x hx, hsite]
          rw [hd, dropKeys_lookup, ite_eq_right hnotMR]
          exact lRd
        · simpa [ptFn, hfindXs x hx, hsite] using l4
        · simpa [ptFn, hfindXs x hx, hsite] using l5
      have hxs'PtNd : (xs'.map ptFn).Nodup := by
        have hpermPt : (xs'.map ptFn).Perm ((xs.map Registry.Native.Entry.address).map ptFn) := hpermSort.map ptFn
        rw [hpermPt.nodup_iff, List.map_map]
        have hmapEq : (xs.map (ptFn ∘ Registry.Native.Entry.address)) = (book1 u).map point := by
          have h1 : xs.map (ptFn ∘ Registry.Native.Entry.address) =
              xs.map (fun x => match x.site with | .line idx => point idx | .head _ => (0, 0)) := by
            apply List.map_congr_left
            intro x hx; simp [ptFn, hfindXs x hx]
          rw [h1]
          have h2 : (xs.map Registry.Native.Entry.site).map (fun s => match s with | .line idx => point idx | .head _ => (0, 0)) =
              xs.map (fun x => match x.site with | .line idx => point idx | .head _ => (0, 0)) := by
            rw [List.map_map]; rfl
          rw [← h2, horder, List.map_map]; rfl
        rw [hmapEq]
        refine (hrepB1.unique u).map_on ?_
        intro j1 hj1 j2 hj2 heq
        exact hrep1.pointInj j1 j2 (hscopeB1 u j1 hj1).2 (hscopeB1 u j2 hj2).2 heq
      have hxs'Fin : (xs'.map ptFn).toFinset =
          Columns.Dictionary.contents (Columns.Tree.erase (compare (toLex (point i))) (db.heaps u).members).1 := by
        rw [hcontE]
        ext q
        simp only [List.mem_toFinset, List.mem_map, Finset.mem_erase]
        constructor
        · rintro ⟨a, ha, rfl⟩
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hpermSort.mem_iff.mp ha)
          obtain ⟨idx, hsite, hidxB1, hidxL⟩ := hxsLive x hx
          have hptEq : ptFn x.address = point idx := by simp [ptFn, hfindXs x hx, hsite]
          rw [hptEq]
          have hown1 : (Registry.edit .actual db.links i none).ret.actual.owner idx = some u :=
            (hrepB1.owns idx u).mpr hidxB1
          have hed := Registry.edit_ok .actual db.links hval.1 i none
          rw [hed.2.2.1] at hown1
          have hneIdx : idx ≠ i := by intro eq; subst eq; simp at hown1
          rw [Function.update_of_ne hneIdx] at hown1
          refine ⟨fun eq => hneIdx (hrep.pointInj idx i hidxL hline eq), (hval.2.2 (point idx) u).mpr ⟨idx, hown1, rfl⟩⟩
        · rintro ⟨hne, hmem⟩
          obtain ⟨idx, hidxOwn, rfl⟩ := (hval.2.2 q u).mp hmem
          have hneIdx : idx ≠ i := fun eq => hne (congrArg point eq)
          have hown1 : (Registry.edit .actual db.links i none).ret.actual.owner idx = some u := by
            have hed := Registry.edit_ok .actual db.links hval.1 i none
            rw [hed.2.2.1, Function.update_of_ne hneIdx]; exact hidxOwn
          have hidxB1 : idx ∈ book1 u := (hrepB1.owns idx u).mp hown1
          have hmemS : Incidence.Ref.line idx ∈ xs.map Registry.Native.Entry.site :=
            horder.symm ▸ List.mem_map_of_mem hidxB1
          obtain ⟨x, hx, hsite⟩ := List.mem_map.mp hmemS
          refine ⟨x.address, hpermSort.mem_iff.mpr (List.mem_map_of_mem hx), ?_⟩
          simp [ptFn, hfindXs x hx, hsite]
      -- LITERAL EQUALITY WITH `SecondaryStore.collect` via `CostShadow.sorted_eq_collect`!!
      have hcollectEq : xs'.map ptFn =
          (SecondaryStore.collect (Columns.Tree.erase (compare (toLex (point i))) (db.heaps u).members).1 []).ret :=
        sorted_eq_collect _ hwfE (xs'.map ptFn) hxs'PtNd hxs'Fin hpwSort
      have hs11_2 : s11.reg (hi S 2) = tSort.reg 0 := by
        simp [s11, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 14)), hs10_2]
      have hs11_4 : s11.reg (hi S 4) = .nil := by
        simp [s11, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14)), hs10_4]
      have hs11_7 : s11.reg (hi S 7) = .ptr r := by
        simp [s11, Store.put, Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 14)), hs10_7]
      have hs11_14 : s11.reg (hi S 14) = (if s11.reg (hi S 2) = .nil then .scalar 1 else .nil) := by
        rw [hs11_2]; exact Function.update_self ..
      obtain ⟨t, ownedS', st', wLoad, runLoad, hthLoad, hdisRest', hdisF', hatRest', hpresLoad,
          hmodLoad, hptsLoad, hhistLoad, hwLoad, htkeep⟩ :=
        loadLoop_runs S s11 descFn ptFn xs' hs11h hpktSDisClr hpktSDisRest hpktSDisF hclrDisR hclrDisF
          hrestDisF hpktSKeys hxs'Nd hatClrRest hxs'Desc hxs'PtNd
          (by intro a _; simp [S.empty_spec.2.1]) (hs11_2.symm ▸ hsch) hs11_4 hs11_7 hs11_14
      -- Combine outer-field preservation `m r → ownedClr → ownedS'`
      have hpresAll : ∀ oldA newA, (m r).owned.lookup (m r).header = some oldA →
          ownedS'.lookup (m r).header = some newA →
          newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11 := by
        intro oldA newA r1 r2
        obtain ⟨_, _, _, ⟨midA, midRd, _, _⟩⟩ := S.header_mem hatClrRest
        have p1 := hpresClr oldA midA r1 midRd
        have p2 := hpresLoad midA newA midRd r2
        exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.1.trans p1.2.2.1, p2.2.2.2.trans p1.2.2.2⟩
      have hxs'Len : xs'.length = live' := by
        rw [hpermSort.length_eq, List.length_map]
        have h1' := congrArg List.length horder
        simp only [List.length_map] at h1'
        have hbSz : (book1 u).length = (Registry.edit .actual db.links i none).ret.actual.count u := (hrepB1.size u).symm
        rw [h1', hbSz, hcntNew]
      have hmodFinal : S.model st' = (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.heap := by
        simp only [SecondaryStore.erase, hdue, ↓reduceIte]
        rw [hmodLoad, S.empty_spec.1, hcollectEq]
      have hptsFinal : S.points st' =
          Columns.Dictionary.contents (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.members := by
        simp only [SecondaryStore.erase, hdue, ↓reduceIte]
        rw [hptsLoad, S.empty_spec.2.1, Finset.empty_union, hxs'Fin]
      have hhistFinal : S.history st' = (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.epoch.history := by
        simp only [SecondaryStore.erase, hdue, ↓reduceIte, Rebuild.Epoch.delete]
        rw [hhistLoad, S.empty_spec.2.2.1, Nat.zero_add, hxs'Len]; rfl
      obtain ⟨hrep', hcred', hnf', hkept'⟩ := hrep1.after_slot huLive hdisRest' hatRest' hpresAll hmodFinal hptsFinal hhistFinal
      let owned' := ownedS' ∪ rest
      let m' := Function.update m r ⟨(m r).header, st', ownedS'⟩
      have hdisOF' : owned'.Disjoint frame := fun a h1a h2a => by
        rw [Finmap.mem_union] at h1a
        rcases h1a with hs' | hr'
        · exact hdisF' a hs' h2a
        · exact hrestDisF a hr' h2a
      have hcapLe : fleetCap resSet m' ≤ fleetCap resSet m := by
        have h1' := fleetCap_update (m := m) hrIn ⟨(m r).header, st', ownedS'⟩
        have hhU' : S.history (m r).state = hist := hhU
        have hleH : S.history st' ≤ S.history (m r).state := by
          rw [hhistLoad, S.empty_spec.2.2.1, Nat.zero_add, hxs'Len, hhU']
          have : 2 * live' ≤ hist := hdue; omega
        have hmul : S.spaceC * (1 + S.history st') ≤ S.spaceC * (1 + S.history (m r).state) :=
          Nat.mul_le_mul_left _ (by omega)
        dsimp only [m', r] at h1' hmul ⊢; omega
      -- Peak and work accounting!
      have hxsLen : xs.length = live' := by
        have h1' := congrArg List.length horder
        simp only [List.length_map] at h1'
        have hbSz : (book1 u).length = (Registry.edit .actual db.links i none).ret.actual.count u := (hrepB1.size u).symm
        rw [h1', hbSz, hcntNew]
      have hpktCard : pktRows.keys.card = live' := by
        rw [hpktKeys, List.toFinset_card_of_nodup hxsNd, List.length_map, hxsLen]
      have hs6Sz : s6.size = s.size + live' := by
        change tEnum.heap.keys.card = s.heap.keys.card + live'
        rw [htEnumH, ← hs4h, Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard, Nat.add_comm]
        · exact congrArg (· + live') hs3Sz
        · rw [Finset.disjoint_left]; intro a h1a h2a
          rw [hs4h, Finmap.keys_union, Finset.mem_union] at h2a
          rcases h2a with ho | hf
          · exact hpktDisO1 a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp ho)
          · exact hpktDisF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp hf)
      have hs8Sz : s8.size = s6.size := hmodSort.size_eq
      have hrfCard : (rest ∪ frame).keys.card + S.spaceC * (1 + S.history S.emptyState + xs'.length) ≤
          frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
        have hpk := slot_peak_le hrep1 hrIn hdis1 ⟨(m r).header, st', ownedS'⟩
        rw [hhistLoad, S.empty_spec.2.2.1, Nat.zero_add, hnf1] at hpk
        have hleCap : fleetCap resSet (Function.update m (page u) ⟨(m r).header, st', ownedS'⟩) ≤ fleetCap resSet m := hcapLe
        rw [S.empty_spec.2.2.1, Nat.add_zero]
        dsimp only [rest, r] at hpk hleCap ⊢; omega
      -- Work bound vs `BucketMemory.erase (costHeap D) point (shadowDB db) i`!
      let loadC := SecondaryStore.load (costHeap D) (costHeap D).empty (xs'.map ptFn)
      have hloadC_ge := load_costHeap_ge D (xs'.map ptFn)
      have hloadC_eq : loadC.time =
          (SecondaryStore.load (costHeap D) (S.points S.emptyState, S.history S.emptyState) (xs'.map ptFn)).time := by
        simp [loadC, costHeap, S.empty_spec.2.1, S.empty_spec.2.2.1]
      have hzC_ge : loadC.time + (1 + hist) + 5 ≤
          (BucketMemory.erase (costHeap D) point (shadowDB db) i).time := by
        simp only [BucketMemory.erase, shadowDB, shadowStore, hown, SecondaryStore.erase, hdue, ↓reduceIte]
        have hsp : (costHeap D).space (Columns.Dictionary.contents (db.heaps u).members, (db.heaps u).epoch.history) =
            1 + hist := rfl
        have hld : (SecondaryStore.load (costHeap D) (costHeap D).empty
            (SecondaryStore.collect (Columns.Tree.erase (compare (toLex (point i))) (db.heaps u).members).1 []).ret).time =
            loadC.time := by rw [← hcollectEq]
        rw [hsp, hld]; omega
      have hsortBnd : 210 * (xs.length + 1) * logBudget xs.length + 25 ≤ 870 * loadC.time := by
        have h1' : xs'.length = xs.length := by rw [hxs'Len, hxsLen]
        have hlenEq : (xs'.map ptFn).length = xs.length := by rw [List.length_map, h1']
        have hge1 : xs.length + 1 ≤ loadC.time := by simpa [hlenEq] using hloadC_ge.1
        have hge2 : xs.length * logBudget xs.length ≤ 2 * loadC.time := by simpa [hlenEq] using hloadC_ge.2
        have hlog1 : logBudget xs.length ≤ 2 * loadC.time := by
          cases hxz : xs.length with
          | zero =>
            have : logBudget 0 = 1 := by decide
            omega
          | succ n =>
            have hle1 : logBudget (n + 1) ≤ (n + 1) * logBudget (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
            rw [hxz] at hge2; omega
        have hprod : (xs.length + 1) * logBudget xs.length ≤ 4 * loadC.time := by
          rw [Nat.add_one_mul]; omega
        have h1le : 1 ≤ loadC.time := by omega
        nlinarith only [hprod, h1le]
      have hslotCard : (m r).owned.keys.card ≤ S.spaceC * (1 + hist) := by
        have hhU' : S.history (m r).state = hist := hhU
        rw [← hhU']; exact S.live_space (hrep.fleet.slots r hrIn)
      have hwClrBnd : wClr ≤ S.clearC * (S.spaceC + 1) * (1 + hist) := by
        have hpos : 1 ≤ 1 + hist := by omega
        have h1' : 1 + (m r).owned.keys.card ≤ (S.spaceC + 1) * (1 + hist) := by nlinarith only [hslotCard, hpos]
        calc wClr ≤ S.clearC * (1 + (m r).owned.keys.card) := hwClr
          _ ≤ S.clearC * ((S.spaceC + 1) * (1 + hist)) := Nat.mul_le_mul_left _ h1'
          _ = S.clearC * (S.spaceC + 1) * (1 + hist) := by ring
      have hrebRun := Routine.seq_runs (hi S 15) step5
        (Routine.seq_runs (hi S 15) runEnumL
          (Routine.seq_runs (hi S 15) step7
            (Routine.seq_runs (hi S 15) runSortL
              (Routine.seq_runs (hi S 15) step9
                (Routine.seq_runs (hi S 15) runClrL
                  (Routine.seq_runs (hi S 15) step11 runLoad))))))
      have hliveRun := Routine.seq_runs (hi S 15) step2
        (Routine.seq_runs (hi S 15) runRegL
          (Routine.seq_runs (hi S 15) step4 (Routine.branch_runs (P := eraseDirect S) hbrDue hrebRun)))
      have hwhole := Routine.seq_runs (hi S 15) step1 (Routine.branch_runs (P := Routine.skip (R S) 12) hbrLive hliveRun)
      have hpeakA :
          max s.size (max s1.size (max s1.size (max ((RegisterMap.gather (embReg S) s2).size + 1)
            (max s3.size (max s4.size (max s4.size (max ((RegisterMap.gather (embReg S) s5).size + (book1 u).length + 1)
              (max s6.size (max (RegisterMap.gather (embSort S) s7).size
                (max s8.size (max (RegisterMap.gather (embS S) s9).size
                  (max s10.size ((rest ∪ frame).keys.card + S.spaceC * (1 + S.history S.emptyState + xs'.length) + xs'.length + 1)))))))))))))
          ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by
        have h2s : s2.size = s1.size := rfl
        have h4s : s4.size = s3.size := rfl
        have h5s : s5.size = s4.size := rfl
        have h7s : s7.size = s6.size := rfl
        have h9s : s9.size = s8.size := rfl
        have h10s : s10.size = tClr.size := rfl
        have htClrSz : tClr.size ≤ s8.size := runClr.output_size
        have hb1Len : (book1 u).length = live' := by
          have hbSz : (book1 u).length = (Registry.edit .actual db.links i none).ret.actual.count u := (hrepB1.size u).symm
          rw [hbSz, hcntNew]
        have hregG : (RegisterMap.gather (embReg S) s2).size = s2.size := rfl
        have hregG5 : (RegisterMap.gather (embReg S) s5).size = s5.size := rfl
        have hsortG : (RegisterMap.gather (embSort S) s7).size = s7.size := rfl
        have hsG9 : (RegisterMap.gather (embS S) s9).size = s9.size := rfl
        clear * - hsSz hs1Sz hs3Sz hs6Sz hs8Sz hrfCard hcntOld hcntNew hposLive hxs'Len hxsLen htClrSz hb1Len
          h2s h4s h5s h7s h9s h10s hregG hregG5 hsortG hsG9
        have p0 : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p1 : s1.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p2 : (RegisterMap.gather (embReg S) s2).size + 1 ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p3 : s3.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p4 : s4.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p5 : (RegisterMap.gather (embReg S) s5).size + (book1 u).length + 1 ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p6 : s6.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p7 : (RegisterMap.gather (embSort S) s7).size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p8 : s8.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p9 : (RegisterMap.gather (embS S) s9).size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p10 : s10.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        have p11 : (rest ∪ frame).keys.card + S.spaceC * (1 + S.history S.emptyState + xs'.length) + xs'.length + 1 ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
        exact max_le p0 (max_le p1 (max_le p1 (max_le p2 (max_le p3 (max_le p4 (max_le p4 (max_le p5 (max_le p6 (max_le p7 (max_le p8 (max_le p9 (max_le p10 p11))))))))))))
      refine ⟨t, owned', m', _,
        hwhole.mono le_rfl (by simpa only [Option.elim_some] using hpeakA),
        by rw [hthLoad, Finmap.union_assoc], hdisOF',
        by simpa [BucketMemory.erase, hown] using hrep', hnf'.trans hnf1, hkept1.trans hkept', hcapLe, ?_, ?_⟩
      · have hzeroE : S.credit S.emptyState = 0 := S.empty_spec.2.2.2
        have hlenLe : xs.length + 1 ≤ loadC.time := by
          have := hloadC_ge.1; rw [List.length_map, hxs'Len, ← hxsLen] at this; exact this
        have h1L : 1 ≤ loadC.time := by omega
        have hb1Len : (book1 u).length = xs.length := by
          have hbSz : (book1 u).length = (Registry.edit .actual db.links i none).ret.actual.count u := (hrepB1.size u).symm
          rw [hbSz, hcntNew]; exact hxsLen.symm
        have hcredR : fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit st' := hcred'
        have hmulS : (S.rate + 25) * loadC.time ≤ (S.rate + 25) * (BucketMemory.erase (costHeap D) point (shadowDB db) i).time :=
          Nat.mul_le_mul_left _ (by omega)
        have hmulC : S.clearC * (S.spaceC + 1) * (1 + hist) ≤
            S.clearC * (S.spaceC + 1) * (BucketMemory.erase (costHeap D) point (shadowDB db) i).time :=
          Nat.mul_le_mul_left _ (by omega)
        have hmulK : 1160 * loadC.time ≤ 1160 * (BucketMemory.erase (costHeap D) point (shadowDB db) i).time :=
          Nat.mul_le_mul_left _ (by omega)
        have hrate : (S.rate + 25) + S.clearC * (S.spaceC + 1) + 1160 ≤ polyRate S := by dsimp [polyRate]; omega
        have hmulTot := Nat.mul_le_mul_right (BucketMemory.erase (costHeap D) point (shadowDB db) i).time hrate
        rw [Nat.add_mul, Nat.add_mul] at hmulTot
        rw [← hloadC_eq, hzeroE] at hwLoad
        rw [hb1Len, List.length_map]
        clear * - hcost1 hcost2 hcost4 hcost5 hcost7 hcost9 hcost11 hsortBnd hwClrBnd hwLoad
          hcredR hmulS hmulC hmulK hmulTot hlenLe h1L hzC_ge
        omega
      · intro k hk
        refine (htkeep k hk).trans ?_
        have hk14 : k ≠ 14 := by intro eq; subst eq; omega
        have hk2 : k ≠ 2 := by intro eq; subst eq; omega
        simp only [s11, Store.put, Function.update_of_ne (hi_ne hk14), hs10hi k, s9,
          Function.update_of_ne (hi_ne_embS S k ⟨0, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne hk2), hs8hi k, hs4_812 k hk]
    · -- CASE B: `¬ rebuildDue` (`hist < 2 * live'`) → `eraseDirect` (`S.delete`)!
      have hlt : hist < live' + live' := by
        have : ¬ 2 * live' ≤ hist := hdue; omega
      have hltR : (hist : ℝ) < (live' : ℝ) + (live' : ℝ) := by exact_mod_cast hlt
      have hbrDir : (Comparison.less (hi S 13) (hi S 14)).target s4 = some true := by
        simp only [Comparison.target, hs4_13, hs4_14, decide_eq_true hltR]; rfl
      obtain ⟨lRow, lRd, l4, l5⟩ := hrep1.lines i hline
      have hlkL : s4.heap.lookup (c.nodes.address (.line i)) = some lRow := by
        rw [hs4h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lRd)), lRd]
      let s5 := ((s4.put (embS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)).put
        (embS S ⟨1, by have := S.hregs; omega⟩) (.scalar (point i).1)).put
        (embS S ⟨2, by have := S.hregs; omega⟩) (.scalar (point i).2)
      have hev5 : (eraseDirectPrep S).exec s4 = some s5 := by
        simp [eraseDirectPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
          Function.update_of_ne (hi_ne_embS S 5 ⟨0, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne_embS S 5 ⟨1, by have := S.hregs; omega⟩),
          hs4_7, hs4_5, hlkL, l4, l5, s5]
      have step5 := ((eraseDirectPrep S).sound (hi S 15) hev5).1
      have hcost5 : (eraseDirectPrep S).cost ≤ 6 := by simp [eraseDirectPrep, ops, Script.cost]
      obtain ⟨hsplit1, hdisMR1, _, _⟩ := slot_split hrep1.fleet hrIn hdis1
      have hat5 : S.At (RegisterMap.gather (embS S) s5).heap r (m r).header (m r).state (m r).owned := by
        change S.At s4.heap r (m r).header (m r).state (m r).owned
        rw [hs4h]; exact slot_at_union hrep1.fleet hrIn
      have hs5h : (RegisterMap.gather (embS S) s5).heap = (m r).owned ∪ (dropKeys owned1 (m r).owned.keys ∪ frame) := by
        change s4.heap = _; rw [hs4h]; exact hsplit1
      have hne01 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨1, by have := S.hregs; omega⟩ := by
        intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
      have hne02 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
        intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
      have hne12 : embS S ⟨1, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
        intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
      obtain ⟨tS, ownedS', st', wDel, runDel, htSh, hdisS, hatS, hmodS, hptsS, hhistS, hpresS, hwDel⟩ :=
        S.delete_runs (RegisterMap.gather (embS S) s5) (m r).owned (dropKeys owned1 (m r).owned.keys ∪ frame)
          r (m r).header (m r).state (point i) hs5h hdisMR1 hat5 (hpU.symm ▸ hmemPt)
          (by simp [RegisterMap.gather, s5, Store.put, hne02, hne01])
          (by simp [RegisterMap.gather, s5, Store.put, hne12])
          (by simp [RegisterMap.gather, s5, Store.put])
      have runDelL := RegisterMap.runs S.delete (embS S) s5.reg runDel
      rw [RegisterMap.store_gather] at runDelL
      let t := RegisterMap.store (embS S) s5.reg tS
      obtain ⟨hatOwn', hdisRest', hdisOF'⟩ := slot_drop_frame hrep1.fleet hrIn hdis1 hdisS (htSh ▸ hatS)
      have hmodFinal : S.model st' = (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.heap := by
        simp only [SecondaryStore.erase, hdue, ↓reduceIte]; rw [hmodS, hmU]
      have hptsFinal : S.points st' =
          Columns.Dictionary.contents (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.members := by
        simp only [SecondaryStore.erase, hdue, ↓reduceIte]; rw [hptsS, hpU, hcontE]; rfl
      have hhistFinal : S.history st' = (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.epoch.history := by
        simp only [SecondaryStore.erase, hdue, ↓reduceIte, Rebuild.Epoch.delete]; rw [hhistS, hhU]; rfl
      obtain ⟨hrep', hcred', hnf', hkept'⟩ := hrep1.after_slot huLive hdisRest' hatOwn' hpresS hmodFinal hptsFinal hhistFinal
      let owned' := ownedS' ∪ dropKeys owned1 (m r).owned.keys
      let m' := Function.update m r ⟨(m r).header, st', ownedS'⟩
      have hcapEq : fleetCap resSet m' = fleetCap resSet m := by
        have := fleetCap_update (m := m) hrIn ⟨(m r).header, st', ownedS'⟩
        simp only [hhistS] at this; dsimp only [m', r] at this ⊢; omega
      have hpeakDel : S.spaceC * (1 + S.history (m r).state) + (dropKeys owned1 (m r).owned.keys ∪ frame).keys.card ≤
          frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
        have hsp := slot_peak_le hrep1 hrIn hdis1 ⟨(m r).header, st', ownedS'⟩
        simp only [hhistS, hnf1] at hsp
        have hcap' : fleetCap resSet (Function.update m (page u) ⟨(m r).header, st', ownedS'⟩) = fleetCap resSet m := hcapEq
        rw [hcap'] at hsp; exact hsp
      have hdirRun := Routine.seq_runs (hi S 15) step5 runDelL
      have hliveRun := Routine.seq_runs (hi S 15) step2
        (Routine.seq_runs (hi S 15) runRegL
          (Routine.seq_runs (hi S 15) step4 (Routine.branch_runs (Q := eraseRebuild S) hbrDir hdirRun)))
      have hwhole := Routine.seq_runs (hi S 15) step1 (Routine.branch_runs (P := Routine.skip (R S) 12) hbrLive hliveRun)
      have hzC_ge : D hist + logBudget (hist + 1) + 5 ≤
          (BucketMemory.erase (costHeap D) point (shadowDB db) i).time := by
        simp only [BucketMemory.erase, shadowDB, shadowStore, hown, SecondaryStore.erase, hdue, ↓reduceIte]
        have hd : ((costHeap D).delete (Columns.Dictionary.contents (db.heaps u).members, (db.heaps u).epoch.history)
            (point i)).time = D hist + logBudget (hist + 1) + 1 := rfl
        rw [hd]; omega
      refine ⟨t, owned', m', _,
        hwhole.mono le_rfl (by
          have h2s : s2.size = s1.size := rfl
          have h4s : s4.size = s3.size := rfl
          have h5s : s5.size = s4.size := rfl
          have hregG : (RegisterMap.gather (embReg S) s2).size = s2.size := rfl
          simp only [Option.elim_some]
          omega),
        by change tS.heap = _; rw [htSh, Finmap.union_assoc], hdisOF',
        by simpa [BucketMemory.erase, hown] using hrep', hnf'.trans hnf1, hkept1.trans hkept', hcapEq.le, ?_, ?_⟩
      · have hposC : 1 ≤ (BucketMemory.erase (costHeap D) point (shadowDB db) i).time := by omega
        have hhU' : S.history (m r).state = hist := hhU
        have hcredR : fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit st' := hcred'
        have hdelC : D (S.history (m r).state) + logBudget (S.history (m r).state + 1) ≤
            (BucketMemory.erase (costHeap D) point (shadowDB db) i).time := by rw [hhU']; omega
        have hmulR : S.rate * (D (S.history (m r).state) + logBudget (S.history (m r).state + 1)) ≤
            S.rate * (BucketMemory.erase (costHeap D) point (shadowDB db) i).time :=
          Nat.mul_le_mul_left _ hdelC
        have hmulK : 220 ≤ 220 * (BucketMemory.erase (costHeap D) point (shadowDB db) i).time := by omega
        have hrate : S.rate + 220 ≤ polyRate S := by dsimp [polyRate]; omega
        have hmulTot := Nat.mul_le_mul_right (BucketMemory.erase (costHeap D) point (shadowDB db) i).time hrate
        rw [Nat.add_mul] at hmulTot
        omega
      · intro k hk
        have htOut : t.reg (hi S k) = s5.reg (hi S k) :=
          RegisterMap.outside (embS S) s5.reg tS.reg (fun j => (hi_ne_embS S k j).symm)
        rw [htOut]
        simp only [s5, Store.put,
          Function.update_of_ne (hi_ne_embS S k ⟨2, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne_embS S k ⟨1, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne_embS S k ⟨0, by have := S.hregs; omega⟩), hs4_812 k hk]

end BucketOps

end DCH.Unified.Bootstrap.PolyFleet
