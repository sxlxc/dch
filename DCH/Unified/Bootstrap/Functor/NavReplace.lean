module

public import DCH.Unified.Bootstrap.Functor.NavTree
public import DCH.Unified.Bootstrap.PolyNavZipper
import all DCH.Unified.Bootstrap.PolyNavZipper
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNavZipper
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open Cslib.Algorithms.Lean
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open DCH.IntervalTree.BTree (Growth)
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyNav
open DCH.Unified.Bootstrap.PolyNavSplit
open DCH.Unified.Bootstrap.PolyNavAlloc
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem SafeStruct.replace_node {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned owned' resSet lineSet slot
      nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    (hs : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    {u : ℕ} (hu : u ∈ liveNodes) (newSlot : PageSlot)
    (hpgOldSub : (pgSlot u).rows.keys ⊆ owned.keys)
    (hpgNewDisjRest : Disjoint newSlot.rows.keys (owned.keys \ (pgSlot u).rows.keys))
    (hkeys' : owned'.keys = newSlot.rows.keys ∪ (owned.keys \ (pgSlot u).rows.keys))
    (hout : ∀ x ∈ owned.keys \ (pgSlot u).rows.keys,
      x ≠ addr u → x ≠ loExt u → x ≠ hiExt u → owned'.lookup x = owned.lookup x)
    (hkeepR : ∀ rRow, owned.lookup (addr u) = some rRow →
      ∃ rRow', owned'.lookup (addr u) = some rRow' ∧
        rRow' 1 = rRow 1 ∧ rRow' 2 = rRow 2 ∧ rRow' 10 = rRow 10)
    (hclosed' : ∀ j row, owned'.lookup j = some row → j ∉ fleetKeys resSet slot →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a →
        a ∈ owned'.keys \ fleetKeys resSet slot ∨ (∃ s ∈ resSet, a = (slot s).header)) :
    let pgSlot' := Function.update pgSlot u newSlot
    SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes ∧
    nonFleet owned' resSet slot + (pgSlot u).rows.keys.card =
      nonFleet owned resSet slot + newSlot.rows.keys.card := by
  intro pgSlot'
  have hpgOldInStruct : (pgSlot u).rows.keys ⊆
      navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, Finset.mem_union_right _ hx⟩))
  have hpgOldDisjFl : Disjoint (pgSlot u).rows.keys (fleetKeys resSet slot) :=
    hs.structDisjFleet.mono_left hpgOldInStruct
  have hflSubRest : fleetKeys resSet slot ⊆ owned.keys \ (pgSlot u).rows.keys := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hs.bkt.fleet.keys_sub hx, fun h => Finset.disjoint_left.mp hpgOldDisjFl h hx⟩
  have hpgNewDisjFl : Disjoint newSlot.rows.keys (fleetKeys resSet slot) :=
    hpgNewDisjRest.mono_right hflSubRest
  have h3InStruct : ({addr u, loExt u, hiExt u} : Finset ℕ) ⊆
      navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet := fun x hx =>
    Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, Finset.mem_union_left _ hx⟩))
  have h3InRest : ({addr u, loExt u, hiExt u} : Finset ℕ) ⊆ owned.keys \ (pgSlot u).rows.keys := by
    intro x hx
    have hxSt := h3InStruct hx
    have hxO : x ∈ owned.keys := by
      have : x ∈ owned.keys \ fleetKeys resSet slot := hs.ownedPartition.symm ▸ Finset.mem_union_right _ hxSt
      exact (Finset.mem_sdiff.mp this).1
    exact Finset.mem_sdiff.mpr ⟨hxO, fun h => Finset.disjoint_left.mp (hs.nodePageDisjHdr u hu) hx h⟩
  have hkeepOutside : ∀ x ∈ owned.keys \ (pgSlot u).rows.keys,
      x ∉ ({addr u, loExt u, hiExt u} : Finset ℕ) → owned'.lookup x = owned.lookup x := by
    intro x hx h3
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h3
    exact hout x hx h3.1 h3.2.1 h3.2.2
  have hkeepReg : ∀ k ref, ref ∈ c.nodes.live →
      owned'.lookup (Registry.Native.loc c k ref) = owned.lookup (Registry.Native.loc c k ref) := by
    intro k ref href
    have hnotU := hs.nodeDisjReg u hu k ref href
    unfold nodeOwnKeys at hnotU
    simp only [Finset.mem_union, not_or] at hnotU
    exact hkeepOutside _ (Finset.mem_sdiff.mpr ⟨hs.bkt.regIn k ref href, hnotU.2⟩) hnotU.1
  have hkeepFl : ∀ i ∈ fleetKeys resSet slot, owned'.lookup i = owned.lookup i := by
    intro i hi
    have hnot3 : i ∉ ({addr u, loExt u, hiExt u} : Finset ℕ) := fun h =>
      Finset.disjoint_left.mp hs.structDisjFleet (h3InStruct h) hi
    exact hkeepOutside i (hflSubRest hi) hnot3
  have hkeepRes : ∀ r ∈ resSet, ∀ rRow, owned.lookup r = some rRow →
      ∃ rRow', owned'.lookup r = some rRow' ∧ rRow' 1 = rRow 1 ∧ rRow' 2 = rRow 2 := by
    intro r hr rRow rd
    by_cases hru : r = addr u
    · subst hru
      obtain ⟨rRow', rd', h1, h2, _⟩ := hkeepR rRow rd
      exact ⟨rRow', rd', h1, h2⟩
    · rw [hs.resEq] at hr
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
      have hvL := List.mem_toFinset.mp hv
      have hvu : v ≠ u := fun eq => hru (congrArg addr eq)
      have hnotOwnU : addr v ∉ nodeOwnKeys addr loExt hiExt pgSlot u := fun hm =>
        Finset.disjoint_left.mp (hs.nodeOwnDisj v hvL u hu hvu) (by simp [nodeOwnKeys]) hm
      unfold nodeOwnKeys at hnotOwnU
      simp only [Finset.mem_union, not_or] at hnotOwnU
      exact ⟨rRow, (hkeepOutside _ (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, hnotOwnU.2⟩) hnotOwnU.1).trans rd,
        rfl, rfl⟩
  have hbkt' := SafeBuckets.replace_nonFleet hs.bkt hkeepReg hkeepFl hkeepRes hclosed'
  have hpartNoFl : owned'.keys \ fleetKeys resSet slot =
      newSlot.rows.keys ∪ ((owned.keys \ fleetKeys resSet slot) \ (pgSlot u).rows.keys) := by
    ext x; simp only [hkeys', Finset.mem_sdiff, Finset.mem_union]
    constructor
    · rintro ⟨hNew | ⟨hO, hNO⟩, hNF⟩
      · exact .inl hNew
      · exact .inr ⟨⟨hO, hNF⟩, hNO⟩
    · rintro (hNew | ⟨⟨hO, hNF⟩, hNO⟩)
      · exact ⟨.inl hNew, fun hF => Finset.disjoint_left.mp hpgNewDisjFl hNew hF⟩
      · exact ⟨.inr ⟨hO, hNO⟩, hNF⟩
  have hpgOldDisjOther : ∀ x,
      x ∈ tickets.keys ∪
        ((liveNodes.toFinset.erase u).biUnion (nodeOwnKeys addr loExt hiExt pgSlot) ∪
          {addr u, loExt u, hiExt u} ∪
          lineSet.biUnion (fun i => {loBnd i, hiBnd i}) ∪
          c.nodes.live.biUnion (fun ref =>
            {c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref})) →
      x ∉ (pgSlot u).rows.keys := by
    intro x hx hpg
    rcases Finset.mem_union.mp hx with hTk | hRest
    · exact Finset.disjoint_left.mp hs.ticketsDisjStruct hTk (hpgOldInStruct hpg)
    · rcases Finset.mem_union.mp hRest with hRest2 | hReg
      · rcases Finset.mem_union.mp hRest2 with hNodes | hBnd
        · rcases Finset.mem_union.mp hNodes with hOther | h3
          · obtain ⟨v, hv, hvOwn⟩ := Finset.mem_biUnion.mp hOther
            obtain ⟨hvu, hvM⟩ := Finset.mem_erase.mp hv
            exact Finset.disjoint_left.mp (hs.nodeOwnDisj v (List.mem_toFinset.mp hvM) u hu hvu)
              hvOwn (Finset.mem_union_right _ hpg)
          · exact Finset.disjoint_left.mp (hs.nodePageDisjHdr u hu) h3 hpg
        · obtain ⟨i, hi, hiB⟩ := Finset.mem_biUnion.mp hBnd
          exact Finset.disjoint_left.mp (hs.nodeDisjBnd u hu i hi) (Finset.mem_union_right _ hpg) hiB
      · obtain ⟨ref, href, hloc⟩ := Finset.mem_biUnion.mp hReg
        simp only [Finset.mem_insert, Finset.mem_singleton] at hloc
        rcases hloc with rfl | rfl | rfl | rfl
        · exact hs.nodeDisjReg u hu none ref href (Finset.mem_union_right _ hpg)
        · exact hs.nodeDisjReg u hu (some .actual) ref href (Finset.mem_union_right _ hpg)
        · exact hs.nodeDisjReg u hu (some .canonical) ref href (Finset.mem_union_right _ hpg)
        · exact hs.nodeDisjReg u hu (some .settled) ref href (Finset.mem_union_right _ hpg)
  have hstructDecomp : ∀ (ps : ℕ → PageSlot),
      (∀ v ≠ u, ps v = pgSlot v) →
      navStructKeys c addr loExt hiExt loBnd hiBnd ps liveNodes lineSet =
        (ps u).rows.keys ∪
        ((liveNodes.toFinset.erase u).biUnion (nodeOwnKeys addr loExt hiExt pgSlot) ∪
          {addr u, loExt u, hiExt u} ∪
          lineSet.biUnion (fun i => {loBnd i, hiBnd i}) ∪
          c.nodes.live.biUnion (fun ref =>
            {c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref})) := by
    intro ps hps
    have hbi : liveNodes.toFinset.biUnion (nodeOwnKeys addr loExt hiExt ps) =
        nodeOwnKeys addr loExt hiExt ps u ∪
        (liveNodes.toFinset.erase u).biUnion (nodeOwnKeys addr loExt hiExt pgSlot) := by
      have huIn : u ∈ liveNodes.toFinset := List.mem_toFinset.mpr hu
      rw [← Finset.insert_erase huIn, Finset.biUnion_insert]
      congr 1; refine Finset.biUnion_congr ?_ fun v hv => ?_
      · exact (Finset.erase_insert (Finset.notMem_erase u _)).symm
      · have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
        simp [nodeOwnKeys, hps v hvu]
    unfold navStructKeys
    rw [hbi]; unfold nodeOwnKeys
    ext x; simp only [Finset.mem_union]
    constructor
    · rintro ((((h3 | hPg) | hOth) | hBnd) | hReg)
      · exact .inr (.inl (.inl (.inr h3)))
      · exact .inl hPg
      · exact .inr (.inl (.inl (.inl hOth)))
      · exact .inr (.inl (.inr hBnd))
      · exact .inr (.inr hReg)
    · rintro (hPg | (((hOth | h3) | hBnd) | hReg))
      · exact .inl (.inl (.inl (.inr hPg)))
      · exact .inl (.inl (.inr hOth))
      · exact .inl (.inl (.inl (.inl h3)))
      · exact .inl (.inr hBnd)
      · exact .inr hReg
  have hpart' : owned'.keys \ fleetKeys resSet slot =
      tickets.keys ∪ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot' liveNodes lineSet := by
    rw [hpartNoFl, hs.ownedPartition,
      hstructDecomp pgSlot (fun _ _ => rfl),
      hstructDecomp pgSlot' (fun v hv => Function.update_of_ne hv ..)]
    simp only [pgSlot', Function.update_self]
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hNew | ⟨hTk | (hOld | hOth), hNotOld⟩)
      · exact .inr (.inl hNew)
      · exact .inl hTk
      · exact (hNotOld hOld).elim
      · exact .inr (.inr hOth)
    · rintro (hTk | (hNew | hOth))
      · exact .inr ⟨.inl hTk, hpgOldDisjOther x (Finset.mem_union_left _ hTk)⟩
      · exact .inl hNew
      · exact .inr ⟨.inr (.inr hOth), hpgOldDisjOther x (Finset.mem_union_right _ (by simpa only [Finset.mem_union] using hOth))⟩
  have hpgNewNotOth : ∀ x,
      x ∈ tickets.keys ∪
        ((liveNodes.toFinset.erase u).biUnion (nodeOwnKeys addr loExt hiExt pgSlot) ∪
          {addr u, loExt u, hiExt u} ∪
          lineSet.biUnion (fun i => {loBnd i, hiBnd i}) ∪
          c.nodes.live.biUnion (fun ref =>
            {c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref})) →
      x ∉ newSlot.rows.keys := by
    intro x hx hNew
    have hxO : x ∈ owned.keys := by
      have : x ∈ owned.keys \ fleetKeys resSet slot := by
        rw [hs.ownedPartition, hstructDecomp pgSlot (fun _ _ => rfl)]
        rcases Finset.mem_union.mp hx with h1 | h2
        · exact Finset.mem_union_left _ h1
        · exact Finset.mem_union_right _ (Finset.mem_union_right _ h2)
      exact (Finset.mem_sdiff.mp this).1
    exact Finset.disjoint_left.mp hpgNewDisjRest hNew (Finset.mem_sdiff.mpr ⟨hxO, hpgOldDisjOther x hx⟩)
  have hnfEq : nonFleet owned' resSet slot + (pgSlot u).rows.keys.card =
      nonFleet owned resSet slot + newSlot.rows.keys.card := by
    unfold nonFleet
    rw [hpartNoFl, Finset.card_union_of_disjoint (hpgNewDisjRest.mono_right (fun x hx => by
      have ⟨h1, h2⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, h2⟩))]
    have hsub : (pgSlot u).rows.keys ⊆ owned.keys \ fleetKeys resSet slot := fun x hx =>
      Finset.mem_sdiff.mpr ⟨hpgOldSub hx, fun hF => Finset.disjoint_left.mp hpgOldDisjFl hx hF⟩
    have hc := Finset.card_sdiff_add_card_eq_card hsub
    omega
  refine ⟨⟨hbkt', hs.resEq, hs.liveHeads, hs.liveLines, ?_, hs.ticketsDisjFleet, ?_, ?_, hpart',
      ?_, ?_, ?_, hs.bndDisj, hs.bndDistinct, ?_, hs.bndDisjReg, ?_,
      hs.nodeOrderPerm, ?_, hs.nodeArHead, hs.lineOrderPerm, ?_, hs.lineArHead, hs.freshEmpty⟩, hnfEq⟩
  · intro i row rd
    have hiTk : i ∈ tickets.keys := Finmap.mem_of_lookup_eq_some rd
    have hiNotU : i ∉ ({addr u, loExt u, hiExt u} : Finset ℕ) := fun h =>
      Finset.disjoint_left.mp hs.ticketsDisjStruct hiTk (h3InStruct h)
    have hiNotPg : i ∉ (pgSlot u).rows.keys := hpgOldDisjOther i (Finset.mem_union_left _ hiTk)
    exact (hkeepOutside i (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some (hs.ticketsSub i row rd), hiNotPg⟩) hiNotU).trans
      (hs.ticketsSub i row rd)
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [hstructDecomp pgSlot' (fun v hv => Function.update_of_ne hv ..)] at hx2
    simp only [pgSlot', Function.update_self] at hx2
    rcases Finset.mem_union.mp hx2 with hNew | hOth
    · exact hpgNewNotOth x (Finset.mem_union_left _ hx1) hNew
    · have : x ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet := by
        rw [hstructDecomp pgSlot (fun _ _ => rfl)]; exact Finset.mem_union_right _ hOth
      exact Finset.disjoint_left.mp hs.ticketsDisjStruct hx1 this
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    have : x ∈ owned'.keys \ fleetKeys resSet slot := hpart'.symm ▸ Finset.mem_union_right _ hx1
    exact (Finset.mem_sdiff.mp this).2 hx2
  · intro v1 hv1 v2 hv2 hne
    by_cases h1 : v1 = u
    · subst h1
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hx2' : x ∈ nodeOwnKeys addr loExt hiExt pgSlot v2 := by
        simpa [nodeOwnKeys, pgSlot', Function.update_of_ne hne.symm] using hx2
      simp only [nodeOwnKeys, pgSlot', Function.update_self, Finset.mem_union] at hx1
      rcases hx1 with h3 | hNew
      · exact Finset.disjoint_left.mp (hs.nodeOwnDisj v1 hv1 v2 hv2 hne) (Finset.mem_union_left _ h3) hx2'
      · exact hpgNewNotOth x (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v2, Finset.mem_erase.mpr ⟨hne.symm, List.mem_toFinset.mpr hv2⟩,
            hx2'⟩))))) hNew
    · by_cases h2 : v2 = u
      · subst h2
        rw [Finset.disjoint_left]; intro x hx1 hx2
        have hx1' : x ∈ nodeOwnKeys addr loExt hiExt pgSlot v1 := by
          simpa [nodeOwnKeys, pgSlot', Function.update_of_ne h1] using hx1
        simp only [nodeOwnKeys, pgSlot', Function.update_self, Finset.mem_union] at hx2
        rcases hx2 with h3 | hNew
        · exact Finset.disjoint_left.mp (hs.nodeOwnDisj v1 hv1 v2 hv2 hne) hx1' (Finset.mem_union_left _ h3)
        · exact hpgNewNotOth x (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨v1, Finset.mem_erase.mpr ⟨h1, List.mem_toFinset.mpr hv1⟩,
              hx1'⟩))))) hNew
      · simp only [nodeOwnKeys, pgSlot', Function.update_of_ne h1, Function.update_of_ne h2]
        exact hs.nodeOwnDisj v1 hv1 v2 hv2 hne
  · intro v hv
    by_cases hvu : v = u
    · subst hvu; simp only [pgSlot', Function.update_self]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hpgNewNotOth x (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hx1)))) hx2
    · simp only [pgSlot', Function.update_of_ne hvu]; exact hs.nodePageDisjHdr v hv
  · intro v hv i hi
    by_cases hvu : v = u
    · subst hvu; simp only [nodeOwnKeys, pgSlot', Function.update_self]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      rcases Finset.mem_union.mp hx1 with h3 | hNew
      · exact Finset.disjoint_left.mp (hs.nodeDisjBnd v hv i hi) (Finset.mem_union_left _ h3) hx2
      · exact hpgNewNotOth x (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, hi, hx2⟩)))) hNew
    · simp only [nodeOwnKeys, pgSlot', Function.update_of_ne hvu]; exact hs.nodeDisjBnd v hv i hi
  · intro v hv k ref href
    by_cases hvu : v = u
    · subst hvu; simp only [nodeOwnKeys, pgSlot', Function.update_self, Finset.mem_union, not_or]
      refine ⟨fun h3 => hs.nodeDisjReg v hv k ref href (Finset.mem_union_left _ h3), fun hNew => ?_⟩
      exact hpgNewNotOth (Registry.Native.loc c k ref)
        (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨ref, href, by
          cases k with
          | none => simp [Registry.Native.loc]
          | some l => cases l <;> simp [Registry.Native.loc]⟩)))
        hNew
    · simp only [nodeOwnKeys, pgSlot', Function.update_of_ne hvu]; exact hs.nodeDisjReg v hv k ref href
  · intro i hi
    obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, hpt, ⟨tkRow, tkRd, tk6⟩⟩ := hs.lineBounds i hi
    have hnotU_lo : loBnd i ∉ nodeOwnKeys addr loExt hiExt pgSlot u := fun hm =>
      Finset.disjoint_left.mp (hs.nodeDisjBnd u hu i hi) hm (by simp)
    have hnotU_hi : hiBnd i ∉ nodeOwnKeys addr loExt hiExt pgSlot u := fun hm =>
      Finset.disjoint_left.mp (hs.nodeDisjBnd u hu i hi) hm (by simp)
    unfold nodeOwnKeys at hnotU_lo hnotU_hi
    simp only [Finset.mem_union, not_or] at hnotU_lo hnotU_hi
    have hloOwn : loBnd i ∈ owned.keys := by obtain ⟨r, rd, _⟩ := hloB; exact Finmap.mem_of_lookup_eq_some rd
    have hhiOwn : hiBnd i ∈ owned.keys := by obtain ⟨r, rd, _⟩ := hhiB; exact Finmap.mem_of_lookup_eq_some rd
    have htkMem : tkAddr i ∈ tickets.keys := by obtain ⟨r, rd, _⟩ := hpt; exact Finmap.mem_of_lookup_eq_some rd
    have htkNot3 : tkAddr i ∉ ({addr u, loExt u, hiExt u} : Finset ℕ) := fun h =>
      Finset.disjoint_left.mp hs.ticketsDisjStruct htkMem (h3InStruct h)
    have htkNotPg : tkAddr i ∉ (pgSlot u).rows.keys := hpgOldDisjOther _ (Finset.mem_union_left _ htkMem)
    exact ⟨⟨lRow, (hkeepReg none (.line i) ((hs.liveLines i).mpr hi)).trans lRd, l6, l7⟩,
      hloB.mono (hkeepOutside _ (Finset.mem_sdiff.mpr ⟨hloOwn, hnotU_lo.2⟩) hnotU_lo.1),
      hhiB.mono (hkeepOutside _ (Finset.mem_sdiff.mpr ⟨hhiOwn, hnotU_hi.2⟩) hnotU_hi.1),
      hpt, ⟨tkRow, (hkeepOutside _ (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some tkRd, htkNotPg⟩) htkNot3).trans tkRd, tk6⟩⟩
  · have hsp : ∀ xs : List ℕ,
        (∀ x ∈ xs, ∀ r, owned.lookup x = some r → ∃ r', owned'.lookup x = some r' ∧ r' 10 = r 10) →
        Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x xs' ih =>
        intro h10 ⟨⟨r, rd, hnext⟩, tail⟩
        obtain ⟨r', rd', e10⟩ := h10 x List.mem_cons_self r rd
        exact ⟨⟨r', rd', e10.trans hnext⟩, ih (fun y hy => h10 y (List.mem_cons_of_mem _ hy)) tail⟩
    refine hsp _ (fun x hx r rd => ?_) hs.nodeSpine
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have hvL := List.mem_toFinset.mp (hs.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hv)
    by_cases hvu : v = u
    · subst hvu
      obtain ⟨r', rd', _, _, e10⟩ := hkeepR r rd
      exact ⟨r', rd', e10⟩
    · have hnotOwnU : addr v ∉ nodeOwnKeys addr loExt hiExt pgSlot u := fun hm =>
        Finset.disjoint_left.mp (hs.nodeOwnDisj v hvL u hu hvu) (by simp [nodeOwnKeys]) hm
      unfold nodeOwnKeys at hnotOwnU; simp only [Finset.mem_union, not_or] at hnotOwnU
      exact ⟨r, (hkeepOutside _ (Finset.mem_sdiff.mpr ⟨Finmap.mem_of_lookup_eq_some rd, hnotOwnU.2⟩) hnotOwnU.1).trans rd, rfl⟩
  · have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, owned'.lookup x = owned.lookup x) →
        Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x xs' ih =>
        intro h10 ⟨⟨r, rd, hnext⟩, tail⟩
        exact ⟨⟨r, (h10 x List.mem_cons_self).trans rd, hnext⟩, ih (fun y hy => h10 y (List.mem_cons_of_mem _ hy)) tail⟩
    refine hsp _ (fun x hx => ?_) hs.lineSpine
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hiL := hs.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi
    exact hkeepReg none (.line i) ((hs.liveLines i).mpr hiL)

end DCH.Unified.Bootstrap.PolyNavZipper
