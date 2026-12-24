module

public import DCH.Unified.Bootstrap.Functor.NavReplace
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


theorem SafeStruct.add_node {S : PhysSecondary hp X}
    {c c' : Registry.Native.Directory} {e : Registry.Native.Extra}
    {addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ}
    {pgSlot : ℕ → PageSlot} {point : ℕ → Point} {tag : Point → ℕ}
    {tickets ownedOld pgNew ownedR regRows owned' : Rows 12}
    {resSet lineSet : Finset ℕ} {slot : ℕ → Slot S}
    {nodeArW lineArW : Word} {nodeOrder lineOrder : List ℕ}
    {db : BucketMemory.State V} {bounds : RecordKeys.Bounds} {liveNodes : List ℕ}
    (hs : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets ownedOld
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    {uNew r loE hiE aHdr : ℕ} (newPgSlot : PageSlot)
    (hpgRowsEq : newPgSlot.rows = pgNew)
    (huFresh : uNew ∉ liveNodes)
    (hpgDisOld : pgNew.Disjoint ownedOld)
    (hrNotMid : r ∉ (pgNew ∪ ownedOld).keys)
    (hloNotMid : loE ∉ (pgNew ∪ ownedOld).keys)
    (hhiNotMid : hiE ∉ (pgNew ∪ ownedOld).keys)
    (hrNeLo : r ≠ loE) (hrNeHi : r ≠ hiE) (hloNeHi : loE ≠ hiE)
    (hownRKeys : ownedR.keys = {aHdr}) (hownRDisMid : ownedR.Disjoint (pgNew ∪ ownedOld))
    (haNeR : aHdr ≠ r) (haNeLo : aHdr ≠ loE) (haNeHi : aHdr ≠ hiE)
    (hregDisMid : regRows.Disjoint (pgNew ∪ ownedOld)) (hregDisOwnR : regRows.Disjoint ownedR)
    (hrNotReg : r ∉ regRows.keys) (hloNotReg : loE ∉ regRows.keys) (hhiNotReg : hiE ∉ regRows.keys)
    (hc'Live : c'.nodes.live = insert (.head uNew) c.nodes.live)
    (hc'Stable : ∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c' k ref = Registry.Native.loc c k ref)
    (hregCells : regRows.keys = ({c'.nodes.address (.head uNew), c'.link .actual (.head uNew),
      c'.link .canonical (.head uNew), c'.link .settled (.head uNew)} : Finset ℕ))
    (hown'Keys : owned'.keys = insert r (insert loE (insert hiE (ownedR.keys ∪ (regRows.keys ∪ (pgNew ∪ ownedOld).keys)))))
    (hown'Old : ∀ j ∈ (pgNew ∪ ownedOld).keys, owned'.lookup j = (pgNew ∪ ownedOld).lookup j)
    (hr10 : ∃ rRow, owned'.lookup r = some rRow ∧ rRow 10 = nodeArW)
    (hbkt' : SafeBuckets S c' (Registry.Native.moreExtra e (.head uNew)) (Function.update addr uNew r) point
      owned' (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) db) :
    SafeStruct S c' (Registry.Native.moreExtra e (.head uNew))
      (Function.update addr uNew r) (Function.update loExt uNew loE) (Function.update hiExt uNew hiE)
      loBnd hiBnd tkAddr (Function.update pgSlot uNew newPgSlot) point tag tickets owned'
      (insert r resSet) lineSet (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩)
      (.ptr r) lineArW (uNew :: nodeOrder) lineOrder db bounds (uNew :: liveNodes) := by
  let addr' := Function.update addr uNew r
  let loExt' := Function.update loExt uNew loE
  let hiExt' := Function.update hiExt uNew hiE
  let pgSlot' := Function.update pgSlot uNew newPgSlot
  let slot' := Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩
  have hmidKeys : (pgNew ∪ ownedOld).keys = pgNew.keys ∪ ownedOld.keys := Finmap.keys_union ..
  have hrNotOld : r ∉ ownedOld.keys := fun hm => hrNotMid (hmidKeys ▸ Finset.mem_union_right _ hm)
  have hloNotOld : loE ∉ ownedOld.keys := fun hm => hloNotMid (hmidKeys ▸ Finset.mem_union_right _ hm)
  have hhiNotOld : hiE ∉ ownedOld.keys := fun hm => hhiNotMid (hmidKeys ▸ Finset.mem_union_right _ hm)
  have hrNotPg : r ∉ pgNew.keys := fun hm => hrNotMid (hmidKeys ▸ Finset.mem_union_left _ hm)
  have hloNotPg : loE ∉ pgNew.keys := fun hm => hloNotMid (hmidKeys ▸ Finset.mem_union_left _ hm)
  have hhiNotPg : hiE ∉ pgNew.keys := fun hm => hhiNotMid (hmidKeys ▸ Finset.mem_union_left _ hm)
  have hownRDisOld : ownedR.Disjoint ownedOld := fun x h1 h2 => hownRDisMid x h1 (Finmap.mem_union.mpr (.inr h2))
  have hownRDisPg : ownedR.Disjoint pgNew := fun x h1 h2 => hownRDisMid x h1 (Finmap.mem_union.mpr (.inl h2))
  have hregDisOld : regRows.Disjoint ownedOld := fun x h1 h2 => hregDisMid x h1 (Finmap.mem_union.mpr (.inr h2))
  have hregDisPg : regRows.Disjoint pgNew := fun x h1 h2 => hregDisMid x h1 (Finmap.mem_union.mpr (.inl h2))
  have hrNotRes : r ∉ resSet := fun hm => by
    obtain ⟨_, _, ⟨sRow, sRd, _⟩, _⟩ := S.header_mem (hs.bkt.fleet.slots r hm)
    exact hrNotOld (Finmap.mem_of_lookup_eq_some sRd)
  have hflKeys' : fleetKeys (insert r resSet) slot' = ownedR.keys ∪ fleetKeys resSet slot := by
    unfold fleetKeys; rw [Finset.biUnion_insert]; simp only [slot', Function.update_self]
    congr 1; refine Finset.biUnion_congr rfl fun s0 hs0 => ?_
    have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hs0)
    simp [Function.update_of_ne hne]
  have hlookupOld : ∀ j ∈ ownedOld.keys, owned'.lookup j = ownedOld.lookup j := fun j hj =>
    (hown'Old j (hmidKeys ▸ Finset.mem_union_right _ hj)).trans
      (Finmap.lookup_union_right (fun hm => hpgDisOld j hm (Finmap.mem_keys.mp hj)))
  have hresEq' : insert r resSet = (uNew :: liveNodes).toFinset.image addr' := by
    rw [List.toFinset_cons, Finset.image_insert]; simp only [addr', Function.update_self]
    rw [hs.resEq]; congr 1
    refine Finset.image_congr fun v hv => ?_
    have hne : v ≠ uNew := fun eq => huFresh (eq ▸ List.mem_toFinset.mp hv)
    simp [Function.update_of_ne hne]
  have hliveHeads' : ∀ u, Incidence.Ref.head u ∈ c'.nodes.live ↔ u ∈ uNew :: liveNodes := fun u => by
    rw [hc'Live, Finset.mem_insert, List.mem_cons]
    constructor
    · rintro (h | h)
      · cases h; exact .inl rfl
      · exact .inr ((hs.liveHeads u).mp h)
    · rintro (rfl | h)
      · exact .inl rfl
      · exact .inr ((hs.liveHeads u).mpr h)
  have hliveLines' : ∀ i, Incidence.Ref.line i ∈ c'.nodes.live ↔ i ∈ lineSet := fun i => by
    rw [hc'Live, Finset.mem_insert]
    exact ⟨fun h => (hs.liveLines i).mp (h.resolve_left (by simp)), fun h => .inr ((hs.liveLines i).mpr h)⟩
  have hstructNew :
      navStructKeys c' addr' loExt' hiExt' loBnd hiBnd pgSlot' (uNew :: liveNodes) lineSet =
      insert r (insert loE (insert hiE (pgNew.keys ∪ (regRows.keys ∪
        navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet)))) := by
    have hbiNodes : (uNew :: liveNodes).toFinset.biUnion (nodeOwnKeys addr' loExt' hiExt' pgSlot') =
        ({r, loE, hiE} ∪ pgNew.keys) ∪ liveNodes.toFinset.biUnion (nodeOwnKeys addr loExt hiExt pgSlot) := by
      rw [List.toFinset_cons, Finset.biUnion_insert]
      congr 1
      · simp [nodeOwnKeys, addr', loExt', hiExt', pgSlot', hpgRowsEq]
      · refine Finset.biUnion_congr rfl fun v hv => ?_
        have hne : v ≠ uNew := fun eq => huFresh (eq ▸ List.mem_toFinset.mp hv)
        simp [nodeOwnKeys, addr', loExt', hiExt', pgSlot', Function.update_of_ne hne]
    have hbiReg : c'.nodes.live.biUnion (fun ref =>
        ({c'.nodes.address ref, c'.link .actual ref, c'.link .canonical ref, c'.link .settled ref} : Finset ℕ)) =
        regRows.keys ∪ c.nodes.live.biUnion (fun ref =>
        ({c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref} : Finset ℕ)) := by
      rw [hc'Live, Finset.biUnion_insert, hregCells]
      congr 1; refine Finset.biUnion_congr rfl fun ref href => ?_
      have h0 := hc'Stable none ref href
      have h1 := hc'Stable (some .actual) ref href
      have h2 := hc'Stable (some .canonical) ref href
      have h3 := hc'Stable (some .settled) ref href
      change c'.nodes.address ref = c.nodes.address ref at h0
      change c'.link .actual ref = c.link .actual ref at h1
      change c'.link .canonical ref = c.link .canonical ref at h2
      change c'.link .settled ref = c.link .settled ref at h3
      rw [h0, h1, h2, h3]
    unfold navStructKeys
    rw [hbiNodes, hbiReg]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (((((rfl | rfl | rfl) | hPg) | hN) | hB) | (hReg | hRO))
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl hPg)))
      · exact .inr (.inr (.inr (.inr (.inr (.inl (.inl hN))))))
      · exact .inr (.inr (.inr (.inr (.inr (.inl (.inr hB))))))
      · exact .inr (.inr (.inr (.inr (.inl hReg))))
      · exact .inr (.inr (.inr (.inr (.inr (.inr hRO)))))
    · rintro (rfl | rfl | rfl | hPg | hReg | ((hN | hB) | hRO))
      · exact .inl (.inl (.inl (.inl (.inl rfl))))
      · exact .inl (.inl (.inl (.inl (.inr (.inl rfl)))))
      · exact .inl (.inl (.inl (.inl (.inr (.inr rfl)))))
      · exact .inl (.inl (.inl (.inr hPg)))
      · exact .inr (.inl hReg)
      · exact .inl (.inl (.inr hN))
      · exact .inl (.inr hB)
      · exact .inr (.inr hRO)
  have holdStructSub : navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet ⊆ ownedOld.keys := fun x hx =>
    (Finset.mem_sdiff.mp (hs.ownedPartition.symm ▸ Finset.mem_union_right _ hx)).1
  have holdTkSub : tickets.keys ⊆ ownedOld.keys := fun x hx =>
    (Finset.mem_sdiff.mp (hs.ownedPartition.symm ▸ Finset.mem_union_left _ hx)).1
  have hnewDisjFl' : ∀ x,
      x ∈ insert r (insert loE (insert hiE (pgNew.keys ∪ regRows.keys))) →
      x ∉ fleetKeys (insert r resSet) slot' := by
    intro x hx hfl
    rw [hflKeys', Finset.mem_union] at hfl
    simp only [Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | rfl | rfl | hPg | hReg
    · exact hfl.elim (fun h => haNeR (Finset.mem_singleton.mp (hownRKeys ▸ h)).symm) (fun h => hrNotOld (hs.bkt.fleet.keys_sub h))
    · exact hfl.elim (fun h => haNeLo (Finset.mem_singleton.mp (hownRKeys ▸ h)).symm) (fun h => hloNotOld (hs.bkt.fleet.keys_sub h))
    · exact hfl.elim (fun h => haNeHi (Finset.mem_singleton.mp (hownRKeys ▸ h)).symm) (fun h => hhiNotOld (hs.bkt.fleet.keys_sub h))
    · exact hfl.elim (fun h => hownRDisPg x (Finmap.mem_keys.mp h) (Finmap.mem_keys.mp hPg))
        (fun h => hpgDisOld x (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp (hs.bkt.fleet.keys_sub h)))
    · exact hfl.elim (fun h => hregDisOwnR x (Finmap.mem_keys.mp hReg) (Finmap.mem_keys.mp h))
        (fun h => hregDisOld x (Finmap.mem_keys.mp hReg) (Finmap.mem_keys.mp (hs.bkt.fleet.keys_sub h)))
  have hpart' : owned'.keys \ fleetKeys (insert r resSet) slot' =
      tickets.keys ∪ navStructKeys c' addr' loExt' hiExt' loBnd hiBnd pgSlot' (uNew :: liveNodes) lineSet := by
    rw [hstructNew, hown'Keys, hmidKeys]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro ⟨rfl | rfl | rfl | hOR | hReg | hPg | hO, hNF⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact (hNF (hflKeys' ▸ Finset.mem_union_left _ hOR)).elim
      · exact .inr (.inr (.inr (.inr (.inr (.inl hReg)))))
      · exact .inr (.inr (.inr (.inr (.inl hPg))))
      · have hNFold : x ∉ fleetKeys resSet slot := fun h => hNF (hflKeys' ▸ Finset.mem_union_right _ h)
        have hm := Finset.mem_union.mp (hs.ownedPartition ▸ Finset.mem_sdiff.mpr ⟨hO, hNFold⟩)
        rcases hm with hTk | hSt
        · exact .inl hTk
        · exact .inr (.inr (.inr (.inr (.inr (.inr hSt)))))
    · rintro (hTk | (rfl | rfl | rfl | hPg | hReg | hSt))
      · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (holdTkSub hTk)))))), fun hF => by
          rw [hflKeys', Finset.mem_union] at hF
          exact hF.elim (fun h => hownRDisOld x (Finmap.mem_keys.mp h) (Finmap.mem_keys.mp (holdTkSub hTk)))
            (fun h => Finset.disjoint_left.mp hs.ticketsDisjFleet hTk h)⟩
      · exact ⟨.inl rfl, hnewDisjFl' x (by simp)⟩
      · exact ⟨.inr (.inl rfl), hnewDisjFl' x (by simp)⟩
      · exact ⟨.inr (.inr (.inl rfl)), hnewDisjFl' x (by simp)⟩
      · exact ⟨.inr (.inr (.inr (.inr (.inr (.inl hPg))))), hnewDisjFl' x (by simp [hPg])⟩
      · exact ⟨.inr (.inr (.inr (.inr (.inl hReg)))), hnewDisjFl' x (by simp [hReg])⟩
      · exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (holdStructSub hSt)))))), fun hF => by
          rw [hflKeys', Finset.mem_union] at hF
          exact hF.elim (fun h => hownRDisOld x (Finmap.mem_keys.mp h) (Finmap.mem_keys.mp (holdStructSub hSt)))
            (fun h => Finset.disjoint_left.mp hs.structDisjFleet hSt h)⟩
  refine ⟨hbkt', hresEq', hliveHeads', hliveLines',
    fun i row rd => (hlookupOld i (Finmap.mem_of_lookup_eq_some (hs.ticketsSub i row rd))).trans (hs.ticketsSub i row rd),
    ?_, ?_, ?_, hpart', ?_, ?_, ?_, hs.bndDisj, hs.bndDistinct, ?_, ?_, ?_,
    ⟨List.nodup_cons.mpr ⟨fun hm => huFresh (List.mem_toFinset.mp (hs.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hm)),
      hs.nodeOrderPerm.1⟩, by rw [List.toFinset_cons, List.toFinset_cons, hs.nodeOrderPerm.2]⟩,
    ?_, by simp [Arena.front], hs.lineOrderPerm, ?_, ?_,
    fun u hu => hs.freshEmpty u (fun hm => hu (List.mem_cons_of_mem _ hm))⟩
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    rw [hflKeys', Finset.mem_union] at hx2
    exact hx2.elim (fun h => hownRDisOld x (Finmap.mem_keys.mp h) (Finmap.mem_keys.mp (holdTkSub hx1)))
      (fun h => Finset.disjoint_left.mp hs.ticketsDisjFleet hx1 h)
  · rw [hstructNew, Finset.disjoint_left]; intro x hx1 hx2
    have hxO := holdTkSub hx1
    simp only [Finset.mem_insert, Finset.mem_union] at hx2
    rcases hx2 with rfl | rfl | rfl | hPg | hReg | hSt
    · exact hrNotOld hxO
    · exact hloNotOld hxO
    · exact hhiNotOld hxO
    · exact hpgDisOld x (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp hxO)
    · exact hregDisOld x (Finmap.mem_keys.mp hReg) (Finmap.mem_keys.mp hxO)
    · exact Finset.disjoint_left.mp hs.ticketsDisjStruct hx1 hSt
  · rw [Finset.disjoint_left]; intro x hx1 hx2
    have := hpart'.symm ▸ Finset.mem_union_right _ hx1
    exact (Finset.mem_sdiff.mp this).2 hx2
  · intro u1 hu1 u2 hu2 hne
    rcases List.mem_cons.mp hu1 with rfl | h1 <;> rcases List.mem_cons.mp hu2 with rfl | h2
    · exact (hne rfl).elim
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      have h2ne : u2 ≠ u1 := hne.symm
      have hx2' : x ∈ nodeOwnKeys addr loExt hiExt pgSlot u2 := by
        simpa [nodeOwnKeys, Function.update_of_ne h2ne] using hx2
      simp only [nodeOwnKeys, Function.update_self, hpgRowsEq, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hx1
      have hxO : x ∈ ownedOld.keys := holdStructSub (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u2, List.mem_toFinset.mpr h2, hx2'⟩)))
      rcases hx1 with (rfl | rfl | rfl) | hPg
      · exact hrNotOld hxO
      · exact hloNotOld hxO
      · exact hhiNotOld hxO
      · exact hpgDisOld x (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp hxO)
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      have hx1' : x ∈ nodeOwnKeys addr loExt hiExt pgSlot u1 := by
        simpa [nodeOwnKeys, Function.update_of_ne hne] using hx1
      simp only [nodeOwnKeys, Function.update_self, hpgRowsEq, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hx2
      have hxO : x ∈ ownedOld.keys := holdStructSub (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u1, List.mem_toFinset.mpr h1, hx1'⟩)))
      rcases hx2 with (rfl | rfl | rfl) | hPg
      · exact hrNotOld hxO
      · exact hloNotOld hxO
      · exact hhiNotOld hxO
      · exact hpgDisOld x (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp hxO)
    · have h1ne : u1 ≠ uNew := fun eq => huFresh (eq ▸ h1)
      have h2ne : u2 ≠ uNew := fun eq => huFresh (eq ▸ h2)
      simp only [nodeOwnKeys, Function.update_of_ne h1ne, Function.update_of_ne h2ne]
      exact hs.nodeOwnDisj u1 h1 u2 h2 hne
  · intro u hu
    rcases List.mem_cons.mp hu with rfl | hold
    · simp only [Function.update_self, hpgRowsEq]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with rfl | rfl | rfl
      · exact hrNotPg hx2
      · exact hloNotPg hx2
      · exact hhiNotPg hx2
    · have hne : u ≠ uNew := fun eq => huFresh (eq ▸ hold)
      simp only [Function.update_of_ne hne]
      exact hs.nodePageDisjHdr u hold
  · intro u hu i hi
    rcases List.mem_cons.mp hu with rfl | hold
    · simp only [nodeOwnKeys, Function.update_self, hpgRowsEq]
      rw [Finset.disjoint_left]; intro x hx1 hx2
      have hxO : x ∈ ownedOld.keys := holdStructSub (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, hi, hx2⟩)))
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx1
      rcases hx1 with (rfl | rfl | rfl) | hPg
      · exact hrNotOld hxO
      · exact hloNotOld hxO
      · exact hhiNotOld hxO
      · exact hpgDisOld x (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp hxO)
    · have hne : u ≠ uNew := fun eq => huFresh (eq ▸ hold)
      simp only [nodeOwnKeys, Function.update_of_ne hne]
      exact hs.nodeDisjBnd u hold i hi
  · intro u hu k ref href
    rw [hc'Live, Finset.mem_insert] at href
    rcases List.mem_cons.mp hu with rfl | hold
    · simp only [nodeOwnKeys, Function.update_self, hpgRowsEq,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, not_or]
      rcases href with rfl | hrefOld
      · have hlocReg : Registry.Native.loc c' k (.head u) ∈ regRows.keys := by
          rw [hregCells]; cases k with | none => simp [Registry.Native.loc] | some l => cases l <;> simp [Registry.Native.loc]
        exact ⟨⟨fun eq => hrNotReg (eq ▸ hlocReg), fun eq => hloNotReg (eq ▸ hlocReg),
          fun eq => hhiNotReg (eq ▸ hlocReg)⟩, fun hPg => hregDisPg _ (Finmap.mem_keys.mp hlocReg) (Finmap.mem_keys.mp hPg)⟩
      · rw [hc'Stable k ref hrefOld]
        have hlocO := hs.bkt.regIn k ref hrefOld
        exact ⟨⟨fun eq => hrNotOld (eq ▸ hlocO), fun eq => hloNotOld (eq ▸ hlocO),
          fun eq => hhiNotOld (eq ▸ hlocO)⟩, fun hPg => hpgDisOld _ (Finmap.mem_keys.mp hPg) (Finmap.mem_keys.mp hlocO)⟩
    · have hne : u ≠ uNew := fun eq => huFresh (eq ▸ hold)
      simp only [nodeOwnKeys, Function.update_of_ne hne]
      rcases href with rfl | hrefOld
      · have hlocReg : Registry.Native.loc c' k (.head uNew) ∈ regRows.keys := by
          rw [hregCells]; cases k with | none => simp [Registry.Native.loc] | some l => cases l <;> simp [Registry.Native.loc]
        intro hm
        have hxO : Registry.Native.loc c' k (.head uNew) ∈ ownedOld.keys := holdStructSub
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hold, hm⟩)))
        exact hregDisOld _ (Finmap.mem_keys.mp hlocReg) (Finmap.mem_keys.mp hxO)
      · rw [hc'Stable k ref hrefOld]; exact hs.nodeDisjReg u hold k ref hrefOld
  · intro i hi k ref href
    rw [hc'Live, Finset.mem_insert] at href
    rcases href with rfl | hrefOld
    · have hlocReg : Registry.Native.loc c' k (.head uNew) ∈ regRows.keys := by
        rw [hregCells]; cases k with | none => simp [Registry.Native.loc] | some l => cases l <;> simp [Registry.Native.loc]
      intro hm
      have hxO : Registry.Native.loc c' k (.head uNew) ∈ ownedOld.keys := holdStructSub
        (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hm⟩)))
      exact hregDisOld _ (Finmap.mem_keys.mp hlocReg) (Finmap.mem_keys.mp hxO)
    · rw [hc'Stable k ref hrefOld]; exact hs.bndDisjReg i hi k ref hrefOld
  · intro i hi
    obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, hpt, ⟨tkRow, tkRd, tk6⟩⟩ := hs.lineBounds i hi
    have hiLive : Incidence.Ref.line i ∈ c.nodes.live := (hs.liveLines i).mpr hi
    have hlocEq : c'.nodes.address (.line i) = c.nodes.address (.line i) := hc'Stable none (.line i) hiLive
    have hloO : loBnd i ∈ ownedOld.keys := by obtain ⟨r0, rd0, _⟩ := hloB; exact Finmap.mem_of_lookup_eq_some rd0
    have hhiO : hiBnd i ∈ ownedOld.keys := by obtain ⟨r0, rd0, _⟩ := hhiB; exact Finmap.mem_of_lookup_eq_some rd0
    exact ⟨⟨lRow, by rw [hlocEq]; exact (hlookupOld _ (Finmap.mem_of_lookup_eq_some lRd)).trans lRd, l6, l7⟩,
      hloB.mono (hlookupOld _ hloO), hhiB.mono (hlookupOld _ hhiO), hpt,
      ⟨tkRow, (hlookupOld _ (Finmap.mem_of_lookup_eq_some tkRd)).trans tkRd, hlocEq.symm ▸ tk6⟩⟩
  · have hmapTail : nodeOrder.map addr' = nodeOrder.map addr := List.map_congr_left fun v hv => by
      have hne : v ≠ uNew := fun eq => huFresh (List.mem_toFinset.mp (hs.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr (eq ▸ hv)))
      simp [addr', Function.update_of_ne hne]
    simp only [List.map_cons, Function.update_self]
    rw [hmapTail]
    obtain ⟨rRow, rdR, hr10'⟩ := hr10
    refine ⟨⟨rRow, rdR, hr10'.trans hs.nodeArHead⟩, ?_⟩
    have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, owned'.lookup x = ownedOld.lookup x) →
        Arena.SpineAt (F := 10) 10 ownedOld xs → Arena.SpineAt (F := 10) 10 owned' xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x xs' ih =>
        intro h10 ⟨⟨r0, rd0, hnext⟩, tail⟩
        exact ⟨⟨r0, (h10 x List.mem_cons_self).trans rd0, hnext⟩, ih (fun y hy => h10 y (List.mem_cons_of_mem _ hy)) tail⟩
    refine hsp _ (fun x hx => ?_) hs.nodeSpine
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    have hvL := List.mem_toFinset.mp (hs.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hv)
    exact hlookupOld _ (holdStructSub (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hvL, by simp [nodeOwnKeys]⟩))))
  · have hmapLine : lineOrder.map (fun i => c'.nodes.address (.line i)) =
        lineOrder.map (fun i => c.nodes.address (.line i)) := List.map_congr_left fun i hi => by
      have hiL : i ∈ lineSet := hs.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi
      exact hc'Stable none (.line i) ((hs.liveLines i).mpr hiL)
    rw [hmapLine]
    have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, owned'.lookup x = ownedOld.lookup x) →
        Arena.SpineAt (F := 10) 10 ownedOld xs → Arena.SpineAt (F := 10) 10 owned' xs := by
      intro xs
      induction xs with
      | nil => intro _ _; trivial
      | cons x xs' ih =>
        intro h10 ⟨⟨r0, rd0, hnext⟩, tail⟩
        exact ⟨⟨r0, (h10 x List.mem_cons_self).trans rd0, hnext⟩, ih (fun y hy => h10 y (List.mem_cons_of_mem _ hy)) tail⟩
    refine hsp _ (fun x hx => ?_) hs.lineSpine
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hiL : i ∈ lineSet := hs.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi
    exact hlookupOld _ (hs.bkt.regIn none (.line i) ((hs.liveLines i).mpr hiL))
  · have hmapLine : lineOrder.map (fun i => c'.nodes.address (.line i)) =
        lineOrder.map (fun i => c.nodes.address (.line i)) := List.map_congr_left fun i hi => by
      have hiL : i ∈ lineSet := hs.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hi
      exact hc'Stable none (.line i) ((hs.liveLines i).mpr hiL)
    rw [hmapLine]; exact hs.lineArHead

structure SafeMid (S : PhysSecondary hp X)
    (c : Registry.Native.Directory) (e : Registry.Native.Extra)
    (addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (point : ℕ → Point) (tag : Point → ℕ)
    (tickets owned : Rows 12) (resSet lineSet : Finset ℕ) (slot : ℕ → Slot S)
    (nodeArW lineArW : Word) (nodeOrder lineOrder : List ℕ)
    (db : BucketMemory.State V) (bounds : RecordKeys.Bounds)
    (liveNodes : List ℕ) (rootPar : ℕ)
    {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    (up : AscentPath h cur hRoot tRoot)
    (b : RecordKeys.Batch h) (extents : ℕ → RecordKeys.Site) : Prop where
  inv : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
    resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes
  growthOk : GrowthTreeOk c addr loExt hiExt pgSlot tag tickets owned extents h b.result
  ancOk : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up
  liveNd : liveNodes.Nodup
  liveEq : liveNodes.toFinset = up.outsideNodes.toFinset ∪ (growthNodes h b.result).toFinset
  liveDisj : Disjoint up.outsideNodes.toFinset (growthNodes h b.result).toFinset
  growthNd : (growthNodes h b.result).Nodup
  outsideNd : up.outsideNodes.Nodup
  liveFresh : ∀ u ∈ liveNodes, u < b.fresh ∧ u ≠ rootPar
  rootParLt : rootPar < b.fresh

theorem SafeMid.sum_outside_pages_le_nonFleet {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar h hRoot cur tRoot up b extents}
    (hm : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (h := h) (hRoot := hRoot) (cur := cur) (tRoot := tRoot) up b extents) :
    (∑ u ∈ up.outsideNodes.toFinset, (pgSlot u).rows.keys.card) ≤ nonFleet owned resSet slot := by
  have hsub : up.outsideNodes.toFinset ⊆ liveNodes.toFinset := by
    rw [hm.liveEq]; exact Finset.subset_union_left
  have hdis : Set.PairwiseDisjoint (↑up.outsideNodes.toFinset : Set ℕ) (fun u => (pgSlot u).rows.keys) := by
    intro u hu v hv hne
    have huL := List.mem_toFinset.mp (hsub hu)
    have hvL := List.mem_toFinset.mp (hsub hv)
    exact (hm.inv.nodeOwnDisj u huL v hvL hne).mono Finset.subset_union_right Finset.subset_union_right
  rw [← Finset.card_biUnion hdis, nonFleet, hm.inv.ownedPartition]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨u, hu, hxU⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨u, hsub hu, Finset.mem_union_right _ hxU⟩)))

end DCH.Unified.Bootstrap.PolyNavZipper
