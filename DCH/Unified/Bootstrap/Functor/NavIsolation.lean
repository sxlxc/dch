module

public import DCH.Unified.Bootstrap.Functor.NavExtend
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


theorem PagesIsolated.safe_of_add_node {S : PhysSecondary hp X}
    {c c' : Registry.Native.Directory} {e : Registry.Native.Extra}
    {addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ}
    {pgSlot : ℕ → PageSlot} {point : ℕ → Point} {tag : Point → ℕ}
    {tickets ownedOld pgNew ownedR regRows owned' : Rows 12}
    {resSet lineSet : Finset ℕ} {slot : ℕ → Slot S}
    {nodeArW lineArW : Word} {nodeOrder lineOrder : List ℕ}
    {db : BucketMemory.State V} {bounds : RecordKeys.Bounds} {liveNodes : List ℕ}
    {uNew r loE hiE aHdr arity : ℕ} {dirW pgArW : Word} {lo hi : RecordKeys.Key}
    (newPgSlot : PageSlot)
    (hpgRowsEq : newPgSlot.rows = pgNew)
    (hs : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets ownedOld
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    (hiso : PagesIsolated addr pgSlot ownedOld resSet slot liveNodes)
    (huFresh : uNew ∉ liveNodes)
    (hpgDisOld : pgNew.Disjoint ownedOld)
    (hrNotMid : r ∉ (pgNew ∪ ownedOld).keys)
    (hloNotMid : loE ∉ (pgNew ∪ ownedOld).keys)
    (hhiNotMid : hiE ∉ (pgNew ∪ ownedOld).keys)
    (hownRKeys : ownedR.keys = {aHdr}) (hownRDisMid : ownedR.Disjoint (pgNew ∪ ownedOld))
    (hregDisMid : regRows.Disjoint (pgNew ∪ ownedOld))
    (hown'Keys : owned'.keys = insert r (insert loE (insert hiE (ownedR.keys ∪ (regRows.keys ∪ (pgNew ∪ ownedOld).keys)))))
    (hown'Old : ∀ j ∈ (pgNew ∪ ownedOld).keys, owned'.lookup j = (pgNew ∪ ownedOld).lookup j)
    (hnodeU : NodeAt12 c' (Function.update addr uNew r) (Function.update loExt uNew loE)
      (Function.update hiExt uNew hiE) tickets owned' uNew dirW pgArW arity lo hi)
    (hbkt' : SafeBuckets S c' (Registry.Native.moreExtra e (.head uNew)) (Function.update addr uNew r) point
      owned' (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) db)
    (hregCl6 : ∀ j ∈ regRows.keys, ∀ row, owned'.lookup j = some row →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a → a ∈ regRows.keys ∪ {r})
    (hdirIn : ∀ a, dirW = .ptr a → a ∈ pgNew.keys)
    (hpgArIn : ∀ a, pgArW = .ptr a → a ∈ pgNew.keys)
    (hpgNewPtrs : ∀ j row, pgNew.lookup j = some row →
      ∀ f : Fin 6, ∀ a0, row (Fin.castAdd 6 f) = .ptr a0 →
        a0 ∈ pgNew.keys ∪ tickets.keys ∪ liveNodes.toFinset.image addr) :
    PagesIsolated (Function.update addr uNew r) (Function.update pgSlot uNew newPgSlot)
      owned' (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩)
      (uNew :: liveNodes) := by
  let slot' := Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩
  have hmidKeys : (pgNew ∪ ownedOld).keys = pgNew.keys ∪ ownedOld.keys := Finmap.keys_union ..
  have hrNotOld : r ∉ ownedOld.keys := fun hm => hrNotMid (hmidKeys ▸ Finset.mem_union_right _ hm)
  have hrNotPg : r ∉ pgNew.keys := fun hm => hrNotMid (hmidKeys ▸ Finset.mem_union_left _ hm)
  have hloNotOld : loE ∉ ownedOld.keys := fun hm => hloNotMid (hmidKeys ▸ Finset.mem_union_right _ hm)
  have hhrNotRes : r ∉ resSet := fun hm => by
    obtain ⟨v, hv, heq⟩ := Finset.mem_image.mp (hs.resEq ▸ hm)
    have : addr v ∈ ownedOld.keys :=
      (Finset.mem_sdiff.mp (hs.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, hv, by simp [nodeOwnKeys]⟩))))).1
    exact hrNotOld (heq ▸ this)
  have hflKeys' : fleetKeys (insert r resSet) slot' = ownedR.keys ∪ fleetKeys resSet slot := by
    unfold fleetKeys
    rw [Finset.biUnion_insert]; simp only [slot', Function.update_self]
    congr 1; refine Finset.biUnion_congr rfl fun s0 hs0 => ?_
    have hne : s0 ≠ r := fun eq => hhrNotRes (eq ▸ hs0)
    simp [Function.update_of_ne hne]
  have htkSubOld : tickets.keys ⊆ ownedOld.keys := fun x hx => by
    obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hx)
    exact Finmap.mem_of_lookup_eq_some (hs.ticketsSub x r0 rd0)
  intro v hv j row rd hjNF hjNotPg hjNeAddr f a0 hf
  have hjNotOwnR : j ∉ ownedR.keys := fun hm => hjNF (hflKeys' ▸ Finset.mem_union_left _ hm)
  have hjIn : j ∈ owned'.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
  rw [hown'Keys] at hjIn
  simp only [Finset.mem_insert, Finset.mem_union, hmidKeys, hjNotOwnR, false_or] at hjIn
  rcases List.mem_cons.mp hv with rfl | hvOld
  · -- `v = uNew`: `(pgSlot' uNew).rows = pgNew`, `addr' uNew = r`
    simp only [Function.update_self, hpgRowsEq] at hjNotPg hjNeAddr ⊢
    rcases hjIn with rfl | rfl | rfl | hjReg | hjPg | hjOld
    · exact (hjNeAddr rfl).elim
    · have hlk := hnodeU.loKey; rw [Function.update_self] at hlk
      have htkA : a0 ∈ tickets.keys := hlk.ptrs row rd (Fin.castAdd 4 f) a0 hf
      exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (htkSubOld htkA))
    · have hhk := hnodeU.hiKey; rw [Function.update_self] at hhk
      have htkA : a0 ∈ tickets.keys := hhk.ptrs row rd (Fin.castAdd 4 f) a0 hf
      exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (htkSubOld htkA))
    · rcases Finset.mem_union.mp (hregCl6 j hjReg row rd f a0 hf) with haR | haSelf
      · exact fun hm => hregDisMid a0 (Finmap.mem_keys.mp haR) (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp hm)))
      · rw [Finset.mem_singleton.mp haSelf]; exact hrNotPg
    · exact (hjNotPg hjPg).elim
    · have rdOld : ownedOld.lookup j = some row := by
        have h1 := hown'Old j (hmidKeys ▸ Finset.mem_union_right _ hjOld)
        rw [h1, Finmap.lookup_union_right (fun hm => hpgDisOld j hm (Finmap.mem_keys.mp hjOld))] at rd
        exact rd
      have haOld : a0 ∈ ownedOld.keys := hs.bkt.closed6 j row rdOld f a0 hf
      exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp haOld)
  · -- `v ∈ liveNodes`, `v ≠ uNew`
    have hvu : v ≠ uNew := fun eq => huFresh (eq ▸ hvOld)
    simp only [Function.update_of_ne hvu] at hjNotPg hjNeAddr ⊢
    have hpgVSubOld : (pgSlot v).rows.keys ⊆ ownedOld.keys := fun x hx =>
      (Finset.mem_sdiff.mp (hs.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hvOld, Finset.mem_union_right _ hx⟩))))).1
    have hpgVDisTk : Disjoint (pgSlot v).rows.keys tickets.keys :=
      (hs.ticketsDisjStruct.mono_right (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hvOld, Finset.mem_union_right _ hx⟩)))).symm
    rcases hjIn with rfl | rfl | rfl | hjReg | hjPg | hjOld
    · -- `j = r`
      obtain ⟨rRow, hrRd, hr0, hr3, hr4, hr5, _, _, _, _, _⟩ := hnodeU.hdr
      rw [Function.update_self] at hrRd hr5
      have hrEq : row = rRow := Option.some.inj (rd.symm.trans hrRd)
      subst row
      obtain ⟨_, _, ⟨rH, rdH, hH1, hH2⟩, _⟩ := S.header_mem (hbkt'.fleet.slots j (Finset.mem_insert_self j _))
      have hHEq : rH = rRow := Option.some.inj (rdH.symm.trans hrRd)
      subst rH
      simp only [Function.update_self] at hH1 hH2
      fin_cases f
      · have h0 : rRow 0 = .ptr a0 := hf; rw [hr0] at h0
        exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp (hdirIn a0 h0)) (Finmap.mem_keys.mp (hpgVSubOld hm))
      · have h1 : rRow 1 = .ptr a0 := hf; rw [hH1] at h1; cases h1
        exact fun hm => hownRDisMid aHdr (Finmap.mem_keys.mp (hownRKeys ▸ Finset.mem_singleton_self aHdr))
          (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hpgVSubOld hm))))
      · have h2 : rRow 2 = .ptr a0 := hf; rw [hH2] at h2; cases h2
        exact fun hm => hownRDisMid aHdr (Finmap.mem_keys.mp (hownRKeys ▸ Finset.mem_singleton_self aHdr))
          (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hpgVSubOld hm))))
      · have h3 : rRow 3 = .ptr a0 := hf; rw [hr3] at h3; cases h3
      · have h4 : rRow 4 = .ptr a0 := hf; rw [hr4] at h4
        exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp (hpgArIn a0 h4)) (Finmap.mem_keys.mp (hpgVSubOld hm))
      · have h5 : rRow 5 = .ptr a0 := hf; rw [hr5] at h5; cases h5
        exact fun hm => hloNotOld (hpgVSubOld hm)
    · have hlk := hnodeU.loKey; rw [Function.update_self] at hlk
      have htkA : a0 ∈ tickets.keys := hlk.ptrs row rd (Fin.castAdd 4 f) a0 hf
      exact fun hm => Finset.disjoint_left.mp hpgVDisTk hm htkA
    · have hhk := hnodeU.hiKey; rw [Function.update_self] at hhk
      have htkA : a0 ∈ tickets.keys := hhk.ptrs row rd (Fin.castAdd 4 f) a0 hf
      exact fun hm => Finset.disjoint_left.mp hpgVDisTk hm htkA
    · rcases Finset.mem_union.mp (hregCl6 j hjReg row rd f a0 hf) with haR | haSelf
      · exact fun hm => hregDisMid a0 (Finmap.mem_keys.mp haR) (Finmap.mem_union.mpr (.inr (Finmap.mem_keys.mp (hpgVSubOld hm))))
      · rw [Finset.mem_singleton.mp haSelf]; exact fun hm => hrNotOld (hpgVSubOld hm)
    · have rdPg : pgNew.lookup j = some row := by
        have h1 := hown'Old j (hmidKeys ▸ Finset.mem_union_left _ hjPg)
        rw [h1, Finmap.lookup_union_left (Finmap.mem_keys.mp hjPg)] at rd; exact rd
      have haP := hpgNewPtrs j row rdPg f a0 hf
      rcases Finset.mem_union.mp haP with hPT | hAddr
      · rcases Finset.mem_union.mp hPT with hP | hT
        · exact fun hm => hpgDisOld a0 (Finmap.mem_keys.mp hP) (Finmap.mem_keys.mp (hpgVSubOld hm))
        · exact fun hm => Finset.disjoint_left.mp hpgVDisTk hm hT
      · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hAddr
        have hwL := List.mem_toFinset.mp hw
        by_cases hvw : w = v
        · subst hvw; exact fun hm => Finset.disjoint_left.mp (hs.nodePageDisjHdr w hwL) (by simp) hm
        · exact fun hm => Finset.disjoint_left.mp (hs.nodeOwnDisj w hwL v hvOld hvw) (by simp [nodeOwnKeys]) (Finset.mem_union_right _ hm)
    · have rdOld : ownedOld.lookup j = some row := by
        have h1 := hown'Old j (hmidKeys ▸ Finset.mem_union_right _ hjOld)
        rw [h1, Finmap.lookup_union_right (fun hm => hpgDisOld j hm (Finmap.mem_keys.mp hjOld))] at rd; exact rd
      have hjNFOld : j ∉ fleetKeys resSet slot := fun hm => hjNF (hflKeys' ▸ Finset.mem_union_right _ hm)
      exact hiso v hvOld j row rdOld hjNFOld hjNotPg hjNeAddr f a0 hf

theorem PagesIsolated.safe_of_nonFleetKept {S : PhysSecondary hp X}
    {c : Registry.Native.Directory} {e : Registry.Native.Extra}
    {addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ}
    {pgSlot : ℕ → PageSlot} {point : ℕ → Point} {tag : Point → ℕ}
    {tickets owned owned' : Rows 12} {resSet lineSet : Finset ℕ}
    {slot slot' : ℕ → Slot S} {nodeArW lineArW : Word} {nodeOrder lineOrder : List ℕ}
    {db db' : BucketMemory.State V} {bounds : RecordKeys.Bounds} {liveNodes : List ℕ}
    (hs : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    (hbkt' : SafeBuckets S c e addr point owned' resSet slot' db')
    (hkept : NonFleetKept c resSet slot slot' owned owned')
    (heNil : ∀ k ref i, e k ref i = .nil)
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes) :
    PagesIsolated addr pgSlot owned' resSet slot' liveNodes := by
  intro u hu j row rd hjNF hjNotPg hjNeAddr f a0 hf
  by_cases hjArea : j ∈ c.areaAll
  · -- `j = c.link k ref` for some lane `k` and `ref ∈ c.nodes.live`
    have hlinkMem : ∃ k : Registry.Native.Lane, ∃ ref ∈ c.nodes.live, j = c.link k ref := by
      simp only [Registry.Native.Directory.areaAll, Registry.Native.Directory.area,
        Finset.mem_union, Finset.mem_image] at hjArea
      rcases hjArea with (⟨r, hr, eq⟩ | ⟨r, hr, eq⟩) | ⟨r, hr, eq⟩
      · exact ⟨.actual, r, hr, eq.symm⟩
      · exact ⟨.canonical, r, hr, eq.symm⟩
      · exact ⟨.settled, r, hr, eq.symm⟩
    obtain ⟨k, ref, href, rfl⟩ := hlinkMem
    have hlane := hbkt'.reg.lanes k ref href
    have hproj : Barrier.projectRow 6 row =
        Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref := by
      have : (Barrier.projectN 6 owned').lookup (c.link k ref) = some (Barrier.projectRow 6 row) := by
        rw [Barrier.projectN_lookup, rd]; rfl
      exact Option.some.inj (this.symm.trans hlane)
    have hrf : Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref f = .ptr a0 := by
      have := congrFun hproj f; simp only [Barrier.projectRow] at this; exact this.symm.trans hf
    have hcl := hbkt'.regClosed k
    obtain ⟨book, hrep, hscope⟩ := hbkt'.reg.books k
    have hnotPgReg : ∀ (k0 : Option Registry.Native.Lane) (r0 : Incidence.Ref),
        r0 ∈ c.nodes.live → Registry.Native.loc c k0 r0 ∉ (pgSlot u).rows.keys := fun k0 r0 hr0 hm =>
      hs.nodeDisjReg u hu k0 r0 hr0 (Finset.mem_union_right _ hm)
    fin_cases f
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (0 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val_zero, Word.ptr.injEq] at hrf
      subst hrf
      exact hnotPgReg (some k) ((k.get db'.links).next ref) (hcl.1.sends ref href)
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (1 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val_one, Matrix.cons_val_zero, Word.ptr.injEq] at hrf
      subst hrf
      exact hnotPgReg (some k) ((k.get db'.links).prev ref) (hcl.2.sends ref href)
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (2 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val] at hrf
      cases ref with
      | head w => simp [Incidence.Native.aux] at hrf
      | line i =>
        simp only [Incidence.Native.aux, Incidence.Native.ownerWord] at hrf
        cases hown : (k.get db'.links).owner i with
        | none => simp [hown] at hrf
        | some w =>
          simp only [hown, Option.map_some, Option.getD_some, Word.ptr.injEq] at hrf
          subst hrf
          exact hnotPgReg (some k) (.head w) (hscope.neighbors hrep hown).1
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (3 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val, Registry.Native.Directory.tail,
        Matrix.cons_val_zero, Word.ptr.injEq] at hrf
      subst hrf
      exact hnotPgReg none ref href
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (4 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val, Registry.Native.Directory.tail, heNil] at hrf
      cases hrf
    · change Incidence.Native.values (c.sites k) (k.get db'.links) (c.tail e k) ref (5 : Fin 6) = .ptr a0 at hrf
      simp only [Incidence.Native.values, Matrix.cons_val, Registry.Native.Directory.tail, heNil] at hrf
      cases hrf
  · have hjMemNF' : j ∈ owned'.keys \ fleetKeys resSet slot' :=
      Finset.mem_sdiff.mpr ⟨Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd), hjNF⟩
    have hjMemNF : j ∈ owned.keys \ fleetKeys resSet slot := hkept.keys_eq ▸ hjMemNF'
    have rdOld : owned.lookup j = some row := (hkept.lookup_eq j hjMemNF hjArea).symm.trans rd
    exact hiso u hu j row rdOld (Finset.mem_sdiff.mp hjMemNF).2 hjNotPg hjNeAddr f a0 hf

end DCH.Unified.Bootstrap.PolyNavZipper
