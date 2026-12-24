module

public import DCH.Unified.Bootstrap.Functor.FleetErase
public import DCH.Unified.Bootstrap.PolyNav
import all DCH.Unified.Bootstrap.PolyNav
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNav
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageEdit
open DCH.Unified.Bootstrap.PolyPageRepair
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

structure SafeNav (S : PhysSecondary hp X)
    (c : Registry.Native.Directory) (e : Registry.Native.Extra)
    (addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (point : ℕ → Point) (tag : Point → ℕ)
    (tickets owned : Rows 12) (resSet lineSet : Finset ℕ) (slot : ℕ → Slot S)
    (rootW nodeArW lineArW : Word) (nodeOrder lineOrder : List ℕ)
    (m : RecordKeys.Mutable V) : Prop where
  bkt : SafeBuckets S c e addr point owned resSet slot m.db
  tree : RootAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents rootW m.tree.root
  nodesNd : (rootNodes m.tree.root).Nodup
  nodesFresh : ∀ u ∈ rootNodes m.tree.root, u < m.tree.fresh
  resEq : resSet = (rootNodes m.tree.root).toFinset.image addr
  liveHeads : ∀ u, Incidence.Ref.head u ∈ c.nodes.live ↔ u ∈ rootNodes m.tree.root
  liveLines : ∀ i, Incidence.Ref.line i ∈ c.nodes.live ↔ i ∈ lineSet
  ticketsSub : ∀ i row, tickets.lookup i = some row → owned.lookup i = some row
  ticketsDisjFleet : Disjoint tickets.keys (fleetKeys resSet slot)
  ticketsDisjStruct : Disjoint tickets.keys
    (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet)
  structDisjFleet : Disjoint
    (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet)
    (fleetKeys resSet slot)
  ownedPartition : owned.keys \ fleetKeys resSet slot =
    tickets.keys ∪ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet
  /-- Pairwise disjointness among node slots, bound keys, and registry rows. -/
  nodeOwnDisj : ∀ u ∈ rootNodes m.tree.root, ∀ v ∈ rootNodes m.tree.root, u ≠ v →
    Disjoint (nodeOwnKeys addr loExt hiExt pgSlot u) (nodeOwnKeys addr loExt hiExt pgSlot v)
  nodePageDisjHdr : ∀ u ∈ rootNodes m.tree.root,
    Disjoint {addr u, loExt u, hiExt u} (pgSlot u).rows.keys
  nodeDisjBnd : ∀ u ∈ rootNodes m.tree.root, ∀ i ∈ lineSet,
    Disjoint (nodeOwnKeys addr loExt hiExt pgSlot u) {loBnd i, hiBnd i}
  bndDisj : ∀ i ∈ lineSet, ∀ j ∈ lineSet, i ≠ j →
    Disjoint ({loBnd i, hiBnd i} : Finset ℕ) ({loBnd j, hiBnd j} : Finset ℕ)
  bndDistinct : ∀ i ∈ lineSet, loBnd i ≠ hiBnd i
  nodeDisjReg : ∀ u ∈ rootNodes m.tree.root, ∀ k ref, ref ∈ c.nodes.live →
    Registry.Native.loc c k ref ∉ nodeOwnKeys addr loExt hiExt pgSlot u
  bndDisjReg : ∀ i ∈ lineSet, ∀ k ref, ref ∈ c.nodes.live →
    Registry.Native.loc c k ref ∉ ({loBnd i, hiBnd i} : Finset ℕ)
  /-- Line descriptor extra fields `6..7` store permanent bound keys, and `tkAddr i` links to `lPtr` in field `6`. -/
  lineBounds : ∀ i ∈ lineSet,
    (∃ lRow, owned.lookup (c.nodes.address (.line i)) = some lRow ∧
      lRow 6 = .ptr (loBnd i) ∧ lRow 7 = .ptr (hiBnd i)) ∧
    KeyOwned12 tickets owned (loBnd i) (m.bounds i).1 ∧
    KeyOwned12 tickets owned (hiBnd i) (m.bounds i).2 ∧
    PointAt12 tickets (tkAddr i) (RecordKeys.Row.ofPoint tag (point i)) ∧
    (∃ tkRow, owned.lookup (tkAddr i) = some tkRow ∧ tkRow 6 = .ptr (c.nodes.address (.line i)))
  /-- Epoch-wide arena chains for 100% real `.release` teardown. -/
  nodeOrderPerm : nodeOrder.Nodup ∧ nodeOrder.toFinset = (rootNodes m.tree.root).toFinset
  nodeSpine : Arena.SpineAt (F := 10) 10 owned (nodeOrder.map addr)
  nodeArHead : nodeArW = Arena.front (nodeOrder.map addr) .nil
  lineOrderPerm : lineOrder.Nodup ∧ lineOrder.toFinset = lineSet
  lineSpine : Arena.SpineAt (F := 10) 10 owned (lineOrder.map (fun i => c.nodes.address (.line i)))
  lineArHead : lineArW = Arena.front (lineOrder.map (fun i => c.nodes.address (.line i))) .nil
  freshEmpty : ∀ u, u ∉ rootNodes m.tree.root → m.db.heaps u = SecondaryStore.empty hp.toVerticalHeap

variable {S : PhysSecondary hp X} {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m}

theorem SafeNav.forget (h : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m) :
    NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m :=
  ⟨h.bkt.toBucketRep, h.tree, h.nodesNd, h.nodesFresh, h.resEq, h.liveHeads, h.liveLines, h.ticketsSub, h.ticketsDisjFleet, h.ticketsDisjStruct, h.structDisjFleet, h.ownedPartition, h.nodeOwnDisj, h.nodePageDisjHdr, h.nodeDisjBnd, h.bndDisj, h.bndDistinct, h.nodeDisjReg, h.bndDisjReg, h.lineBounds, h.nodeOrderPerm, h.nodeSpine, h.nodeArHead, h.lineOrderPerm, h.lineSpine, h.lineArHead, h.freshEmpty⟩

theorem SafeNav.protect (h : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m) (blanks : RegistryBlanks c owned) :
    SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m :=
  ⟨⟨h.bkt, blanks⟩, h.tree, h.nodesNd, h.nodesFresh, h.resEq, h.liveHeads, h.liveLines, h.ticketsSub, h.ticketsDisjFleet, h.ticketsDisjStruct, h.structDisjFleet, h.ownedPartition, h.nodeOwnDisj, h.nodePageDisjHdr, h.nodeDisjBnd, h.bndDisj, h.bndDistinct, h.nodeDisjReg, h.bndDisjReg, h.lineBounds, h.nodeOrderPerm, h.nodeSpine, h.nodeArHead, h.lineOrderPerm, h.lineSpine, h.lineArHead, h.freshEmpty⟩

theorem SafeNav.after_fleet {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned owned' resSet lineSet
      slot slot' rootW nodeArW lineArW nodeOrder lineOrder m db'}
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hbkt' : SafeBuckets S c e addr point owned' resSet slot' db')
    (hkept : NonFleetKept c resSet slot slot' owned owned')
    (hfresh' : ∀ u, u ∉ rootNodes m.tree.root → db'.heaps u = SecondaryStore.empty hp.toVerticalHeap) :
    SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
      resSet lineSet slot' rootW nodeArW lineArW nodeOrder lineOrder { m with db := db' } :=
  protect (hn.forget.after_fleet hbkt'.toBucketRep hkept hfresh') hbkt'.blanks

theorem SafeNav.after_updateBoundCell {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder m}
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    {i : ℕ} (hi : i ∈ lineSet) {isHi : Bool} {kNew : RecordKeys.Key} {rowNew : Fin 12 → Word}
    (hkeyNew : KeyOwned12 tickets (owned.insert (if isHi then hiBnd i else loBnd i) rowNew)
      (if isHi then hiBnd i else loBnd i) kNew)
    (h10 : ∀ oldRow, owned.lookup (if isHi then hiBnd i else loBnd i) = some oldRow → rowNew 10 = oldRow 10) :
    let bAddr := if isHi then hiBnd i else loBnd i
    let owned' := owned.insert bAddr rowNew
    let b' : RecordKeys.Bounds := Function.update m.bounds i
      (if isHi then ((m.bounds i).1, kNew) else (kNew, (m.bounds i).2))
    SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned'
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder { m with bounds := b' } ∧
    owned'.keys = owned.keys ∧
    nonFleet owned' resSet slot = nonFleet owned resSet slot := by
  let bAddr := if isHi then hiBnd i else loBnd i
  let owned' := owned.insert bAddr rowNew
  let b' : RecordKeys.Bounds := Function.update m.bounds i
    (if isHi then ((m.bounds i).1, kNew) else (kNew, (m.bounds i).2))
  have hbInPair : bAddr ∈ ({loBnd i, hiBnd i} : Finset ℕ) := by
    dsimp [bAddr]; cases isHi <;> simp
  have hbInStruct : bAddr ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet := by
    unfold navStructKeys
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, hbInPair⟩))
  have hbNotFleet : bAddr ∉ fleetKeys resSet slot :=
    Finset.disjoint_left.mp hn.structDisjFleet hbInStruct
  have hbNotTk : bAddr ∉ tickets.keys :=
    fun hm => Finset.disjoint_left.mp hn.ticketsDisjStruct hm hbInStruct
  have hbInOwned : bAddr ∈ owned.keys := by
    have hm : bAddr ∈ owned.keys \ fleetKeys resSet slot := hn.ownedPartition.symm ▸ Finset.mem_union_right _ hbInStruct
    exact (Finset.mem_sdiff.mp hm).1
  have hkeys' : owned'.keys = owned.keys := by
    ext x; by_cases hx : x = bAddr
    · subst hx; simp [owned', Finmap.mem_keys, hbInOwned]
    · simp [owned', Finmap.mem_keys, hx]
  have hneReg : ∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c k ref ≠ bAddr :=
    fun k ref href eq => hn.bndDisjReg i hi k ref href (eq ▸ hbInPair)
  have hneNode : ∀ u ∈ rootNodes m.tree.root, ∀ x ∈ nodeOwnKeys addr loExt hiExt pgSlot u, x ≠ bAddr :=
    fun u hu x hx eq => Finset.disjoint_left.mp (hn.nodeDisjBnd u hu i hi) hx (eq ▸ hbInPair)
  have hneOtherBnd : ∀ j ∈ lineSet, j ≠ i → ∀ x ∈ ({loBnd j, hiBnd j} : Finset ℕ), x ≠ bAddr :=
    fun j hj hne x hx eq => Finset.disjoint_left.mp (hn.bndDisj j hj i hi hne) hx (eq ▸ hbInPair)
  have hneTk : ∀ x ∈ tickets.keys, x ≠ bAddr := fun x hx eq => hbNotTk (eq ▸ hx)
  have hneFl : ∀ x ∈ fleetKeys resSet slot, x ≠ bAddr := fun x hx eq => hbNotFleet (eq ▸ hx)
  have hneRes : ∀ r ∈ resSet, r ≠ bAddr := fun r hr => by
    rw [hn.resEq] at hr
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
    exact hneNode u (List.mem_toFinset.mp hu) (addr u) (by simp [nodeOwnKeys])
  have hreg' : Registry.Native.At c e (Barrier.projectN 6 owned') m.db.links :=
    hn.bkt.reg.mono (fun k ref href => by
      rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
      exact congrArg _ (Finmap.lookup_insert_of_ne _ (hneReg k ref href)))
  have hfleet' : FleetRep S owned' resSet slot :=
    hn.bkt.fleet.congr_outside
      (fun r hr rRow rd => ⟨rRow, (Finmap.lookup_insert_of_ne _ (hneRes r hr)).trans rd, rfl, rfl⟩)
      (fun x hx => Finmap.lookup_insert_of_ne _ (hneFl x hx))
  have hclosedNF' : ∀ j row, owned'.lookup j = some row → j ∉ fleetKeys resSet slot →
      ∀ f : Fin 6, ∀ a, row (Fin.castAdd 6 f) = .ptr a →
        a ∈ owned'.keys \ fleetKeys resSet slot ∨ (∃ s ∈ resSet, a = (slot s).header) := by
    intro j row rd hjNF f a hf
    rw [hkeys']
    by_cases hjb : j = bAddr
    · subst hjb
      have hf10 : row (Fin.castAdd 2 (Fin.castAdd 4 f)) = .ptr a := by
        have : Fin.castAdd 2 (Fin.castAdd 4 f) = Fin.castAdd 6 f := Fin.ext rfl
        rw [this]; exact hf
      have haTk : a ∈ tickets.keys := hkeyNew.ptrs row rd (Fin.castAdd 4 f) a hf10
      exact .inl (hn.ownedPartition.symm ▸ Finset.mem_union_left _ haTk)
    · rw [Finmap.lookup_insert_of_ne _ hjb] at rd
      exact hn.bkt.closedNonFleet6 j row rd hjNF f a hf
  have hbkt' : SafeBuckets S c e addr point owned' resSet slot m.db := by
    refine ⟨⟨hreg', hn.bkt.regClosed, fun k ref href => hkeys' ▸ hn.bkt.regIn k ref href, hfleet',
      ?_, hn.bkt.pageInj, ?_, hn.bkt.pointInj, hn.bkt.disjRegFleet, hn.bkt.disjRegRes, hclosedNF'⟩,
      hn.bkt.blanks.copy (fun k ref href => Finmap.lookup_insert_of_ne _ (hneReg k ref href))⟩
    · intro u hu
      obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, hm, hp, hh⟩ := hn.bkt.pages u hu
      exact ⟨hrIn, ⟨hRow, (Finmap.lookup_insert_of_ne _ (hneReg none (.head u) hu)).trans hRd, h3⟩, hm, hp, hh⟩
    · intro idx hidx
      obtain ⟨lRow, lRd, l4, l5⟩ := hn.bkt.lines idx hidx
      exact ⟨lRow, (Finmap.lookup_insert_of_ne _ (hneReg none (.line idx) hidx)).trans lRd, l4, l5⟩
  have htree' : RootAt12 c addr loExt hiExt pgSlot tickets owned' m.tree.extents rootW m.tree.root := by
    cases hrt : m.tree.root with
    | empty => have := hn.tree; rw [hrt] at this; exact this
    | live h t =>
      have ht := hn.tree; rw [hrt] at ht
      refine ⟨ht.1, ht.2.mono (fun _ _ h => h) (fun u hu => ?_)⟩
      have huR : u ∈ rootNodes m.tree.root := by rw [hrt]; exact hu
      refine ⟨Finmap.lookup_insert_of_ne _ (hneNode u huR (addr u) (by simp [nodeOwnKeys])),
        Finmap.lookup_insert_of_ne _ (hneNode u huR (loExt u) (by simp [nodeOwnKeys])),
        Finmap.lookup_insert_of_ne _ (hneNode u huR (hiExt u) (by simp [nodeOwnKeys])),
        fun x row rd => ?_⟩
      rw [Finmap.lookup_insert_of_ne _ (hneNode u huR x (Finset.mem_union_right _ (Finmap.mem_of_lookup_eq_some rd)))]
      have aux : ∀ {h0 : ℕ} {t0 : RecordKeys.Tree h0},
          TreeAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents h0 t0 →
          u ∈ treeNodes h0 t0 → owned.lookup x = some row := by
        intro h0 t0
        induction h0 with
        | zero =>
          rintro ⟨_, hpg0, _⟩ hu0
          simp only [treeNodes, List.mem_singleton] at hu0
          subst hu0; rw [hpg0] at rd; simp at rd
        | succ h0 ih0 =>
          rintro ⟨_, _, _, _, hpgSub0, hch0⟩ hu0
          rcases List.mem_cons.mp hu0 with rfl | hrest
          · exact hpgSub0 x row rd
          · obtain ⟨ch, hchM, huCh⟩ := List.mem_flatMap.mp hrest
            exact ih0 (hch0 ch hchM).2.2 huCh
      exact aux ht.2 hu
  have _ := @h10
  have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, x ≠ bAddr) →
      Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
    intro xs
    induction xs with
    | nil => intro _ _; trivial
    | cons x xs' ih =>
      intro hne ⟨⟨r, rd, hr10⟩, tail⟩
      exact ⟨⟨r, (Finmap.lookup_insert_of_ne _ (hne x (.head _))).trans rd, hr10⟩,
        ih (fun y hy => hne y (.tail _ hy)) tail⟩
  refine ⟨⟨hbkt', htree', hn.nodesNd, hn.nodesFresh, hn.resEq, hn.liveHeads, hn.liveLines,
    fun x row rd => (Finmap.lookup_insert_of_ne _ (hneTk x (Finmap.mem_of_lookup_eq_some rd))).trans (hn.ticketsSub x row rd),
    hn.ticketsDisjFleet, hn.ticketsDisjStruct, hn.structDisjFleet, by rw [hkeys', hn.ownedPartition],
    hn.nodeOwnDisj, hn.nodePageDisjHdr, hn.nodeDisjBnd, hn.bndDisj, hn.bndDistinct,
    hn.nodeDisjReg, hn.bndDisjReg, ?_, hn.nodeOrderPerm, ?_, hn.nodeArHead, hn.lineOrderPerm, ?_, hn.lineArHead,
    hn.freshEmpty⟩, hkeys', by unfold nonFleet; rw [hkeys']⟩
  · intro j hj
    obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, hpt, ⟨tkRow, tkRd, tk6⟩⟩ := hn.lineBounds j hj
    have hjLive : Incidence.Ref.line j ∈ c.nodes.live := (hn.liveLines j).mpr hj
    have htkMem : tkAddr j ∈ tickets.keys := by obtain ⟨r0, rd0, _⟩ := hpt; exact Finmap.mem_of_lookup_eq_some rd0
    refine ⟨⟨lRow, (Finmap.lookup_insert_of_ne _ (hneReg none (.line j) hjLive)).trans lRd, l6, l7⟩, ?_, ?_,
      hpt, ⟨tkRow, (Finmap.lookup_insert_of_ne _ (hneTk (tkAddr j) htkMem)).trans tkRd, tk6⟩⟩
    · by_cases hji : j = i
      · subst hji
        cases isHi with
        | false => simpa [b', bAddr] using hkeyNew
        | true =>
          simp only [Function.update_self, ite_true]
          exact hloB.mono (Finmap.lookup_insert_of_ne _ (hn.bndDistinct j hj))
      · simp only [Function.update_of_ne hji]
        exact hloB.mono (Finmap.lookup_insert_of_ne _ (hneOtherBnd j hj hji (loBnd j) (by simp)))
    · by_cases hji : j = i
      · subst hji
        cases isHi with
        | false =>
          simp only [Function.update_self, Bool.false_eq_true, ite_false]
          exact hhiB.mono (Finmap.lookup_insert_of_ne _ (hn.bndDistinct j hj).symm)
        | true => simpa [b', bAddr] using hkeyNew
      · simp only [Function.update_of_ne hji]
        exact hhiB.mono (Finmap.lookup_insert_of_ne _ (hneOtherBnd j hj hji (hiBnd j) (by simp)))
  · refine hsp _ (fun x hx => ?_) hn.nodeSpine
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact hneNode u (List.mem_toFinset.mp (hn.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hu)) (addr u) (by simp [nodeOwnKeys])
  · refine hsp _ (fun x hx => ?_) hn.lineSpine
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hneReg none (.line j) ((hn.liveLines j).mpr (hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hj))

end DCH.Unified.Bootstrap.PolyNav
