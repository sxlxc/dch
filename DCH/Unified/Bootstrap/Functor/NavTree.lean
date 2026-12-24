module

public import DCH.Unified.Bootstrap.Functor.NodeBounds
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


structure SafeStruct (S : PhysSecondary hp X)
    (c : Registry.Native.Directory) (e : Registry.Native.Extra)
    (addr loExt hiExt loBnd hiBnd tkAddr : ℕ → ℕ)
    (pgSlot : ℕ → PageSlot) (point : ℕ → Point) (tag : Point → ℕ)
    (tickets owned : Rows 12) (resSet lineSet : Finset ℕ) (slot : ℕ → Slot S)
    (nodeArW lineArW : Word) (nodeOrder lineOrder : List ℕ)
    (db : BucketMemory.State V) (bounds : RecordKeys.Bounds)
    (liveNodes : List ℕ) : Prop where
  bkt : SafeBuckets S c e addr point owned resSet slot db
  resEq : resSet = liveNodes.toFinset.image addr
  liveHeads : ∀ u, Incidence.Ref.head u ∈ c.nodes.live ↔ u ∈ liveNodes
  liveLines : ∀ i, Incidence.Ref.line i ∈ c.nodes.live ↔ i ∈ lineSet
  ticketsSub : ∀ i row, tickets.lookup i = some row → owned.lookup i = some row
  ticketsDisjFleet : Disjoint tickets.keys (fleetKeys resSet slot)
  ticketsDisjStruct : Disjoint tickets.keys
    (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet)
  structDisjFleet : Disjoint
    (navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet)
    (fleetKeys resSet slot)
  ownedPartition : owned.keys \ fleetKeys resSet slot =
    tickets.keys ∪ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet
  nodeOwnDisj : ∀ u ∈ liveNodes, ∀ v ∈ liveNodes, u ≠ v →
    Disjoint (nodeOwnKeys addr loExt hiExt pgSlot u) (nodeOwnKeys addr loExt hiExt pgSlot v)
  nodePageDisjHdr : ∀ u ∈ liveNodes,
    Disjoint {addr u, loExt u, hiExt u} (pgSlot u).rows.keys
  nodeDisjBnd : ∀ u ∈ liveNodes, ∀ i ∈ lineSet,
    Disjoint (nodeOwnKeys addr loExt hiExt pgSlot u) {loBnd i, hiBnd i}
  bndDisj : ∀ i ∈ lineSet, ∀ j ∈ lineSet, i ≠ j →
    Disjoint ({loBnd i, hiBnd i} : Finset ℕ) ({loBnd j, hiBnd j} : Finset ℕ)
  bndDistinct : ∀ i ∈ lineSet, loBnd i ≠ hiBnd i
  nodeDisjReg : ∀ u ∈ liveNodes, ∀ k ref, ref ∈ c.nodes.live →
    Registry.Native.loc c k ref ∉ nodeOwnKeys addr loExt hiExt pgSlot u
  bndDisjReg : ∀ i ∈ lineSet, ∀ k ref, ref ∈ c.nodes.live →
    Registry.Native.loc c k ref ∉ ({loBnd i, hiBnd i} : Finset ℕ)
  lineBounds : ∀ i ∈ lineSet,
    (∃ lRow, owned.lookup (c.nodes.address (.line i)) = some lRow ∧
      lRow 6 = .ptr (loBnd i) ∧ lRow 7 = .ptr (hiBnd i)) ∧
    KeyOwned12 tickets owned (loBnd i) (bounds i).1 ∧
    KeyOwned12 tickets owned (hiBnd i) (bounds i).2 ∧
    PointAt12 tickets (tkAddr i) (RecordKeys.Row.ofPoint tag (point i)) ∧
    (∃ tkRow, owned.lookup (tkAddr i) = some tkRow ∧ tkRow 6 = .ptr (c.nodes.address (.line i)))
  nodeOrderPerm : nodeOrder.Nodup ∧ nodeOrder.toFinset = liveNodes.toFinset
  nodeSpine : Arena.SpineAt (F := 10) 10 owned (nodeOrder.map addr)
  nodeArHead : nodeArW = Arena.front (nodeOrder.map addr) .nil
  lineOrderPerm : lineOrder.Nodup ∧ lineOrder.toFinset = lineSet
  lineSpine : Arena.SpineAt (F := 10) 10 owned (lineOrder.map (fun i => c.nodes.address (.line i)))
  lineArHead : lineArW = Arena.front (lineOrder.map (fun i => c.nodes.address (.line i))) .nil
  freshEmpty : ∀ u, u ∉ liveNodes → db.heaps u = SecondaryStore.empty hp.toVerticalHeap

theorem safe_navRep_toStructInv {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder m}
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m) :
    SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder m.db m.bounds (rootNodes m.tree.root) :=
  ⟨hn.bkt, hn.resEq, hn.liveHeads, hn.liveLines, hn.ticketsSub, hn.ticketsDisjFleet,
   hn.ticketsDisjStruct, hn.structDisjFleet, hn.ownedPartition, hn.nodeOwnDisj,
   hn.nodePageDisjHdr, hn.nodeDisjBnd, hn.bndDisj, hn.bndDistinct, hn.nodeDisjReg,
   hn.bndDisjReg, hn.lineBounds, hn.nodeOrderPerm, hn.nodeSpine, hn.nodeArHead,
   hn.lineOrderPerm, hn.lineSpine, hn.lineArHead, hn.freshEmpty⟩

theorem SafeStruct.toNavRep {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      rootW nodeArW lineArW nodeOrder lineOrder m liveNodes}
    (hs : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder m.db m.bounds liveNodes)
    (heq : liveNodes.toFinset = (rootNodes m.tree.root).toFinset)
    (htree : RootAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents rootW m.tree.root)
    (hnd : (rootNodes m.tree.root).Nodup)
    (hfr : ∀ u ∈ rootNodes m.tree.root, u < m.tree.fresh) :
    SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m := by
  have hmem : ∀ u, u ∈ liveNodes ↔ u ∈ rootNodes m.tree.root := fun u => by
    rw [← List.mem_toFinset, heq, List.mem_toFinset]
  have hstEq : navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet =
      navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet := by
    simp [navStructKeys, heq]
  exact ⟨hs.bkt, htree, hnd, hfr, heq ▸ hs.resEq,
    fun u => (hs.liveHeads u).trans (hmem u), hs.liveLines,
    hs.ticketsSub, hs.ticketsDisjFleet, hstEq.symm ▸ hs.ticketsDisjStruct,
    hstEq.symm ▸ hs.structDisjFleet, hstEq.symm ▸ hs.ownedPartition,
    fun u hu v hv => hs.nodeOwnDisj u ((hmem u).mpr hu) v ((hmem v).mpr hv),
    fun u hu => hs.nodePageDisjHdr u ((hmem u).mpr hu),
    fun u hu => hs.nodeDisjBnd u ((hmem u).mpr hu),
    hs.bndDisj, hs.bndDistinct,
    fun u hu => hs.nodeDisjReg u ((hmem u).mpr hu),
    hs.bndDisjReg, hs.lineBounds,
    ⟨hs.nodeOrderPerm.1, hs.nodeOrderPerm.2.trans heq⟩,
    hs.nodeSpine, hs.nodeArHead, hs.lineOrderPerm, hs.lineSpine, hs.lineArHead,
    fun u hu => hs.freshEmpty u (fun hm => hu ((hmem u).mp hm))⟩

theorem SafeStruct.congr_liveNodes {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      nodeArW lineArW nodeOrder lineOrder db bounds live1 live2}
    (hs : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds live1)
    (heq : live1.toFinset = live2.toFinset) :
    SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds live2 := by
  have hmem : ∀ u, u ∈ live1 ↔ u ∈ live2 := fun u => by
    rw [← List.mem_toFinset, heq, List.mem_toFinset]
  have hstEq : navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot live2 lineSet =
      navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot live1 lineSet := by
    simp [navStructKeys, heq]
  exact ⟨hs.bkt, heq ▸ hs.resEq,
    fun u => (hs.liveHeads u).trans (hmem u), hs.liveLines,
    hs.ticketsSub, hs.ticketsDisjFleet, hstEq.symm ▸ hs.ticketsDisjStruct,
    hstEq.symm ▸ hs.structDisjFleet, hstEq.symm ▸ hs.ownedPartition,
    fun u hu v hv => hs.nodeOwnDisj u ((hmem u).mpr hu) v ((hmem v).mpr hv),
    fun u hu => hs.nodePageDisjHdr u ((hmem u).mpr hu),
    fun u hu => hs.nodeDisjBnd u ((hmem u).mpr hu),
    hs.bndDisj, hs.bndDistinct,
    fun u hu => hs.nodeDisjReg u ((hmem u).mpr hu),
    hs.bndDisjReg, hs.lineBounds,
    ⟨hs.nodeOrderPerm.1, hs.nodeOrderPerm.2.trans heq⟩,
    hs.nodeSpine, hs.nodeArHead, hs.lineOrderPerm, hs.lineSpine, hs.lineArHead,
    fun u hu => hs.freshEmpty u (fun hm => hu ((hmem u).mp hm))⟩

theorem SafeStruct.split_nodePage {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    (hs : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    {u : ℕ} (hu : u ∈ liveNodes)
    (hpgSub : ∀ i row, (pgSlot u).rows.lookup i = some row → owned.lookup i = some row) :
    let pgU := (pgSlot u).rows
    let ownedRest := dropKeys owned pgU.keys
    owned = pgU ∪ ownedRest ∧ pgU.Disjoint ownedRest ∧
    (∀ i row, tickets.lookup i = some row → ownedRest.lookup i = some row) ∧
    (∀ v ∈ liveNodes, ownedRest.lookup (addr v) = owned.lookup (addr v) ∧
      ownedRest.lookup (loExt v) = owned.lookup (loExt v) ∧
      ownedRest.lookup (hiExt v) = owned.lookup (hiExt v)) ∧
    (∀ v ∈ liveNodes, v ≠ u → ∀ i ∈ (pgSlot v).rows.keys, ownedRest.lookup i = owned.lookup i) ∧
    (∀ i ∈ fleetKeys resSet slot, ownedRest.lookup i = owned.lookup i) ∧
    (∀ k ref, ref ∈ c.nodes.live →
      ownedRest.lookup (Registry.Native.loc c k ref) = owned.lookup (Registry.Native.loc c k ref)) ∧
    (∀ i ∈ lineSet, ownedRest.lookup (loBnd i) = owned.lookup (loBnd i) ∧
      ownedRest.lookup (hiBnd i) = owned.lookup (hiBnd i)) := by
  intro pgU ownedRest
  have hpgInStruct : pgU.keys ⊆ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot liveNodes lineSet := by
    intro x hx
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, Finset.mem_union_right _ hx⟩))
  have hdis : pgU.Disjoint ownedRest := fun x hx1 hx2 => by
    have h1 : ownedRest.lookup x = none := by
      simp [ownedRest, dropKeys_lookup, Finmap.mem_keys.mpr hx1]
    exact Option.some_ne_none _ ((Finmap.mem_iff.mp hx2).choose_spec.symm.trans h1)
  have heq : owned = pgU ∪ ownedRest := by
    apply Finmap.ext_lookup; intro x
    by_cases hx : x ∈ pgU
    · obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hx
      rw [Finmap.lookup_union_left hx, rd, hpgSub x row rd]
    · have hxk : x ∉ pgU.keys := fun m => hx (Finmap.mem_keys.mp m)
      rw [Finmap.lookup_union_right hx, dropKeys_lookup, ite_eq_right hxk]
  have hnot_lk : ∀ x, x ∉ pgU.keys → ownedRest.lookup x = owned.lookup x := fun x hx => by
    rw [dropKeys_lookup, ite_eq_right hx]
  refine ⟨heq, hdis, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i row rd
    have hnot : i ∉ pgU.keys := fun hmP =>
      Finset.disjoint_left.mp hs.ticketsDisjStruct (Finmap.mem_of_lookup_eq_some rd) (hpgInStruct hmP)
    exact (hnot_lk i hnot).trans (hs.ticketsSub i row rd)
  · intro v hv
    have hnot3 : ∀ a ∈ ({addr v, loExt v, hiExt v} : Finset ℕ), a ∉ pgU.keys := by
      intro a ha hpgA
      by_cases hvu : v = u
      · subst hvu; exact Finset.disjoint_left.mp (hs.nodePageDisjHdr v hv) ha hpgA
      · exact Finset.disjoint_left.mp (hs.nodeOwnDisj v hv u hu hvu)
          (Finset.mem_union_left _ ha) (Finset.mem_union_right _ hpgA)
    exact ⟨hnot_lk _ (hnot3 _ (by simp)), hnot_lk _ (hnot3 _ (by simp)), hnot_lk _ (hnot3 _ (by simp))⟩
  · intro v hv hvu i hi
    have hnot : i ∉ pgU.keys := fun hpgI =>
      Finset.disjoint_left.mp (hs.nodeOwnDisj v hv u hu hvu)
        (Finset.mem_union_right _ hi)
        (Finset.mem_union_right _ hpgI)
    exact hnot_lk i hnot
  · intro i hi
    have hnot : i ∉ pgU.keys := fun hpgI =>
      Finset.disjoint_left.mp hs.structDisjFleet (hpgInStruct hpgI) hi
    exact hnot_lk i hnot
  · intro k ref href
    have hnot : Registry.Native.loc c k ref ∉ pgU.keys := fun hpgI =>
      hs.nodeDisjReg u hu k ref href (Finset.mem_union_right _ hpgI)
    exact hnot_lk _ hnot
  · intro i hi
    have hnotL : loBnd i ∉ pgU.keys := fun hpgI =>
      Finset.disjoint_left.mp (hs.nodeDisjBnd u hu i hi) (Finset.mem_union_right _ hpgI) (by simp)
    have hnotH : hiBnd i ∉ pgU.keys := fun hpgI =>
      Finset.disjoint_left.mp (hs.nodeDisjBnd u hu i hi) (Finset.mem_union_right _ hpgI) (by simp)
    exact ⟨hnot_lk _ hnotL, hnot_lk _ hnotH⟩

end DCH.Unified.Bootstrap.PolyNavZipper
