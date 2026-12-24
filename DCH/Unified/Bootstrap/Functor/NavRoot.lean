module

public import DCH.Unified.Bootstrap.Functor.NavUp
public import DCH.Unified.Bootstrap.PolyNavPut
import all DCH.Unified.Bootstrap.PolyNavPut
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNav
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open Cslib.Algorithms.Lean
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageEdit
open DCH.Unified.Bootstrap.PolyPageRepair
open DCH.Unified.Bootstrap.PolyNavSplit
open DCH.Unified.Bootstrap.PolyNavAlloc
open DCH.Unified.Bootstrap.PolyNavZipper
open DCH.Unified.Bootstrap.PolyNavPutStep
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem safe_putRootFinishTwo_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned evRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {hRoot rootPar : ℕ} {tRoot a b2 : RecordKeys.Tree hRoot}
    {evs : List RecordKeys.Event} {fresh : ℕ} {ws : List RecordKeys.Site}
    {extents0 : ℕ → RecordKeys.Site} {evAddrs : List ℕ} {pend : Bool}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = evRows ∪ (owned ∪ frame))
    (hdisEO : evRows.Disjoint owned) (hdisEF : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevQ : EventQueue c loExt hiExt evRows pend (s.reg (nR S 16)) (s.reg (nR S 14)) evs.reverse evAddrs)
    (hevsOk : EventsOk liveNodes (growthNodes hRoot (.two a b2)) rootPar pend loExt hiExt tag tickets owned evs.reverse)
    (hevParInit : ∀ ev ∈ (if pend then evs.reverse.dropLast else evs.reverse), ev.parent ∈ liveNodes)
    (hevParLast : pend = true → ∀ evLast, evs.reverse.getLast? = some evLast → evLast.parent = rootPar)
    (hpendIff : pend = true ↔ evs ≠ [])
    (hm : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (AscentPath.top (t := tRoot)) ⟨.two a b2, evs, fresh⟩ (RecordKeys.publish extents0 ws))
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (heNil : ∀ k ref i, e k ref i = .nil)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r12 : s.reg (nR S 12) = .ptr (addr (nodeId hRoot a)))
    (r13 : s.reg (nR S 13) = .ptr (addr (nodeId hRoot b2)))
    (r19 : s.reg (nR S 19) = .nil) :
    let p := RecordKeys.pair rootPar a b2
    let stNew : RecordKeys.State := ⟨.live (hRoot + 1) p, fresh,
      RecordKeys.publish extents0 (RecordKeys.self (hRoot + 1) p :: ws)⟩
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' evRows' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (rootW' nodeArW' : Word)
      (nodeOrder' : List ℕ) (work : ℕ),
      (putRootFinishTwo S).Runs s t work (s.size + S.spaceC + 20) ∧
      work ≤ S.rate + 700 ∧
      t.heap = evRows' ∪ (owned' ∪ frame) ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧ owned'.Disjoint frame ∧
      evRows'.keys = evAddrs.toFinset ∧
      EventChain c' loExt' hiExt' evRows' (t.reg (nR S 16)) evs.reverse evAddrs ∧
      SafeNav S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder ⟨stNew, db, bounds⟩ ∧
      rootPageLinked stNew.root ∧
      treeValidKeys tag (hRoot + 1) p ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes stNew.root) ∧
      (∀ k ref i, e' k ref i = .nil) ∧
      (∀ ev ∈ evs.reverse,
        ev.old ∈ rootNodes stNew.root ∧ ev.sibling ∈ rootNodes stNew.root ∧
        ev.parent ∈ rootNodes stNew.root ∧
        (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
        KeyOwned12 tickets owned' (hiExt' ev.old) ev.leftHigh ∧
        KeyOwned12 tickets owned' (loExt' ev.sibling) ev.rightLow) ∧
      nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 18 ∧
      fleetCap resSet' slot' = fleetCap resSet slot + S.spaceC ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧ t.reg (nR S 15) = rootW' ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  intro p stNew
  obtain ⟨hlnkA, hvalA, htA, hlnkB, hvalB, htB⟩ := hm.growthOk
  have hliveEqTop : liveNodes.toFinset = (growthNodes hRoot (.two a b2)).toFinset := by
    simpa [AscentPath.outsideNodes] using hm.liveEq
  have haLive : nodeId hRoot a ∈ liveNodes := List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr
    (List.mem_append_left _ (nodeId_mem_treeNodes hRoot a)))
  have hbLive : nodeId hRoot b2 ∈ liveNodes := List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr
    (List.mem_append_right _ (nodeId_mem_treeNodes hRoot b2)))
  obtain ⟨_, _, _, hnA⟩ := treeAt12_root_node htA
  obtain ⟨_, _, _, hnB⟩ := treeAt12_root_node htB
  obtain ⟨s10, pgRoot, ndF, arenaRoot, wA, stepA, hwA, hs10Heap, hdisPR_E, hdisPR_O, hdisPR_F,
      hs10Sz, hpgRootAt, hs10_e0, hs10_e15, hs10KeepS⟩ :=
    putRootBuildPage_runs S s hheap hdisEO hdisEF hdisOF hm.inv.ticketsSub hnA hnB r12 r13 r19
  let ownedMid : Rows 12 := pgRoot ∪ owned
  let frameExt : Rows 12 := evRows ∪ frame
  have hdisMid_FE : ownedMid.Disjoint frameExt :=
    rows_disj_union_left.mpr ⟨rows_disj_union_right.mpr ⟨hdisPR_E, hdisPR_F⟩,
      rows_disj_union_right.mpr ⟨rows_disj_symm hdisEO, hdisOF⟩⟩
  obtain ⟨ndFRow, loRootA, hiRootA, hndFRd, hndF4, hndF5, _, _, hloRootK, hhiRootK⟩ := hpgRootAt.tree.extrema
  have hndFRd10 : s10.heap.lookup ndF = some ndFRow := by
    rw [hs10Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some hndFRd))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hndFRd), hndFRd]
  let s11 := ((((s10.put (nR S 0) (.ptr loRootA)).put (nR S 1) (.ptr hiRootA)).put
    (nR S 2) (.ptr ndF)).put (nR S 3) (.ptr ndF)).put (nR S 4) (.scalar 2)
  have hev11 : (ops [.read (embPage S (pReg 0)) 4 (nR S 0),
           .read (embPage S (pReg 0)) 5 (nR S 1),
           .assignment (.copy (embPage S (pReg 0)) (nR S 2)),
           .assignment (.copy (embPage S (pReg 15)) (nR S 3)),
           .assignment (.constant 2 (nR S 4))] : Script (NavRegs S) 12).exec s10 = some s11 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs10_e0, hs10_e15, hndFRd10, hndF4, hndF5,
      (nR_ne_embPage S _ _).symm, s11]
  have step11 := ((ops _).sound (nR S 17) hev11).1
  have hcost11 : (ops [.read (embPage S (pReg 0)) 4 (nR S 0),
           .read (embPage S (pReg 0)) 5 (nR S 1),
           .assignment (.copy (embPage S (pReg 0)) (nR S 2)),
           .assignment (.copy (embPage S (pReg 15)) (nR S 3)),
           .assignment (.constant 2 (nR S 4))] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  have hs11Keep : ∀ k : Fin 20, 5 ≤ k.val → s11.reg (nR S k) = s10.reg (nR S k) := fun k hk => by
    have h0 : k ≠ 0 := fun e => by subst e; omega
    have h1 : k ≠ 1 := fun e => by subst e; omega
    have h2 : k ≠ 2 := fun e => by subst e; omega
    have h3 : k ≠ 3 := fun e => by subst e; omega
    have h4 : k ≠ 4 := fun e => by subst e; omega
    simp [s11, Store.put, nR_eq_iff, h0, h1, h2, h3, h4]
  have hpgDisFl : Disjoint pgRoot.keys (fleetKeys resSet slot) := by
    rw [Finset.disjoint_left]; intro x hxP hxF
    exact hdisPR_O x (Finmap.mem_keys.mp hxP) (Finmap.mem_keys.mp (hm.inv.bkt.fleet.keys_sub hxF))
  have hchNF : ∀ e0 ∈ pageItems p.2.dir, addr (nodeId hRoot e0.data) ∈ owned.keys \ fleetKeys resSet slot := by
    intro e0 he0
    have hmem : nodeId hRoot e0.data ∈ liveNodes := by
      simp only [p, RecordKeys.pair, RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at he0
      rcases he0 with rfl | rfl
      · rwa [entry_data_eq]
      · rwa [entry_data_eq]
    rw [hm.inv.ownedPartition]
    exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_biUnion.mpr ⟨_, List.mem_toFinset.mpr hmem, by simp [nodeOwnKeys]⟩)))
  have hbktMid : SafeBuckets S c e addr point ownedMid resSet slot db :=
    SafeBuckets.absorb_nonFleet hm.inv.bkt hdisPR_O (fun j row rd fk a0 hf =>
      .inl (pageAt12_closed6 hpgRootAt (hm.inv.ownedPartition.symm ▸ Finset.subset_union_left) hchNF hpgDisFl j row rd fk a0 hf))
  have htkSubMid : ∀ i r, tickets.lookup i = some r → ownedMid.lookup i = some r := fun i r rd => by
    have h1 := hm.inv.ticketsSub i r rd
    rw [Finmap.lookup_union_right (fun m => hdisPR_O i m (Finmap.mem_of_lookup_eq_some h1)), h1]
  have hrpNotLive : rootPar ∉ liveNodes := fun hm0 => (hm.liveFresh rootPar hm0).2 rfl
  have hrpFresh : Incidence.Ref.head rootPar ∉ c.nodes.live := fun hm0 => hrpNotLive ((hm.inv.liveHeads rootPar).mp hm0)
  have hrpEmpty : db.heaps rootPar = SecondaryStore.empty hp.toVerticalHeap := hm.inv.freshEmpty rootPar hrpNotLive
  have hloS11 : KeyOwned12 tickets s11.heap loRootA p.2.dir.low := by
    have ⟨r0, rd0, _⟩ := hloRootK
    refine hloRootK.mono ?_
    change s10.heap.lookup loRootA = pgRoot.lookup loRootA
    rw [hs10Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd0))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd0)]
  have hhiS11 : KeyOwned12 tickets s11.heap hiRootA p.2.dir.high := by
    have ⟨r0, rd0, _⟩ := hhiRootK
    refine hhiRootK.mono ?_
    change s10.heap.lookup hiRootA = pgRoot.lookup hiRootA
    rw [hs10Heap, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd0))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd0)]
  have hndFInMidNF : ndF ∈ ownedMid.keys \ fleetKeys resSet slot := by
    have hmP : ndF ∈ pgRoot.keys := Finmap.mem_of_lookup_eq_some hndFRd
    exact Finset.mem_sdiff.mpr ⟨by rw [Finmap.keys_union]; exact Finset.mem_union_left _ hmP,
      Finset.disjoint_left.mp hpgDisFl hmP⟩
  obtain ⟨s12, c', rRoot, loER, hiER, aHdr, ownedR, regRows, owned', w12, run12, hw12, hs12h, hdisO'_FE,
      hrNotMid, hloNotMid, hhiNotMid, hrNeLo, hrNeHi, hloNeHi, hownRKeys, hownRDisMid, haNeR, haNeLo, haNeHi,
      hregDisMid, hregDisOR, hrNotReg, hloNotReg, hhiNotReg, hc'Live, hc'Stable, hregCells, hown'Keys,
      hown'Old, hnodeRoot, hr10, hbkt', hnf12, hcap12, hcred12, hs12_5, hs12_6, _, _, hs12Keep, hregCl6⟩ :=
    safe_allocDirNode_runs S (loExt := loExt) (hiExt := hiExt) (u := rootPar) (arity := 2)
      (dirW := .ptr ndF) (pgArW := .ptr ndF) (nodeArW := nodeArW)
      s11 hs10Heap hdisMid_FE hbktMid htkSubMid hm.inv.ticketsDisjFleet hrpFresh hrpEmpty hloS11 hhiS11
      (fun a0 h0 => by cases h0; exact hndFInMidNF) (fun a0 h0 => by cases h0; exact hndFInMidNF)
      (by simp [s11, Store.put, nR_eq_iff]) (by simp [s11, Store.put, nR_eq_iff])
      (by simp [s11, Store.put, nR_eq_iff]) (by simp [s11, Store.put, nR_eq_iff])
      (by simp [s11, Store.put])
      ((hs11Keep 5 (by decide)).trans ((hs10KeepS 5 (by simp)).trans r5))
  have hs11Sz : s11.size = s.size + 11 := hs10Sz
  have hs12Sz : s12.size ≤ s.size + S.spaceC + 20 := by have := run12.output_size; omega
  let newPgSlot : PageSlot := ⟨pgRoot, ndF, .ptr ndF, arenaRoot⟩
  let addr' := Function.update addr rootPar rRoot
  let loExt' := Function.update loExt rootPar loER
  let hiExt' := Function.update hiExt rootPar hiER
  let pgSlot' := Function.update pgSlot rootPar newPgSlot
  let resSet' := insert rRoot resSet
  let slot' := Function.update slot rRoot ⟨aHdr, S.emptyState, ownedR⟩
  have hst' := SafeStruct.add_node hm.inv newPgSlot rfl hrpNotLive hdisPR_O
    hrNotMid hloNotMid hhiNotMid hrNeLo hrNeHi hloNeHi hownRKeys hownRDisMid haNeR haNeLo haNeHi
    hregDisMid hregDisOR hrNotReg hloNotReg hhiNotReg hc'Live hc'Stable hregCells hown'Keys
    hown'Old hr10 hbkt'
  have hiso' : PagesIsolated addr' pgSlot' owned' resSet' slot' (rootPar :: liveNodes) := by
    refine PagesIsolated.safe_of_add_node newPgSlot rfl hm.inv hiso hrpNotLive hdisPR_O
      hrNotMid hloNotMid hhiNotMid hownRKeys hownRDisMid hregDisMid hown'Keys hown'Old
      hnodeRoot hbkt' hregCl6
      (fun a0 h0 => by cases h0; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hndFRd))
      (fun a0 h0 => by cases h0; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hndFRd))
      (fun j row rd fk a0 hf => ?_)
    have hf10 : row (Fin.castAdd 2 (Fin.castAdd 4 fk)) = .ptr a0 := by
      have : Fin.castAdd 2 (Fin.castAdd 4 fk) = Fin.castAdd 6 fk := Fin.ext rfl; rwa [this]
    rcases hpgRootAt.tree.closed09 j (hpgRootAt.keys ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
        row rd (Fin.castAdd 4 fk) a0 hf10 with h1 | h2 | ⟨e0, he0, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hpgRootAt.keys.symm ▸ h1))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
    · have hmem : nodeId hRoot e0.data ∈ liveNodes := by
        simp only [RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at he0
        rcases he0 with rfl | rfl <;> rwa [entry_data_eq]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem addr (List.mem_toFinset.mpr hmem))
  have hnf' : nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 18 := by
    have hcR := pageAt12_card_eq hpgRootAt
    have hlenR : (pageItems (RecordKeys.Page.link (.tip (RecordKeys.entry hRoot a)) (.tip (RecordKeys.entry hRoot b2)))).length = 2 := rfl
    rw [hlenR] at hcR
    have hnfMid : nonFleet ownedMid resSet slot = nonFleet owned resSet slot + pgRoot.keys.card := by
      unfold nonFleet ownedMid
      rw [Finmap.keys_union, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hpgDisFl,
        Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
          hdisPR_O x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (Finset.mem_sdiff.mp h2).1))]
      omega
    dsimp only [ownedMid] at hnfMid
    dsimp only [resSet', slot'] at hnf12 ⊢
    clear * - hcR hnfMid hnf12; omega
  have hown'OfO : ∀ j ∈ owned.keys, owned'.lookup j = owned.lookup j := fun j hj => by
    have h1 := hown'Old j (by rw [Finmap.keys_union]; exact Finset.mem_union_right _ hj)
    rw [h1, Finmap.lookup_union_right (fun m => hdisPR_O j m (Finmap.mem_keys.mp hj))]
  have hown'OfPg : ∀ j row, pgRoot.lookup j = some row → owned'.lookup j = some row := fun j row rd => by
    have hmem := Finmap.mem_of_lookup_eq_some rd
    have h1 := hown'Old j (by rw [Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr hmem))
    rw [h1, Finmap.lookup_union_left hmem, rd]
  have hliveSub : ∀ v ∈ growthNodes hRoot (.two a b2), v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr hv)
  have hneRP_live : ∀ v ∈ liveNodes, v ≠ rootPar := fun v hv eq => hrpNotLive (eq ▸ hv)
  have hownNodeKeep : ∀ v ∈ liveNodes,
      owned'.lookup (addr v) = owned.lookup (addr v) ∧
      owned'.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned'.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned'.lookup i = owned.lookup i := fun v hv => by
    have hmemO : ∀ a0 ∈ nodeOwnKeys addr loExt hiExt pgSlot v, a0 ∈ owned.keys := fun a0 ha0 =>
      (Finset.mem_sdiff.mp (hm.inv.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha0⟩))))).1
    exact ⟨hown'OfO _ (hmemO _ (by simp [nodeOwnKeys])),
      hown'OfO _ (hmemO _ (by simp [nodeOwnKeys])),
      hown'OfO _ (hmemO _ (by simp [nodeOwnKeys])),
      fun i hi => hown'OfO i (hmemO i (Finset.mem_union_right _ hi))⟩
  have htreeA' : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' stNew.extents hRoot a :=
    treeAt12_congr_full htA
      (fun v hv => hc'Stable none (.head v) ((hm.inv.liveHeads v).mpr (hliveSub v (List.mem_append_left _ hv))))
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_left _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_left _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_left _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_left _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_left _ hv))) ..)
      (fun v hv => hownNodeKeep v (hliveSub v (List.mem_append_left _ hv)))
  have htreeB' : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' stNew.extents hRoot b2 :=
    treeAt12_congr_full htB
      (fun v hv => hc'Stable none (.head v) ((hm.inv.liveHeads v).mpr (hliveSub v (List.mem_append_right _ hv))))
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_right _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_right _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_right _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_right _ hv))) ..)
      (fun v hv => Function.update_of_ne (hneRP_live v (hliveSub v (List.mem_append_right _ hv))) ..)
      (fun v hv => hownNodeKeep v (hliveSub v (List.mem_append_right _ hv)))
  have hrootNodesEq : rootNodes stNew.root = rootPar :: growthNodes hRoot (.two a b2) := by
    simp [stNew, rootNodes, treeNodes, p, RecordKeys.pair, RecordKeys.Page.link, pageItems, growthNodes, entry_data_eq]
  have hliveFinEq : (rootPar :: liveNodes).toFinset = (rootNodes stNew.root).toFinset := by
    rw [hrootNodesEq, List.toFinset_cons, List.toFinset_cons, hliveEqTop]
  have hrootNd : (rootNodes stNew.root).Nodup := by
    rw [hrootNodesEq]; exact List.nodup_cons.mpr ⟨fun hm0 => hrpNotLive (hliveSub _ hm0), hm.growthNd⟩
  have hrootFresh : ∀ u ∈ rootNodes stNew.root, u < stNew.fresh := fun u hu => by
    rw [hrootNodesEq] at hu
    rcases List.mem_cons.mp hu with rfl | hG
    · exact hm.rootParLt
    · exact (hm.liveFresh u (hliveSub u hG)).1
  have htreeP : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' stNew.extents (hRoot + 1) p := by
    refine ⟨by simpa [p, RecordKeys.pair, pgSlot', newPgSlot] using hnodeRoot, rfl, by simp [stNew, RecordKeys.publish, p, RecordKeys.self],
      by
        simp only [p, RecordKeys.pair, pgSlot', Function.update_self, newPgSlot]
        refine pageAt12_congr_childAddr hpgRootAt fun ch hch => ?_
        simp only [RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hch
        rcases hch with rfl | rfl
        · rw [entry_data_eq]; exact (Function.update_of_ne (hneRP_live _ haLive) ..).symm
        · rw [entry_data_eq]; exact (Function.update_of_ne (hneRP_live _ hbLive) ..).symm,
      by simp only [p, RecordKeys.pair, pgSlot', Function.update_self, newPgSlot]; exact hown'OfPg,
      fun ch hch => ?_⟩
    simp only [p, RecordKeys.pair, RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl
    · rw [entry_data_eq]; exact ⟨rfl, rfl, htreeA'⟩
    · rw [entry_data_eq]; exact ⟨rfl, rfl, htreeB'⟩
  have hnav' : SafeNav S c' (Registry.Native.moreExtra e (.head rootPar)) addr' loExt' hiExt'
      loBnd hiBnd tkAddr pgSlot' point tag tickets owned' resSet' lineSet slot' (.ptr rRoot) (.ptr rRoot)
      lineArW (rootPar :: nodeOrder) lineOrder ⟨stNew, db, bounds⟩ :=
    hst'.toNavRep hliveFinEq ⟨by simp [nodeId, p, RecordKeys.pair, addr'], htreeP⟩ hrootNd hrootFresh
  have hlnkP : rootPageLinked stNew.root := by
    refine ⟨pageLinked_link trivial trivial, fun ch hch => ?_⟩
    simp only [p, RecordKeys.pair, RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl <;> rwa [entry_data_eq]
  have hvalP : treeValidKeys tag (hRoot + 1) p := by
    refine ⟨pageValidKeys_link (treeValidKeys_entry hvalA) (treeValidKeys_entry hvalB), fun ch hch => ?_⟩
    simp only [p, RecordKeys.pair, RecordKeys.Page.link, pageItems, List.cons_append, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at hch
    rcases hch with rfl | rfl <;> rwa [entry_data_eq]
  have hisoRoot : PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes stNew.root) := by
    intro v hv; exact hiso' v (List.mem_toFinset.mp (hliveFinEq.symm ▸ List.mem_toFinset.mpr hv))
  have hevQ12 : EventQueue c' loExt' hiExt' evRows pend (s.reg (nR S 16)) (s.reg (nR S 14)) evs.reverse evAddrs := by
    refine hevQ.mono_dir (fun ev hev => ?_)
      (fun ev hev => Function.update_of_ne (hneRP_live _ (hliveSub _ (hevsOk ev hev).1)) ..)
      (fun ev hev => Function.update_of_ne (hneRP_live _ (hliveSub _ (hevsOk ev hev).2.1)) ..)
    refine ⟨hc'Stable none (.head ev.old) ((hm.inv.liveHeads _).mpr (hliveSub _ (hevsOk ev hev).1)),
      hc'Stable none (.head ev.sibling) ((hm.inv.liveHeads _).mpr (hliveSub _ (hevsOk ev hev).2.1)),
      fun hcase => hc'Stable none (.head ev.parent) ((hm.inv.liveHeads _).mpr ?_)⟩
    cases pend with
    | false => exact hevParInit ev hev
    | true =>
      rcases hcase with h0 | hdrop
      · cases h0
      · exact hevParInit ev hdrop
  have hevsOk' : ∀ ev ∈ evs.reverse,
      ev.old ∈ rootNodes stNew.root ∧ ev.sibling ∈ rootNodes stNew.root ∧
      ev.parent ∈ rootNodes stNew.root ∧
      (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
      KeyOwned12 tickets owned' (hiExt' ev.old) ev.leftHigh ∧
      KeyOwned12 tickets owned' (loExt' ev.sibling) ev.rightLow := by
    intro ev hev
    obtain ⟨ho, hs, hp, vh, vl, kh, kl⟩ := hevsOk ev hev
    refine ⟨hrootNodesEq.symm ▸ List.mem_cons_of_mem _ ho,
      hrootNodesEq.symm ▸ List.mem_cons_of_mem _ hs,
      ?_, vh, vl,
      by rw [show hiExt' ev.old = hiExt ev.old from Function.update_of_ne (hneRP_live _ (hliveSub _ ho)) ..]
         exact kh.mono (hownNodeKeep _ (hliveSub _ ho)).2.2.1,
      by rw [show loExt' ev.sibling = loExt ev.sibling from Function.update_of_ne (hneRP_live _ (hliveSub _ hs)) ..]
         exact kl.mono (hownNodeKeep _ (hliveSub _ hs)).2.1⟩
    rcases hp with hL | ⟨_, _, hR⟩
    · exact List.mem_toFinset.mp (hliveFinEq ▸ List.mem_toFinset.mpr (List.mem_cons_of_mem _ hL))
    · rw [hR, hrootNodesEq]; exact List.mem_cons_self
  have hdisE_O' : evRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp hdisO'_FE).1
  have hdisO'_F : owned'.Disjoint frame := (rows_disj_union_right.mp hdisO'_FE).2
  have hs12HeapEq : s12.heap = evRows ∪ (owned' ∪ frame) := by
    rw [hs12h]
    apply Finmap.ext_lookup; intro x
    by_cases ho : x ∈ owned'
    · rw [Finmap.lookup_union_left ho, Finmap.lookup_union_right (fun m => hdisE_O' x m ho), Finmap.lookup_union_left ho]
    · rw [Finmap.lookup_union_right ho]
      by_cases he : x ∈ evRows
      · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
      · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he, Finmap.lookup_union_right ho]
  have hs12KeepS : ∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      s12.reg (nR S k) = s.reg (nR S k) := fun k hk =>
    (hs12Keep k (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
      ((hs11Keep k (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
        (hs10KeepS k (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;> simp)))
  have hs12_19 : s12.reg (nR S 19) = .nil := (hs12KeepS 19 (by simp)).trans r19
  have hs12_14 : s12.reg (nR S 14) = s.reg (nR S 14) := hs12KeepS 14 (by simp)
  have hs12_16 : s12.reg (nR S 16) = s.reg (nR S 16) := hs12KeepS 16 (by simp)
  have hstep1314 : ∃ (t : Store (NavRegs S) 12) (evRows' : Rows 12),
      (Routine.seq (nR S 17)
        (Routine.branch (.equal (nR S 14) (nR S 19))
          ((ops [] : Script (NavRegs S) 12).code (nR S 17))
          ((ops [.read (nR S 6) 8 (nR S 0),
                 .write (nR S 14) 2 (nR S 0)] : Script (NavRegs S) 12).code (nR S 17)))
        ((assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).code (nR S 17))).Runs s12 t 8 s12.size ∧
      t.heap = evRows' ∪ (owned' ∪ frame) ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧
      evRows'.keys = evAddrs.toFinset ∧
      EventChain c' loExt' hiExt' evRows' (t.reg (nR S 16)) evs.reverse evAddrs ∧
      t.reg (nR S 5) = .ptr rRoot ∧ t.reg (nR S 15) = .ptr rRoot ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
    cases hevs : evs with
    | nil =>
      have hpendF : pend = false := by
        cases hp : pend with
        | false => rfl
        | true => exact absurd (hpendIff.mp hp) (by simp [hevs])
      subst hpendF; rw [hevs] at hevQ12
      rcases hevQ12 with ⟨_, rfl, h16, h14, _⟩ | ⟨_, _, _, _, _, hbad, _⟩
      · have hbr : (Comparison.equal (nR S 14) (nR S 19)).target s12 = some true := by
          simp [Comparison.target, hs12_14, h14, hs12_19]
        have step13a : ((ops [] : Script (NavRegs S) 12).code (nR S 17)).Runs s12 s12 0 s12.size :=
          ((ops [] : Script (NavRegs S) 12).sound (nR S 17) rfl).1
        let t := s12.put (nR S 15) (.ptr rRoot)
        have hev14 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).exec s12 = some t := by
          simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, hs12_6, t]
        have step14 := ((assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).sound (nR S 17) hev14).1
        have hcost14 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
        have hrun := Routine.seq_runs (nR S 17) (Routine.branch_runs
          (Q := (ops [.read (nR S 6) 8 (nR S 0), .write (nR S 14) 2 (nR S 0)] :
            Script (NavRegs S) 12).code (nR S 17)) hbr step13a) step14
        refine ⟨t, evRows, hrun.mono (by omega) (by simp), hs12HeapEq, hdisE_O', hdisEF, hevKeys,
          by simp [t, Store.put, nR_eq_iff, hs12_16, h16, EventChain],
          by simp [t, Store.put, nR_eq_iff, hs12_5], by simp [t, Store.put],
          fun k hk => (Function.update_of_ne (nR_ne (by rcases hk with rfl | rfl | rfl | rfl <;> decide)) ..).trans
            (hs12KeepS k (by rcases hk with rfl | rfl | rfl | rfl <;> simp))⟩
      · simp at hbad
    | cons ev0 evRest =>
      have hpendT : pend = true := hpendIff.mpr (by simp [hevs])
      subst hpendT
      rcases hevQ12 with ⟨hbad, _⟩ | ⟨evsInit, evLast, addrsInit, pLast, rowLast, hevEq, haddrEq,
          htl, hrdLast, l0, l1, l2, l3, l4, l5, hnot, hch⟩
      · simp [hevs] at hbad
      · have hbr : (Comparison.equal (nR S 14) (nR S 19)).target s12 = some false := by
          simp [Comparison.target, hs12_14, htl, hs12_19]
        obtain ⟨rRootRow, hrRootRd, _, _, _, _, _, _, hrRoot8, _, _⟩ := hnodeRoot.hdr
        rw [Function.update_self] at hrRootRd
        have hrRootRd12 : s12.heap.lookup rRoot = some rRootRow := by
          rw [hs12h, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hrRootRd), hrRootRd]
        have hpLastRd12 : s12.heap.lookup pLast = some rowLast := by
          rw [hs12HeapEq, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hrdLast), hrdLast]
        let rowLast' : Fin 12 → Word := Function.update rowLast 2 (.ptr (c'.nodes.address (.head rootPar)))
        let s13 : Store (NavRegs S) 12 :=
          ⟨Function.update s12.reg (nR S 0) (.ptr (c'.nodes.address (.head rootPar))), s12.heap.insert pLast rowLast'⟩
        have hev13 : (ops [.read (nR S 6) 8 (nR S 0),
               .write (nR S 14) 2 (nR S 0)] : Script (NavRegs S) 12).exec s12 = some s13 := by
          simp [ops, Script.exec, Atom.exec, Store.put, hs12_6, hrRootRd12, hrRoot8, hs12_14, htl,
            hpLastRd12, nR_eq_iff, s13, rowLast']
        have step13 := ((ops _).sound (nR S 17) hev13).1
        have hcost13 : (ops [.read (nR S 6) 8 (nR S 0),
               .write (nR S 14) 2 (nR S 0)] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
        let t := s13.put (nR S 15) (.ptr rRoot)
        have hev14 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).exec s13 = some t := by
          simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, s13, nR_eq_iff, hs12_6, t]
        have step14 := ((assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).sound (nR S 17) hev14).1
        have hcost14 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
        have hs13Sz : s13.size = s12.size := by
          show (s12.heap.insert pLast rowLast').keys.card = s12.heap.keys.card
          rw [rows_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hpLastRd12))]
        have hrun := Routine.seq_runs (nR S 17) (Routine.branch_runs (P := (ops [] : Script (NavRegs S) 12).code (nR S 17)) hbr step13) step14
        let evRows' := evRows.insert pLast rowLast'
        have hev'Keys : evRows'.keys = evAddrs.toFinset := by
          rw [rows_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hrdLast)), hevKeys]
        have hdisE'_O' : evRows'.Disjoint owned' := fun x h1 h2 =>
          hdisE_O' x (Finmap.mem_keys.mp (hevKeys.symm ▸ hev'Keys ▸ Finmap.mem_keys.mpr h1)) h2
        have hdisE'_F : evRows'.Disjoint frame := fun x h1 h2 =>
          hdisEF x (Finmap.mem_keys.mp (hevKeys.symm ▸ hev'Keys ▸ Finmap.mem_keys.mpr h1)) h2
        have htHeap : t.heap = evRows' ∪ (owned' ∪ frame) := by
          change s12.heap.insert pLast rowLast' = _; rw [hs12HeapEq, insert_union_left]
        have hevQ12_full : EventQueue c' loExt' hiExt' evRows true (s.reg (nR S 16)) (.ptr pLast) evs.reverse evAddrs :=
          .inr ⟨evsInit, evLast, addrsInit, pLast, rowLast, hevEq, haddrEq, rfl, hrdLast, l0, l1, l2, l3, l4, l5, hnot, hch⟩
        have hevCh' := hevQ12_full.patchRoot_toEventChain hrdLast (hevParLast rfl)
        refine ⟨t, evRows', hrun.mono (by omega) (by rw [hs13Sz]; simp), htHeap, hdisE'_O', hdisE'_F, hev'Keys,
          by simpa [t, s13, Store.put, nR_eq_iff, hs12_16, evRows', rowLast', hevs] using hevCh',
          by simp [t, s13, Store.put, nR_eq_iff, hs12_5], by simp [t, Store.put],
          fun k hk => by
            have h15 : k ≠ 15 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
            have h0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
            exact (Function.update_of_ne (nR_ne h15) ..).trans
              ((Function.update_of_ne (nR_ne h0) ..).trans
                (hs12KeepS k (by rcases hk with rfl | rfl | rfl | rfl <;> simp)))⟩
  obtain ⟨t, evRows', step1314, htHeap, hdisE'_O', hdisE'_F, hev'Keys, hevCh', ht5, ht15, htKeep⟩ := hstep1314
  have htot : (putRootFinishTwo S).Runs s t _ _ :=
    Routine.seq_runs (nR S 17) stepA
    (Routine.seq_runs (nR S 17) step11
    (Routine.seq_runs (nR S 17) run12 step1314))
  refine ⟨t, c', Registry.Native.moreExtra e (.head rootPar), addr', loExt', hiExt', pgSlot', owned', evRows',
    resSet', slot', .ptr rRoot, .ptr rRoot, rootPar :: nodeOrder, _,
    htot.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega, by omega⟩),
    by omega, htHeap, hdisE'_O', hdisE'_F, hdisO'_F, hev'Keys, hevCh', hnav', hlnkP, hvalP, hisoRoot,
    moreExtra_nil heNil _, hevsOk', hnf', hcap12, hcred12, ht5, ht15, htKeep⟩

theorem safe_putRootFinish_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned evRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {hRoot rootPar : ℕ} {tRoot : RecordKeys.Tree hRoot}
    {b : RecordKeys.Batch hRoot} {ws : List RecordKeys.Site}
    {extents0 : ℕ → RecordKeys.Site} {evAddrs : List ℕ} {pend : Bool}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = evRows ∪ (owned ∪ frame))
    (hdisEO : evRows.Disjoint owned) (hdisEF : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevQ : EventQueue c loExt hiExt evRows pend (s.reg (nR S 16)) (s.reg (nR S 14)) b.events.reverse evAddrs)
    (hevsOk : EventsOk liveNodes (growthNodes hRoot b.result) rootPar pend loExt hiExt tag tickets owned b.events.reverse)
    (hevParInit : ∀ ev ∈ (if pend then b.events.reverse.dropLast else b.events.reverse), ev.parent ∈ liveNodes)
    (hevParLast : pend = true → ∀ evLast, b.events.reverse.getLast? = some evLast → evLast.parent = rootPar)
    (hpendTwo : pend = true → (∃ a b2, b.result = .two a b2) ∧ b.events ≠ [])
    (hpendTopIff : (∃ a b2, b.result = .two a b2) → (pend = true ↔ b.events ≠ []))
    (hm : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (AscentPath.top (t := tRoot)) b (RecordKeys.publish extents0 ws))
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (heNil : ∀ k ref i, e k ref i = .nil)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r1213 : match b.result with
     | .one a => s.reg (nR S 12) = .ptr (addr (nodeId hRoot a)) ∧ s.reg (nR S 13) = .nil
     | .two a b2 => s.reg (nR S 12) = .ptr (addr (nodeId hRoot a)) ∧ s.reg (nR S 13) = .ptr (addr (nodeId hRoot b2)))
    (r19 : s.reg (nR S 19) = .nil) :
    let (root', records') := match b.result with
      | .one a => (RecordKeys.Root.live hRoot a, ws)
      | .two a b2 => let p := RecordKeys.pair rootPar a b2; (RecordKeys.Root.live (hRoot + 1) p, RecordKeys.self (hRoot + 1) p :: ws)
    let stNew : RecordKeys.State := ⟨root', b.fresh, RecordKeys.publish extents0 records'⟩
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' evRows' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (rootW' nodeArW' : Word)
      (nodeOrder' : List ℕ) (work : ℕ),
      (putRootFinish S).Runs s t work (s.size + S.spaceC + 20) ∧
      work ≤ S.rate + 705 ∧
      t.heap = evRows' ∪ (owned' ∪ frame) ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧ owned'.Disjoint frame ∧
      evRows'.keys = evAddrs.toFinset ∧
      EventChain c' loExt' hiExt' evRows' (t.reg (nR S 16)) b.events.reverse evAddrs ∧
      SafeNav S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder ⟨stNew, db, bounds⟩ ∧
      rootPageLinked stNew.root ∧
      (match stNew.root with | .empty => True | .live h t0 => treeValidKeys tag h t0) ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes stNew.root) ∧
      (∀ k ref i, e' k ref i = .nil) ∧
      (∀ ev ∈ b.events.reverse,
        ev.old ∈ rootNodes stNew.root ∧ ev.sibling ∈ rootNodes stNew.root ∧
        ev.parent ∈ rootNodes stNew.root ∧
        (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
        KeyOwned12 tickets owned' (hiExt' ev.old) ev.leftHigh ∧
        KeyOwned12 tickets owned' (loExt' ev.sibling) ev.rightLow) ∧
      nonFleet owned resSet slot ≤ nonFleet owned' resSet' slot' ∧
      fleetCap resSet slot ≤ fleetCap resSet' slot' ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧ t.reg (nR S 15) = rootW' ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  cases hb : b with
  | mk bRes bEvs bFresh =>
    cases bRes with
    | one a =>
      simp only [hb] at hevQ hevsOk hevParInit hpendTwo hm r1213 ⊢
      have hpendF : pend = false := by
        cases hp : pend with
        | false => rfl
        | true => obtain ⟨⟨a0, b0, hbad⟩, _⟩ := hpendTwo hp; cases hbad
      subst hpendF
      have hbr : (Comparison.equal (nR S 13) (nR S 19)).target s = some true := by
        simp [Comparison.target, r1213.2, r19]
      let t := s.put (nR S 15) (.ptr (addr (nodeId hRoot a)))
      have hev1 : (assign (.copy (nR S 12) (nR S 15)) : Script (NavRegs S) 12).exec s = some t := by
        simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, r1213.1, t]
      have step1 := ((assign (.copy (nR S 12) (nR S 15)) : Script (NavRegs S) 12).sound (nR S 17) hev1).1
      have hcost1 : (assign (.copy (nR S 12) (nR S 15)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
      obtain ⟨hlnkA, hvalA, htA⟩ := hm.growthOk
      have hliveEqTop : liveNodes.toFinset = (rootNodes (.live hRoot a)).toFinset := by
        simpa [AscentPath.outsideNodes, growthNodes, rootNodes] using hm.liveEq
      have hnav' : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
          resSet lineSet slot (.ptr (addr (nodeId hRoot a))) nodeArW lineArW nodeOrder lineOrder
          ⟨⟨.live hRoot a, bFresh, RecordKeys.publish extents0 ws⟩, db, bounds⟩ :=
        hm.inv.toNavRep hliveEqTop ⟨rfl, htA⟩ hm.growthNd
          (fun u hu => (hm.liveFresh u (List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr hu))).1)
      have hiso' : PagesIsolated addr pgSlot owned resSet slot (rootNodes (.live hRoot a)) := fun v hv =>
        hiso v (List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr hv))
      have hevsOk' : ∀ ev ∈ bEvs.reverse,
          ev.old ∈ rootNodes (.live hRoot a) ∧ ev.sibling ∈ rootNodes (.live hRoot a) ∧
          ev.parent ∈ rootNodes (.live hRoot a) ∧
          (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧ (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
          KeyOwned12 tickets owned (hiExt ev.old) ev.leftHigh ∧
          KeyOwned12 tickets owned (loExt ev.sibling) ev.rightLow := fun ev hev => by
        obtain ⟨ho, hs, hp, vh, vl, kh, kl⟩ := hevsOk ev hev
        refine ⟨ho, hs, ?_, vh, vl, kh, kl⟩
        exact List.mem_toFinset.mp (hliveEqTop ▸ List.mem_toFinset.mpr (hp.elim id (fun h => by cases h.1)))
      refine ⟨t, c, e, addr, loExt, hiExt, pgSlot, owned, evRows, resSet, slot,
        .ptr (addr (nodeId hRoot a)), nodeArW, nodeOrder, _,
        (Routine.branch_runs hbr step1).mono le_rfl (by omega), by omega,
        hheap, hdisEO, hdisEF, hdisOF, hevKeys,
        by rw [show t.reg (nR S 16) = s.reg (nR S 16) from Function.update_of_ne (nR_ne (by decide : (16 : Fin 20) ≠ 15)) ..]
           exact hevQ.toEventChain_of_false,
        hnav', hlnkA, hvalA, hiso', heNil, hevsOk', le_rfl, le_rfl, rfl,
        (Function.update_of_ne (nR_ne (by decide : (5 : Fin 20) ≠ 15)) ..).trans r5,
        Function.update_self ..,
        fun k hk => Function.update_of_ne (nR_ne (by rcases hk with rfl | rfl | rfl | rfl <;> decide)) ..⟩
    | two a b2 =>
      simp only [hb] at hevQ hevsOk hevParInit hevParLast hpendTopIff hm r1213 ⊢
      have hbr : (Comparison.equal (nR S 13) (nR S 19)).target s = some false := by
        simp [Comparison.target, r1213.2, r19]
      obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', resSet', slot', rootW', nodeArW',
          nodeOrder', w2, run2, hw2, htHeap, hdisEO', hdisEF', hdisOF', hevKeys', hevCh', hnav', hlnk', hval',
          hiso', heNil', hevsOk', hnf', hcap', hcred', ht5, ht15, htKeep⟩ :=
        safe_putRootFinishTwo_runs S s hheap hdisEO hdisEF hdisOF hevKeys hevNd hevQ hevsOk hevParInit hevParLast
          (hpendTopIff ⟨a, b2, rfl⟩) hm hiso heNil r5 r1213.1 r1213.2 r19
      exact ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', resSet', slot', rootW', nodeArW',
        nodeOrder', _, (Routine.branch_runs hbr run2).mono le_rfl (by omega), by omega,
        htHeap, hdisEO', hdisEF', hdisOF', hevKeys', hevCh', hnav', hlnk', hval', hiso', heNil', hevsOk',
        by omega, by omega, hcred', ht5, ht15, htKeep⟩

end DCH.Unified.Bootstrap.PolyNav
