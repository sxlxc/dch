module

public import DCH.Unified.Bootstrap.Functor.NavEmpty
public import DCH.Unified.Bootstrap.PolyNavPutStep
import all DCH.Unified.Bootstrap.PolyNavPutStep
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNavPutStep
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open Cslib.Algorithms.Lean
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open DCH.IntervalTree.BTree (Growth)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageEdit
open DCH.Unified.Bootstrap.PolyPageRepair
open DCH.Unified.Bootstrap.PolyNav
open DCH.Unified.Bootstrap.PolyNavSplit
open DCH.Unified.Bootstrap.PolyNavAlloc
open DCH.Unified.Bootstrap.PolyNavZipper
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem safe_putLeaf_alloc_branch (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned stkRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds extents}
    {hRoot rootPar : ℕ} {leaf : RecordKeys.Tree 0} {tRoot : RecordKeys.Tree hRoot}
    {path : AscentPath 0 leaf hRoot tRoot} {x : RecordKeys.Key} {aKey : ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = stkRows ∪ (owned ∪ frame))
    (hdisSO : stkRows.Disjoint owned) (hdisSF : stkRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hst : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds (treeNodes hRoot tRoot))
    (hiso : PagesIsolated addr pgSlot owned resSet slot (treeNodes hRoot tRoot))
    (hrootNd : (treeNodes hRoot tRoot).Nodup)
    (hrootFresh : ∀ u ∈ treeNodes hRoot tRoot, u < rootPar)
    (htLeaf : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents 0 leaf)
    (hvalLeaf : treeValidKeys tag 0 leaf)
    (hanc : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents path)
    (hastk : AscentStack addr pgSlot tickets stkRows (s.reg (nR S 11)) path)
    (hx : KeyOwned12 tickets frame aKey x) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r10 : s.reg (nR S 10) = .ptr aKey)
    (r15 : s.reg (nR S 15) = .ptr (addr leaf.1))
    (r14 : s.reg (nR S 14) = .nil) (r16 : s.reg (nR S 16) = .nil)
    (isLt : Bool) :
    let uNew := rootPar + 1
    let res : Growth (RecordKeys.Tree 0) := if isLt then .two (uNew, x) leaf else .two leaf (uNew, x)
    let b : RecordKeys.Batch 0 := ⟨res, [], uNew + 1⟩
    let ws : List RecordKeys.Site := RecordKeys.writeRoots 0 res []
    let prog : Routine (NavRegs S) 12 :=
      .seq (nR S 17) (putLeafAlloc S)
        (if isLt then
          (ops [.assignment (.copy (nR S 6) (nR S 12)),
                .assignment (.copy (nR S 15) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17)
        else
          (ops [.assignment (.copy (nR S 15) (nR S 12)),
                .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17))
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (nodeArW' : Word)
      (nodeOrder' liveNodes' : List ℕ) (work : ℕ),
      prog.Runs s t work (s.size + S.spaceC + 9) ∧
      work ≤ S.rate + 205 ∧
      t.heap = stkRows ∪ (owned' ∪ frame) ∧
      stkRows.Disjoint owned' ∧ owned'.Disjoint frame ∧
      SafeMid S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' nodeArW' lineArW nodeOrder' lineOrder db bounds liveNodes' rootPar
        path b (RecordKeys.publish extents ws) ∧
      AscentStack addr' pgSlot' tickets stkRows (t.reg (nR S 11)) path ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' liveNodes' ∧
      ((∀ k ref i, e k ref i = .nil) → ∀ k ref i, e' k ref i = .nil) ∧
      nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 7 ∧
      fleetCap resSet' slot' = fleetCap resSet slot + S.spaceC ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧
      t.reg (nR S 11) = s.reg (nR S 11) ∧
      (match isLt with
       | true => t.reg (nR S 12) = .ptr (addr' uNew) ∧ t.reg (nR S 13) = .ptr (addr' leaf.1)
       | false => t.reg (nR S 12) = .ptr (addr' leaf.1) ∧ t.reg (nR S 13) = .ptr (addr' uNew)) ∧
      t.reg (nR S 14) = .nil ∧ t.reg (nR S 16) = .nil ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  intro uNew res b ws prog
  let frameExt := stkRows ∪ frame
  have hdisO_FE : owned.Disjoint frameExt := rows_disj_union_right.mpr ⟨rows_disj_symm hdisSO, hdisOF⟩
  have hsHeapO : s.heap = owned ∪ frameExt := by
    rw [hheap, ← Finmap.union_assoc, union_comm_of_disj hdisSO, Finmap.union_assoc]
  let s1 := ((((s.put (nR S 0) (.ptr aKey)).put (nR S 1) (.ptr aKey)).put (nR S 2) .nil).put
    (nR S 3) .nil).put (nR S 4) (.scalar 0)
  have hev1 : (ops [.assignment (.copy (nR S 10) (nR S 0)),
           .assignment (.copy (nR S 10) (nR S 1)),
           .assignment (.clear (nR S 2)),
           .assignment (.clear (nR S 3)),
           .assignment (.constant 0 (nR S 4))] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r10, nR_eq_iff, s1]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Keep : ∀ k : Fin 20, 5 ≤ k.val → s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have h0 : k ≠ 0 := fun e => by subst e; omega
    have h1 : k ≠ 1 := fun e => by subst e; omega
    have h2 : k ≠ 2 := fun e => by subst e; omega
    have h3 : k ≠ 3 := fun e => by subst e; omega
    have h4 : k ≠ 4 := fun e => by subst e; omega
    simp [s1, Store.put, nR_eq_iff, h0, h1, h2, h3, h4]
  have huNotRoot : uNew ∉ treeNodes hRoot tRoot := fun hm => by
    have := hrootFresh uNew hm; dsimp only [uNew] at this; omega
  have huFresh : Incidence.Ref.head uNew ∉ c.nodes.live := fun hm => huNotRoot ((hst.liveHeads uNew).mp hm)
  have huEmpty : db.heaps uNew = SecondaryStore.empty hp.toVerticalHeap := hst.freshEmpty uNew huNotRoot
  have hxS1 : KeyOwned12 tickets s1.heap aKey x := by
    have ⟨r0, rd0, _⟩ := hx
    refine hx.mono ?_
    change s.heap.lookup aKey = frame.lookup aKey
    have hns : aKey ∉ stkRows := fun m => hdisSF aKey m (Finmap.mem_of_lookup_eq_some rd0)
    have hno : aKey ∉ owned := fun m => hdisOF aKey m (Finmap.mem_of_lookup_eq_some rd0)
    rw [hheap, Finmap.lookup_union_right hns, Finmap.lookup_union_right hno]
  obtain ⟨s2, c', r, loE, hiE, aHdr, ownedR, regRows, owned', wA, runA, hwA, hs2h, hdisO'_FE,
      hrNotO, hloNotO, hhiNotO, hrNeLo, hrNeHi, hloNeHi, hownRKeys, hownRDisO, haNeR, haNeLo, haNeHi,
      hregDisO, hregDisOR, hrNotReg, hloNotReg, hhiNotReg, hc'Live, hc'Stable, hregCells, hown'Keys,
      hown'Old, hnodeU, hr10, hbkt', hnf', hcap', hcred', hs2_5, hs2_6, _, _, hs2Keep, hregCl6⟩ :=
    safe_allocDirNode_runs S (loExt := loExt) (hiExt := hiExt) (u := uNew) (arity := 0)
      (dirW := .nil) (pgArW := .nil) (nodeArW := nodeArW)
      s1 hsHeapO hdisO_FE hst.bkt hst.ticketsSub hst.ticketsDisjFleet huFresh huEmpty hxS1 hxS1
      (fun _ h => by cases h) (fun _ h => by cases h)
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put])
      ((hs1Keep 5 (by decide)).trans r5)
  have hdisS_O' : stkRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp hdisO'_FE).1
  have hdisO'_F : owned'.Disjoint frame := (rows_disj_union_right.mp hdisO'_FE).2
  have hs2HeapEq : s2.heap = stkRows ∪ (owned' ∪ frame) := by
    rw [hs2h, ← Finmap.union_assoc, union_comm_of_disj (rows_disj_symm hdisS_O'), Finmap.union_assoc]
  let t : Store (NavRegs S) 12 :=
    if isLt then (s2.put (nR S 12) (.ptr r)).put (nR S 13) (.ptr (addr leaf.1))
    else (s2.put (nR S 12) (.ptr (addr leaf.1))).put (nR S 13) (.ptr r)
  have hs2_15 : s2.reg (nR S 15) = .ptr (addr leaf.1) :=
    (hs2Keep 15 (by decide) (by decide)).trans ((hs1Keep 15 (by decide)).trans r15)
  have hstep3 : (if isLt then
          (ops [.assignment (.copy (nR S 6) (nR S 12)),
                .assignment (.copy (nR S 15) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17)
        else
          (ops [.assignment (.copy (nR S 15) (nR S 12)),
                .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17)).Runs s2 t 4 s2.size := by
    cases isLt with
    | true =>
      have hev : (ops [.assignment (.copy (nR S 6) (nR S 12)),
            .assignment (.copy (nR S 15) (nR S 13))] : Script (NavRegs S) 12).exec s2 = some t := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_6, hs2_15, nR_eq_iff, t]
      exact ((ops _).sound (nR S 17) hev).1.mono (by simp [ops, Script.cost]) le_rfl
    | false =>
      have hev : (ops [.assignment (.copy (nR S 15) (nR S 12)),
            .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).exec s2 = some t := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_6, hs2_15, nR_eq_iff, t]
      exact ((ops _).sound (nR S 17) hev).1.mono (by simp [ops, Script.cost]) le_rfl
  have hfull : prog.Runs s t _ _ :=
    Routine.seq_runs (nR S 17) (Routine.seq_runs (nR S 17) step1 runA) hstep3
  let emptyPg : PageSlot := ⟨∅, 0, .nil, []⟩
  have hEU : (∅ : Rows 12) ∪ owned = owned := Finmap.empty_union
  have hst1 := SafeStruct.add_node hst emptyPg rfl huNotRoot
    (by intro a ha; cases ha)
    (hEU.symm ▸ hrNotO) (hEU.symm ▸ hloNotO) (hEU.symm ▸ hhiNotO)
    hrNeLo hrNeHi hloNeHi hownRKeys (hEU.symm ▸ hownRDisO) haNeR haNeLo haNeHi
    (hEU.symm ▸ hregDisO) hregDisOR hrNotReg hloNotReg hhiNotReg
    hc'Live hc'Stable hregCells (hEU.symm ▸ hown'Keys)
    (fun j hj => by rw [hEU] at hj ⊢; exact hown'Old j hj) hr10 hbkt'
  let addr' := Function.update addr uNew r
  let loExt' := Function.update loExt uNew loE
  let hiExt' := Function.update hiExt uNew hiE
  let pgSlot' := Function.update pgSlot uNew emptyPg
  have hleafInRoot : leaf.1 ∈ treeNodes hRoot tRoot :=
    (path.mem_outside_or_cur leaf.1).mpr (.inr List.mem_cons_self)
  have hleafNeNew : leaf.1 ≠ uNew := fun eq => huNotRoot (eq ▸ hleafInRoot)
  have hpubEq : RecordKeys.publish extents ws = Function.update extents uNew (RecordKeys.self 0 (uNew, x)) := by
    funext v
    cases isLt with
    | true =>
      simp only [ws, res, ite_true, RecordKeys.writeRoots, RecordKeys.publish, RecordKeys.self]
      by_cases hvu : v = uNew
      · subst hvu; simp
      · rw [Function.update_of_ne hvu, Function.update_of_ne hvu]
        by_cases hvl : v = leaf.1
        · subst hvl; rw [Function.update_self, htLeaf.2.2]; rfl
        · rw [Function.update_of_ne hvl]
    | false =>
      simp only [ws, res, Bool.false_eq_true, ite_false, RecordKeys.writeRoots, RecordKeys.publish, RecordKeys.self]
      by_cases hvl : v = leaf.1
      · subst hvl
        rw [Function.update_self, Function.update_of_ne hleafNeNew, htLeaf.2.2]; rfl
      · rw [Function.update_of_ne hvl]
  have hneNewOfRoot : ∀ v ∈ treeNodes hRoot tRoot, v ≠ uNew := fun v hv eq => huNotRoot (eq ▸ hv)
  have hneNewOut : ∀ v ∈ path.outsideNodes, v ≠ uNew := fun v hv =>
    hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inl hv))
  have holdStructSub : ∀ v ∈ treeNodes hRoot tRoot,
      addr v ∈ owned.keys ∧ loExt v ∈ owned.keys ∧ hiExt v ∈ owned.keys := fun v hv => by
    have hm : nodeOwnKeys addr loExt hiExt pgSlot v ⊆ owned.keys := fun a ha =>
      (Finset.mem_sdiff.mp (hst.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha⟩))))).1
    exact ⟨hm (by simp [nodeOwnKeys]), hm (by simp [nodeOwnKeys]), hm (by simp [nodeOwnKeys])⟩
  have hownOldNode : ∀ v ∈ treeNodes hRoot tRoot,
      owned'.lookup (addr v) = owned.lookup (addr v) ∧
      owned'.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned'.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned'.lookup i = owned.lookup i := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := holdStructSub v hv
    refine ⟨hown'Old _ h1, hown'Old _ h2, hown'Old _ h3, fun i hi => ?_⟩
    have hiIn : i ∈ owned.keys :=
      (Finset.mem_sdiff.mp (hst.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, Finset.mem_union_right _ hi⟩))))).1
    exact hown'Old i hiIn
  have htLeaf' : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' (RecordKeys.publish extents ws) 0 leaf :=
    treeAt12_congr_full htLeaf
      (fun v hv => by
        have hvR := (path.mem_outside_or_cur v).mpr (.inr hv)
        exact hc'Stable none (.head v) ((hst.liveHeads v).mpr hvR))
      (fun v hv => Function.update_of_ne (hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inr hv))) ..)
      (fun v hv => Function.update_of_ne (hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inr hv))) ..)
      (fun v hv => Function.update_of_ne (hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inr hv))) ..)
      (fun v hv => Function.update_of_ne (hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inr hv))) ..)
      (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inr hv))) ..)
      (fun v hv => hownOldNode v ((path.mem_outside_or_cur v).mpr (.inr hv)))
  have htNew : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' (RecordKeys.publish extents ws) 0 (uNew, x) :=
    ⟨hnodeU, by simp [pgSlot', emptyPg], by rw [hpubEq]; simp [RecordKeys.self]⟩
  have hanc' : AscentNodesOk c' addr' loExt' hiExt' pgSlot' tag tickets owned' (RecordKeys.publish extents ws) path :=
    hanc.mono
      (fun v hv => hc'Stable none (.head v) ((hst.liveHeads v).mpr ((path.mem_outside_or_cur v).mpr (.inl hv))))
      (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
      (Function.update_of_ne hleafNeNew ..)
      (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
      (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
      (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
      (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneNewOut v hv) ..)
      (fun v hv => hownOldNode v ((path.mem_outside_or_cur v).mpr (.inl hv)))
  have hastk' : AscentStack addr' pgSlot' tickets stkRows (s.reg (nR S 11)) path :=
    hastk.congr_nodes (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
      (Function.update_of_ne hleafNeNew ..) (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
  have hndPair := List.nodup_append.mp (path.nodup_outside_and_cur hrootNd)
  have hgrowthOk : GrowthTreeOk c' addr' loExt' hiExt' pgSlot' tag tickets owned' (RecordKeys.publish extents ws) 0 b.result := by
    cases isLt with
    | true => exact ⟨trivial, vx, htNew, trivial, hvalLeaf, htLeaf'⟩
    | false => exact ⟨trivial, hvalLeaf, htLeaf', trivial, vx, htNew⟩
  have hliveEq : (uNew :: treeNodes hRoot tRoot).toFinset =
      path.outsideNodes.toFinset ∪ (growthNodes 0 b.result).toFinset := by
    have hperm : (treeNodes hRoot tRoot).toFinset = path.outsideNodes.toFinset ∪ {leaf.1} := by
      ext v; rw [List.mem_toFinset, path.mem_outside_or_cur, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
      simp [treeNodes]
    rw [List.toFinset_cons, hperm]
    cases isLt with
    | true =>
      ext v; simp only [b, res, ite_true, growthNodes, treeNodes, List.cons_append, List.nil_append,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
        Finset.notMem_empty, or_false]
      constructor
      · rintro (rfl | hOut | rfl)
        · exact .inr (.inl rfl)
        · exact .inl hOut
        · exact .inr (.inr rfl)
      · rintro (hOut | rfl | rfl)
        · exact .inr (.inl hOut)
        · exact .inl rfl
        · exact .inr (.inr rfl)
    | false =>
      ext v; simp only [b, res, Bool.false_eq_true, ite_false, growthNodes, treeNodes, List.cons_append, List.nil_append,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
        Finset.notMem_empty, or_false]
      constructor
      · rintro (rfl | hOut | rfl)
        · exact .inr (.inr rfl)
        · exact .inl hOut
        · exact .inr (.inl rfl)
      · rintro (hOut | rfl | rfl)
        · exact .inr (.inl hOut)
        · exact .inr (.inr rfl)
        · exact .inl rfl
  have hliveDisj : Disjoint path.outsideNodes.toFinset (growthNodes 0 b.result).toFinset := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hvOut : v ∈ path.outsideNodes := List.mem_toFinset.mp hv1
    have hvNeNew : v ≠ uNew := hneNewOut v hvOut
    have hvNeLeaf : v ≠ leaf.1 := fun eq => hndPair.2.2 v hvOut leaf.1 List.mem_cons_self eq
    cases isLt <;>
      (simp only [b, res, growthNodes, treeNodes, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, ite_true, Bool.false_eq_true, ite_false] at hv2;
       rcases hv2 with rfl | rfl <;> contradiction)
  have hgrowthNd : (growthNodes 0 b.result).Nodup := by
    cases isLt <;> simp [b, res, growthNodes, treeNodes, hleafNeNew, hleafNeNew.symm]
  have hmid : SafeMid S c' (Registry.Native.moreExtra e (.head uNew))
      addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      (insert r resSet) lineSet (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩)
      (.ptr r) lineArW (uNew :: nodeOrder) lineOrder db bounds (uNew :: treeNodes hRoot tRoot) rootPar
      path b (RecordKeys.publish extents ws) :=
    ⟨hst1, hgrowthOk, hanc', List.nodup_cons.mpr ⟨huNotRoot, hrootNd⟩, hliveEq, hliveDisj,
      hgrowthNd, hndPair.1,
      fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hold
        · exact ⟨by dsimp only [b, uNew]; omega, by dsimp only [uNew]; omega⟩
        · have := hrootFresh v hold; exact ⟨by dsimp only [b, uNew]; omega, by omega⟩,
      by dsimp only [b, uNew]; omega⟩
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size ≤ s.size + S.spaceC + 9 := by
    have := runA.output_size; rw [hs1Sz] at this; exact this
  have hcost1 : (ops [.assignment (.copy (nR S 10) (nR S 0)),
           .assignment (.copy (nR S 10) (nR S 1)),
           .assignment (.clear (nR S 2)),
           .assignment (.clear (nR S 3)),
           .assignment (.constant 0 (nR S 4))] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  have htKeepAll : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      t.reg (nR S k) = s2.reg (nR S k) := fun k hk => by
    have h12 : k ≠ 12 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h13 : k ≠ 13 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    cases isLt <;> simp [t, Store.put, nR_eq_iff, h12, h13]
  have ht11 : t.reg (nR S 11) = s.reg (nR S 11) :=
    (htKeepAll 11 (by simp)).trans ((hs2Keep 11 (by decide) (by decide)).trans (hs1Keep 11 (by decide)))
  have ht14 : t.reg (nR S 14) = .nil :=
    (htKeepAll 14 (by simp)).trans ((hs2Keep 14 (by decide) (by decide)).trans ((hs1Keep 14 (by decide)).trans r14))
  have ht16 : t.reg (nR S 16) = .nil :=
    (htKeepAll 16 (by simp)).trans ((hs2Keep 16 (by decide) (by decide)).trans ((hs1Keep 16 (by decide)).trans r16))
  have htHeapEq : t.heap = stkRows ∪ (owned' ∪ frame) := by cases isLt <;> exact hs2HeapEq
  have hiso' : PagesIsolated addr' pgSlot' owned' (insert r resSet)
      (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) (uNew :: treeNodes hRoot tRoot) :=
    PagesIsolated.safe_of_add_node emptyPg rfl hst hiso huNotRoot (by intro a ha; cases ha)
      (hEU.symm ▸ hrNotO) (hEU.symm ▸ hloNotO) (hEU.symm ▸ hhiNotO)
      hownRKeys (hEU.symm ▸ hownRDisO) (hEU.symm ▸ hregDisO) (hEU.symm ▸ hown'Keys)
      (fun j hj => by rw [hEU] at hj ⊢; exact hown'Old j hj) hnodeU hbkt' hregCl6
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ rd => by cases rd)
  refine ⟨t, c', Registry.Native.moreExtra e (.head uNew), addr', loExt', hiExt', pgSlot', owned',
    insert r resSet, Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩, .ptr r,
    uNew :: nodeOrder, uNew :: treeNodes hRoot tRoot, _,
    hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨⟨by omega, by omega⟩, by omega⟩),
    by omega, htHeapEq, hdisS_O', hdisO'_F, hmid, ht11.symm ▸ hastk', hiso',
    fun he => moreExtra_nil he _,
    hnf', hcap', hcred', (htKeepAll 5 (by simp)).trans hs2_5, ht11, ?_, ht14, ht16, fun k hk => ?_⟩
  · cases isLt with
    | true =>
      exact ⟨by simp [t, Store.put, nR_eq_iff, addr'],
             by simp [t, Store.put, addr', Function.update_of_ne hleafNeNew]⟩
    | false =>
      exact ⟨by simp [t, Store.put, nR_eq_iff, addr', Function.update_of_ne hleafNeNew],
             by simp [t, Store.put, addr']⟩
  · have hge9 : k.val ≤ 4 ∨ 9 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hne17 : k ≠ 17 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hge5 : 5 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    exact (htKeepAll k (by rcases hk with rfl | rfl | rfl | rfl <;> simp)).trans
      ((hs2Keep k hge9 hne17).trans (hs1Keep k hge5))

theorem safe_putLeaf_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned stkRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds extents}
    {hRoot rootPar : ℕ} {leaf : RecordKeys.Tree 0} {tRoot : RecordKeys.Tree hRoot}
    {path : AscentPath 0 leaf hRoot tRoot} {x : RecordKeys.Key} {fb : RecordKeys.Row} {aKey uFb : ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = stkRows ∪ (owned ∪ frame))
    (hdisSO : stkRows.Disjoint owned) (hdisSF : stkRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hst : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds (treeNodes hRoot tRoot))
    (hiso : PagesIsolated addr pgSlot owned resSet slot (treeNodes hRoot tRoot))
    (hrootNd : (treeNodes hRoot tRoot).Nodup)
    (hrootFresh : ∀ u ∈ treeNodes hRoot tRoot, u < rootPar)
    (htLeaf : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents 0 leaf)
    (hvalLeaf : treeValidKeys tag 0 leaf)
    (hanc : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents path)
    (hastk : AscentStack addr pgSlot tickets stkRows (s.reg (nR S 11)) path)
    (hx : KeyOwned12 tickets frame aKey x) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (hfb : PointAt12 frame uFb fb) (hfbV : fb.Valid tag)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r10 : s.reg (nR S 10) = .ptr aKey)
    (r15 : s.reg (nR S 15) = .ptr (addr leaf.1))
    (r18 : s.reg (nR S 18) = .ptr uFb)
    (r19 : s.reg (nR S 19) = .nil) :
    let cmp := RecordKeys.test (.key x) (.key leaf.2)
    let lg0 := RecordKeys.initial x leaf (rootPar + 1) cmp.ret
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (nodeArW' : Word)
      (nodeOrder' liveNodes' : List ℕ) (work : ℕ),
      (putLeaf S).Runs s t work (s.size + S.spaceC + 9) ∧
      work ≤ S.rate + cmpClock12 + 250 ∧
      t.heap = stkRows ∪ (owned' ∪ frame) ∧
      stkRows.Disjoint owned' ∧ owned'.Disjoint frame ∧
      SafeMid S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' nodeArW' lineArW nodeOrder' lineOrder db bounds liveNodes' rootPar
        path lg0.batch (RecordKeys.publish extents lg0.writes) ∧
      AscentStack addr' pgSlot' tickets stkRows (t.reg (nR S 11)) path ∧
      EventQueue c' loExt' hiExt' ∅ false (t.reg (nR S 16)) (t.reg (nR S 14)) [] [] ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' liveNodes' ∧
      ((∀ k ref i, e k ref i = .nil) → ∀ k ref i, e' k ref i = .nil) ∧
      nonFleet owned resSet slot ≤ nonFleet owned' resSet' slot' ∧
      fleetCap resSet slot ≤ fleetCap resSet' slot' ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧
      t.reg (nR S 11) = s.reg (nR S 11) ∧
      (match lg0.batch.result with
       | .one a => t.reg (nR S 12) = .ptr (addr' a.1) ∧ t.reg (nR S 13) = .nil
       | .two a b2 => t.reg (nR S 12) = .ptr (addr' a.1) ∧ t.reg (nR S 13) = .ptr (addr' b2.1)) ∧
      t.reg (nR S 14) = .nil ∧ t.reg (nR S 16) = .nil ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  obtain ⟨lRow, hlRd, _, _, _, hl5, _, _, _, _, _⟩ := htLeaf.1.hdr
  have hlRdS : s.heap.lookup (addr leaf.1) = some lRow := by
    rw [hheap, Finmap.lookup_union_right (fun m => hdisSO _ m (Finmap.mem_of_lookup_eq_some hlRd)),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hlRd), hlRd]
  let s1 := ((((((s.put (embPage S (pReg 0)) (.ptr aKey)).put
    (embPage S (pReg 1)) (.ptr (loExt leaf.1))).put
    (embPage S (pReg 18)) (.ptr uFb)).put
    (embPage S (pReg 19)) .nil).put (nR S 14) .nil).put (nR S 16) .nil).put (nR S 0) (.scalar 0)
  have hev1 : (ops [.assignment (.copy (nR S 10) (embPage S (pReg 0))),
           .read (nR S 15) 5 (embPage S (pReg 1)),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19))),
           .assignment (.clear (nR S 14)),
           .assignment (.clear (nR S 16)),
           .assignment (.constant 0 (nR S 0))] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r10, r15, hlRdS, hl5, r18, r19,
      nR_ne_embPage, s1]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Keep : ∀ k : Fin 20, k ≠ 0 → k ≠ 14 → k ≠ 16 → s1.reg (nR S k) = s.reg (nR S k) := fun k h0 h14 h16 => by
    simp [s1, Store.put, nR_eq_iff, nR_ne_embPage, h0, h14, h16]
  have htkS : ∀ i r, tickets.lookup i = some r → s1.heap.lookup i = some r := fun i r rd => by
    change s.heap.lookup i = some r
    have hio := hst.ticketsSub i r rd
    rw [hheap, Finmap.lookup_union_right (fun m => hdisSO _ m (Finmap.mem_of_lookup_eq_some hio)),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hio), hio]
  have hxAt : KeyAt12 s1.heap aKey x := hx.toKeyAt12 (fun i r rd => by
    change s.heap.lookup i = some r
    rw [hheap, Finmap.lookup_union_right (fun m => hdisSF _ m (Finmap.mem_of_lookup_eq_some rd)),
      Finmap.lookup_union_right (fun m => hdisOF _ m (Finmap.mem_of_lookup_eq_some rd)), rd]) htkS
  have hlAt : KeyAt12 s1.heap (loExt leaf.1) leaf.2 := htLeaf.1.loKey.toKeyAt12 (fun i r rd => by
    change s.heap.lookup i = some r
    rw [hheap, Finmap.lookup_union_right (fun m => hdisSO _ m (Finmap.mem_of_lookup_eq_some rd)),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]) htkS
  have hfbAt : PointAt12 s1.heap uFb fb := by
    obtain ⟨r0, rd0, hrest⟩ := hfb
    refine ⟨r0, ?_, hrest⟩
    change s.heap.lookup uFb = some r0
    rw [hheap, Finmap.lookup_union_right (fun m => hdisSF _ m (Finmap.mem_of_lookup_eq_some rd0)),
      Finmap.lookup_union_right (fun m => hdisOF _ m (Finmap.mem_of_lookup_eq_some rd0)), rd0]
  have hne0_1 : embPage S (pReg 0) ≠ embPage S (pReg 1) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne0_18 : embPage S (pReg 0) ≠ embPage S (pReg 18) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne0_19 : embPage S (pReg 0) ≠ embPage S (pReg 19) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne1_18 : embPage S (pReg 1) ≠ embPage S (pReg 18) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne1_19 : embPage S (pReg 1) ≠ embPage S (pReg 19) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne18_19 : embPage S (pReg 18) ≠ embPage S (pReg 19) := (embPage S).injective.ne (pReg_ne (by decide))
  obtain ⟨t2Sub, run2Sub, ht2h, ht2_15, _⟩ :=
    runCmpKK_runs 0 1 ⟨s1.reg ∘ embPage S, s1.heap⟩ x leaf.2 fb tag hfbV vx hvalLeaf hxAt hlAt hfbAt
      (by simp [s1, Store.put, (nR_ne_embPage S _ _).symm, hne0_19, hne0_18, hne0_1])
      (by simp [s1, Store.put, (nR_ne_embPage S _ _).symm, hne1_19, hne1_18])
      (by simp [s1, Store.put, (nR_ne_embPage S _ _).symm, hne18_19])
  obtain ⟨s2, step2, hs2h, hs2Emb, hs2Out⟩ := regMap_emb_runs (runCmpKK 0 1) (embPage S) s1 run2Sub
  have hs2Heap : s2.heap = stkRows ∪ (owned ∪ frame) := hs2h.trans (ht2h.trans hheap)
  have hs2_nR : ∀ k : Fin 20, s2.reg (nR S k) = s1.reg (nR S k) := fun k =>
    hs2Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embPage S k j hj.symm)
  have hs2_0 : s2.reg (nR S 0) = .scalar 0 := (hs2_nR 0).trans (by simp [s1, Store.put])
  have hs2_14 : s2.reg (nR S 14) = .nil := (hs2_nR 14).trans (by simp [s1, Store.put, nR_eq_iff])
  have hs2_16 : s2.reg (nR S 16) = .nil := (hs2_nR 16).trans (by simp [s1, Store.put, nR_eq_iff])
  have hs2_e15 : s2.reg (embPage S (pReg 15)) = .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key x) (.key leaf.2)).ret) :=
    (hs2Emb (pReg 15)).trans ht2_15
  have hs2KeepS : ∀ k : Fin 20, k ≠ 0 → k ≠ 14 → k ≠ 16 → s2.reg (nR S k) = s.reg (nR S k) := fun k h0 h14 h16 =>
    (hs2_nR k).trans (hs1Keep k h0 h14 h16)
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) (hs2h.trans ht2h)
  have hsub1Sz : (Store.mk (s1.reg ∘ embPage S) s1.heap).size = s.size := rfl
  have hcost1 : (ops [.assignment (.copy (nR S 10) (embPage S (pReg 0))),
           .read (nR S 15) 5 (embPage S (pReg 1)),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19))),
           .assignment (.clear (nR S 14)),
           .assignment (.clear (nR S 16)),
           .assignment (.constant 0 (nR S 0))] : Script (NavRegs S) 12).cost ≤ 14 := by simp [ops, Script.cost]
  cases hcmp : (RecordKeys.test (.key x) (.key leaf.2)).ret with
  | lt =>
    have hbr : (Comparison.less (embPage S (pReg 15)) (nR S 0)).target s2 = some true := by
      simp [Comparison.target, hs2_e15, hs2_0, hcmp, Perturb.Sparse.Physical.encode]
    obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', resSet', slot', nodeArW',
        nodeOrder', liveNodes', wB, runB, hwB, hth, hdisSO', hdisOF', hmid, hastk', hiso', heNil', hnf', hcap', hcred',
        ht5, ht11, ht1213, ht14, ht16, htKeep⟩ :=
      safe_putLeaf_alloc_branch S s2 hs2Heap hdisSO hdisSF hdisOF hst hiso hrootNd hrootFresh
        htLeaf hvalLeaf hanc ((hs2KeepS 11 (by decide) (by decide) (by decide)).symm ▸ hastk)
        hx vx ((hs2KeepS 5 (by decide) (by decide) (by decide)).trans r5)
        ((hs2KeepS 10 (by decide) (by decide) (by decide)).trans r10)
        ((hs2KeepS 15 (by decide) (by decide) (by decide)).trans r15) hs2_14 hs2_16 true
    have htot : (putLeaf S).Runs s t _ _ := Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2 (Routine.branch_runs hbr runB))
    refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', resSet', slot', nodeArW',
      nodeOrder', liveNodes', _,
      htot.mono le_rfl (by simp only [max_le_iff]; rw [hsub1Sz, hs2Sz]; exact ⟨by omega, by omega, by omega, by omega⟩),
      by omega, hth, hdisSO', hdisOF',
      by simpa [RecordKeys.initial, hcmp] using hmid,
      hastk', ht16.symm ▸ ht14.symm ▸ EventQueue.empty, hiso', heNil',
      by omega, by omega, hcred', ht5,
      ht11.trans (hs2KeepS 11 (by decide) (by decide) (by decide)),
      by simpa [RecordKeys.initial, hcmp] using ht1213, ht14, ht16,
      fun k hk => (htKeep k hk).trans (hs2KeepS k
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide))⟩
  | gt =>
    have hbr1 : (Comparison.less (embPage S (pReg 15)) (nR S 0)).target s2 = some false := by
      simp [Comparison.target, hs2_e15, hs2_0, hcmp, Perturb.Sparse.Physical.encode]
    have hbr2 : (Comparison.less (nR S 0) (embPage S (pReg 15))).target s2 = some true := by
      simp [Comparison.target, hs2_e15, hs2_0, hcmp, Perturb.Sparse.Physical.encode]
    obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', resSet', slot', nodeArW',
        nodeOrder', liveNodes', wB, runB, hwB, hth, hdisSO', hdisOF', hmid, hastk', hiso', heNil', hnf', hcap', hcred',
        ht5, ht11, ht1213, ht14, ht16, htKeep⟩ :=
      safe_putLeaf_alloc_branch S s2 hs2Heap hdisSO hdisSF hdisOF hst hiso hrootNd hrootFresh
        htLeaf hvalLeaf hanc ((hs2KeepS 11 (by decide) (by decide) (by decide)).symm ▸ hastk)
        hx vx ((hs2KeepS 5 (by decide) (by decide) (by decide)).trans r5)
        ((hs2KeepS 10 (by decide) (by decide) (by decide)).trans r10)
        ((hs2KeepS 15 (by decide) (by decide) (by decide)).trans r15) hs2_14 hs2_16 false
    have htot : (putLeaf S).Runs s t _ _ := Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2 (Routine.branch_runs hbr1 (Routine.branch_runs hbr2 runB)))
    refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', resSet', slot', nodeArW',
      nodeOrder', liveNodes', _,
      htot.mono le_rfl (by simp only [max_le_iff]; rw [hsub1Sz, hs2Sz]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩),
      by omega, hth, hdisSO', hdisOF',
      by simpa [RecordKeys.initial, hcmp] using hmid,
      hastk', ht16.symm ▸ ht14.symm ▸ EventQueue.empty, hiso', heNil',
      by omega, by omega, hcred', ht5,
      ht11.trans (hs2KeepS 11 (by decide) (by decide) (by decide)),
      by simpa [RecordKeys.initial, hcmp] using ht1213, ht14, ht16,
      fun k hk => (htKeep k hk).trans (hs2KeepS k
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide))⟩
  | eq =>
    have hbr1 : (Comparison.less (embPage S (pReg 15)) (nR S 0)).target s2 = some false := by
      simp [Comparison.target, hs2_e15, hs2_0, hcmp, Perturb.Sparse.Physical.encode]
    have hbr2 : (Comparison.less (nR S 0) (embPage S (pReg 15))).target s2 = some false := by
      simp [Comparison.target, hs2_e15, hs2_0, hcmp, Perturb.Sparse.Physical.encode]
    let t := (s2.put (nR S 12) (.ptr (addr leaf.1))).put (nR S 13) .nil
    have hevEq : (ops [.assignment (.copy (nR S 15) (nR S 12)),
          .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).exec s2 = some t := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        (hs2KeepS 15 (by decide) (by decide) (by decide)).trans r15, t]
    have hcostEq : (ops [.assignment (.copy (nR S 15) (nR S 12)),
          .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
    have runEq := ((ops _).sound (nR S 17) hevEq).1
    have htot : (putLeaf S).Runs s t _ _ := Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2 (Routine.branch_runs hbr1 (Routine.branch_runs hbr2 runEq)))
    have hpubId : RecordKeys.publish extents [RecordKeys.self 0 leaf] = extents := by
      funext v; simp only [RecordKeys.publish, RecordKeys.self]
      by_cases hv : v = leaf.1
      · subst hv; rw [Function.update_self, htLeaf.2.2]; rfl
      · rw [Function.update_of_ne hv]
    have hndPair := List.nodup_append.mp (path.nodup_outside_and_cur hrootNd)
    have hliveEq : (treeNodes hRoot tRoot).toFinset = path.outsideNodes.toFinset ∪ (growthNodes 0 (.one leaf)).toFinset := by
      ext v; rw [List.mem_toFinset, path.mem_outside_or_cur, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]; rfl
    have hliveDisj : Disjoint path.outsideNodes.toFinset (growthNodes 0 (.one leaf)).toFinset := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact hndPair.2.2 v (List.mem_toFinset.mp hv1) v (List.mem_toFinset.mp hv2) rfl
    have hmid : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
        resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds (treeNodes hRoot tRoot) rootPar
        path ⟨.one leaf, [], rootPar + 1⟩ extents :=
      ⟨hst, ⟨trivial, hvalLeaf, htLeaf⟩, hanc, hrootNd, hliveEq, hliveDisj, hndPair.2.1, hndPair.1,
        fun v hv => ⟨by have := hrootFresh v hv; dsimp; omega, by have := hrootFresh v hv; dsimp; omega⟩, by dsimp; omega⟩
    have ht11 : t.reg (nR S 11) = s.reg (nR S 11) := by
      simp [t, Store.put, nR_eq_iff, hs2KeepS 11 (by decide) (by decide) (by decide)]
    have ht14 : t.reg (nR S 14) = .nil := by simp [t, Store.put, nR_eq_iff, hs2_14]
    have ht16 : t.reg (nR S 16) = .nil := by simp [t, Store.put, nR_eq_iff, hs2_16]
    refine ⟨t, c, e, addr, loExt, hiExt, pgSlot, owned, resSet, slot, nodeArW, nodeOrder, treeNodes hRoot tRoot, _,
      htot.mono le_rfl (by simp only [max_le_iff]; rw [hsub1Sz, hs2Sz]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩),
      by omega, hs2Heap, hdisSO, hdisOF,
      by simpa [RecordKeys.initial, hcmp, RecordKeys.writeRoots, hpubId] using hmid,
      ht11.symm ▸ hastk, ht16.symm ▸ ht14.symm ▸ EventQueue.empty, hiso, id,
      le_rfl, le_rfl, rfl,
      by simp [t, Store.put, nR_eq_iff, (hs2KeepS 5 (by decide) (by decide) (by decide)).trans r5],
      ht11, by simp [RecordKeys.initial, hcmp, t, Store.put, nR_eq_iff], ht14, ht16, fun k hk => ?_⟩
    have h12 : k ≠ 12 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have h13 : k ≠ 13 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have h0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have h14 : k ≠ 14 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have h16 : k ≠ 16 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    simp [t, Store.put, nR_eq_iff, h12, h13, hs2KeepS k h0 h14 h16]

end DCH.Unified.Bootstrap.PolyNavPutStep
