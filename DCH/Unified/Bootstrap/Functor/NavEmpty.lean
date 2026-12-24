module

public import DCH.Unified.Bootstrap.Functor.NavIsolation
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


theorem safe_putEmpty_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot nodeArW lineArW nodeOrder lineOrder m g aKey}
    {x : RecordKeys.Key}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot .nil nodeArW lineArW nodeOrder lineOrder m)
    (hempty : m.tree.root = .empty)
    (hx : KeyOwned12 tickets frame aKey x)
    (vx : ∀ r ∈ x.origin, r.Valid tag)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r10 : s.reg (nR S 10) = .ptr aKey) :
    let z := RecordKeys.put g x m.tree
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (rootW' nodeArW' : Word)
      (nodeOrder' : List ℕ) (work : ℕ),
      (putEmpty S).Runs s t work (s.size + S.spaceC + 9) ∧
      work ≤ S.rate + 205 ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeNav S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder
        { m with tree := z.ret.state } ∧
      rootPageLinked z.ret.state.root ∧
      (match z.ret.state.root with | .empty => True | .live h t0 => treeValidKeys tag h t0) ∧
      EventChain c' loExt' hiExt' ∅ (t.reg (nR S 16)) z.ret.events.reverse [] ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes z.ret.state.root) ∧
      ((∀ k ref i, e k ref i = .nil) → ∀ k ref i, e' k ref i = .nil) ∧
      nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 7 ∧
      fleetCap resSet' slot' = fleetCap resSet slot + S.spaceC ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧ t.reg (nR S 15) = rootW' ∧ t.reg (nR S 16) = .nil ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  let u := m.tree.fresh
  let s1 := (((((s.put (nR S 0) (.ptr aKey)).put (nR S 1) (.ptr aKey)).put (nR S 2) .nil).put
    (nR S 3) .nil).put (nR S 4) (.scalar 0)).put (nR S 16) .nil
  have hev1 : (ops [.assignment (.copy (nR S 10) (nR S 0)),
           .assignment (.copy (nR S 10) (nR S 1)),
           .assignment (.clear (nR S 2)),
           .assignment (.clear (nR S 3)),
           .assignment (.constant 0 (nR S 4)),
           .assignment (.clear (nR S 16))] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r10,
      nR_ne (by decide : (10 : Fin 20) ≠ 0), s1]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Keep : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 →
      s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp [s1, Store.put, nR_eq_iff]
  have hrootEmpty : rootNodes m.tree.root = [] := by rw [hempty]; rfl
  have huFresh : Incidence.Ref.head u ∉ c.nodes.live := by
    rw [hn.liveHeads, hrootEmpty]; exact List.not_mem_nil
  have huEmpty : m.db.heaps u = SecondaryStore.empty hp.toVerticalHeap :=
    hn.freshEmpty u (by rw [hrootEmpty]; exact List.not_mem_nil)
  have hxS1 : KeyOwned12 tickets s1.heap aKey x := by
    have ⟨r0, rd0, _⟩ := hx
    refine hx.mono ?_
    change s.heap.lookup aKey = frame.lookup aKey
    rw [hheap, Finmap.lookup_union_right (fun hm => hdisOF aKey hm (Finmap.mem_of_lookup_eq_some rd0))]
  obtain ⟨s2, c', r, loE, hiE, aHdr, ownedR, regRows, owned', wA, runA, hwA, hs2h, hdis',
      hrNotO, hloNotO, hhiNotO, hrNeLo, hrNeHi, hloNeHi, hownRKeys, hownRDisO, haNeR, haNeLo, haNeHi,
      hregDisO, hregDisOR, hrNotReg, hloNotReg, hhiNotReg, hc'Live, hc'Stable, hregCells, hown'Keys,
      hown'Old, hnodeU, hr10, hbkt', hnf', hcap', hcred', hs2_5, hs2_6, _, _, hs2Keep, _⟩ :=
    safe_allocDirNode_runs S (loExt := loExt) (hiExt := hiExt) (u := u) (arity := 0) (dirW := .nil) (pgArW := .nil) (nodeArW := nodeArW)
      s1 hheap hdisOF hn.bkt hn.ticketsSub hn.ticketsDisjFleet huFresh huEmpty hxS1 hxS1
      (fun _ h => by cases h) (fun _ h => by cases h)
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      ((hs1Keep 5 (.inl rfl)).trans r5)
  let t := s2.put (nR S 15) (.ptr r)
  have hev3 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).exec s2 = some t := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_6, t]
  have step3 := ((assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).sound (nR S 17) hev3).1
  have hfull := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) runA step3)
  let emptyPg : PageSlot := ⟨∅, 0, .nil, []⟩
  have hst0 := safe_navRep_toStructInv hn
  have hEU : (∅ : Rows 12) ∪ owned = owned := Finmap.empty_union
  have hst1 := SafeStruct.add_node hst0 emptyPg rfl
    (by rw [hrootEmpty]; exact List.not_mem_nil)
    (by intro a ha; cases ha)
    (hEU.symm ▸ hrNotO) (hEU.symm ▸ hloNotO) (hEU.symm ▸ hhiNotO)
    hrNeLo hrNeHi hloNeHi hownRKeys (hEU.symm ▸ hownRDisO) haNeR haNeLo haNeHi
    (hEU.symm ▸ hregDisO) hregDisOR hrNotReg hloNotReg hhiNotReg
    hc'Live hc'Stable hregCells (hEU.symm ▸ hown'Keys)
    (fun j hj => by rw [hEU] at hj ⊢; exact hown'Old j hj) hr10 hbkt'
  have hzEq : RecordKeys.put g x m.tree =
      ⟨⟨⟨.live 0 (u, x), u + 1, Function.update m.tree.extents u (RecordKeys.self 0 (u, x))⟩, [], 8⟩, 8⟩ := by
    simp [RecordKeys.put, hempty, u]
  have hnav' : SafeNav S c' (Registry.Native.moreExtra e (.head u))
      (Function.update addr u r) (Function.update loExt u loE) (Function.update hiExt u hiE)
      loBnd hiBnd tkAddr (Function.update pgSlot u emptyPg) point tag tickets owned'
      (insert r resSet) lineSet (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩)
      (.ptr r) (.ptr r) lineArW (u :: nodeOrder) lineOrder
      { m with tree := (RecordKeys.put g x m.tree).ret.state } := by
    rw [hzEq]; dsimp only
    refine hst1.toNavRep (m := { m with tree := ⟨.live 0 (u, x), u + 1, Function.update m.tree.extents u (RecordKeys.self 0 (u, x))⟩ })
      (by rw [hrootEmpty]; simp [rootNodes, treeNodes]) ?_
      (by simp [rootNodes, treeNodes])
      (by intro v hv; simp only [rootNodes, treeNodes, List.mem_singleton] at hv; subst hv; dsimp only [u]; omega)
    refine ⟨by simp [nodeId], hnodeU, by simp [emptyPg], by simp⟩
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size ≤ s.size + S.spaceC + 9 := by
    have := runA.output_size; rw [hs1Sz] at this; exact this
  have hcost1 : (ops [.assignment (.copy (nR S 10) (nR S 0)),
           .assignment (.copy (nR S 10) (nR S 1)),
           .assignment (.clear (nR S 2)),
           .assignment (.clear (nR S 3)),
           .assignment (.constant 0 (nR S 4)),
           .assignment (.clear (nR S 16))] : Script (NavRegs S) 12).cost ≤ 12 := by simp [ops, Script.cost]
  have hcost3 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
  have ht16 : t.reg (nR S 16) = .nil := by
    rw [show t.reg (nR S 16) = s2.reg (nR S 16) from Function.update_of_ne (nR_ne (by decide : (16 : Fin 20) ≠ 15)) ..,
      hs2Keep 16 (by decide) (by decide)]
    simp [s1, Store.put]
  refine ⟨t, c', Registry.Native.moreExtra e (.head u),
    Function.update addr u r, Function.update loExt u loE, Function.update hiExt u hiE,
    Function.update pgSlot u emptyPg, owned', insert r resSet,
    Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩, .ptr r, .ptr r, u :: nodeOrder, _,
    hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega⟩),
    by omega, hs2h, hdis', hnav',
    by rw [hzEq]; trivial,
    by rw [hzEq]; exact vx,
    by rw [hzEq]; exact ht16,
    by rw [hzEq]; intro v hv _ _ _ _ _ _ _ _ _; simp only [rootNodes, treeNodes, List.mem_singleton] at hv
       subst hv; simp [emptyPg],
    fun he => moreExtra_nil he _,
    hnf', hcap', hcred',
    (Function.update_of_ne (nR_ne (by decide : (5 : Fin 20) ≠ 15)) ..).trans hs2_5,
    Function.update_self .., ht16, fun k hk => ?_⟩
  have hne15 : k ≠ 15 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hge9 : k.val ≤ 4 ∨ 9 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hne17 : k ≠ 17 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  exact (Function.update_of_ne (nR_ne hne15) ..).trans ((hs2Keep k hge9 hne17).trans
    (hs1Keep k (.inr hk)))

end DCH.Unified.Bootstrap.PolyNavPutStep
