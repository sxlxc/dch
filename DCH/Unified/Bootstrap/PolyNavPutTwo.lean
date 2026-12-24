module

public import DCH.Unified.Bootstrap.PolyNavPutStep
import Mathlib.Tactic

/-! Two-child ascent repair step (`putAscendTwo S`) for `PolyNav`:
- `EventsOk`: validity and extent-ownership invariant for queued split events (`b.events.reverse`);
- `updateUHeaderAndExt S`: shared in-place update of `rU[0,4,7]`, `loExt u`, `hiExt u`,
  `StructInv.replace_node`, and `PagesIsolated` used by both no-split and split branches;
- `enqueueEvent S`: allocates one 6-field event cell and appends it to the FIFO `EventQueue`;
- `putAscendTwoNoSplit S`, `putAscendTwoSplit S`, and `putAscendTwo S`: complete two-child
  ascent step matching `RecordKeys.Store.repair g st focus (.two a b)` + `RecordKeys.attach`,
  with hardware `.release` of temporary item cells and exact `MidNavRep`/`EventQueue`/`EventsOk`
  preservation. -/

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
open DCH.Unified.Bootstrap.PolyNavAlloc
open DCH.Unified.Bootstrap.PolyNavZipper
open DCH.Unified.Bootstrap.PolyNavPutStep
open scoped Classical

section Helpers
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Whether an `AscentPath` is at the top (root) of the tree. -/
def pathIsTop {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot} :
    AscentPath h cur hRoot tRoot → Bool
  | .top => true
  | .step _ _ _ _ _ _ => false

/-- Exact cell count of a `PageAt12`: `pg.keys.card + 5 = 8 * (pageItems p).length`. -/
theorem pageAt12_card_eq {α : Type*} {childAddr : α → ℕ} {tickets pg : Rows 12}
    {p : RecordKeys.Page α} {root : ℕ} {arenaW : Word} {arenaList : List ℕ}
    (hp : PageAt12 childAddr tickets pg p root arenaW arenaList) :
    pg.keys.card + 5 = 8 * (pageItems p).length := by
  rw [hp.keys]; exact pageTree_card_eq hp.tree

/-- Validity and extent-ownership invariant for every queued split event in `evs` (`b.events.reverse`). -/
def EventsOk (liveNodes growthN : List ℕ) (rootPar : ℕ) (pend : Bool)
    (loExt hiExt : ℕ → ℕ) (tag : Point → ℕ) (tickets owned : Rows 12)
    (evs : List RecordKeys.Event) : Prop :=
  ∀ ev ∈ evs,
    ev.old ∈ growthN ∧ ev.sibling ∈ growthN ∧
    (ev.parent ∈ liveNodes ∨ (pend = true ∧ evs.getLast? = some ev ∧ ev.parent = rootPar)) ∧
    (∀ q ∈ ev.leftHigh.origin, q.Valid tag) ∧
    (∀ q ∈ ev.rightLow.origin, q.Valid tag) ∧
    KeyOwned12 tickets owned (hiExt ev.old) ev.leftHigh ∧
    KeyOwned12 tickets owned (loExt ev.sibling) ev.rightLow

theorem EventsOk.mono {liveNodes liveNodes' growthN growthN' : List ℕ} {rootPar : ℕ} {pend : Bool}
    {loExt loExt' hiExt hiExt' : ℕ → ℕ} {tag : Point → ℕ} {tickets owned owned' : Rows 12}
    {evs : List RecordKeys.Event}
    (he : EventsOk liveNodes growthN rootPar pend loExt hiExt tag tickets owned evs)
    (hlive : ∀ v ∈ liveNodes, v ∈ liveNodes')
    (hgrow : ∀ v ∈ growthN, v ∈ growthN')
    (hhi : ∀ v ∈ growthN, hiExt' v = hiExt v)
    (hlo : ∀ v ∈ growthN, loExt' v = loExt v)
    (hownHi : ∀ v ∈ growthN, owned'.lookup (hiExt v) = owned.lookup (hiExt v))
    (hownLo : ∀ v ∈ growthN, owned'.lookup (loExt v) = owned.lookup (loExt v)) :
    EventsOk liveNodes' growthN' rootPar pend loExt' hiExt' tag tickets owned' evs := fun ev hev => by
  obtain ⟨ho, hs, hp, vh, vl, kh, kl⟩ := he ev hev
  exact ⟨hgrow _ ho, hgrow _ hs, hp.imp (hlive _) id, vh, vl,
    (hhi _ ho).symm ▸ kh.mono (hownHi _ ho),
    (hlo _ hs).symm ▸ kl.mono (hownLo _ hs)⟩

theorem pR_eq_iff (i j : Fin 20) : pR i = pR j ↔ i = j :=
  ⟨fun h => by by_contra hne; exact pR_ne hne h, fun h => h ▸ rfl⟩

theorem sR_eq_iff (i j : Fin 10) : sR i = sR j ↔ i = j :=
  ⟨fun h => by by_contra hne; exact sR_ne hne h, fun h => h ▸ rfl⟩

theorem mem_singleton_eq {k k' : ℕ} {v : Fin 12 → Word} (h : k' ∈ (Finmap.singleton k v : Rows 12)) : k' = k :=
  Finset.mem_singleton.mp ((@Finmap.keys_singleton ℕ (fun _ => Fin 12 → Word) k v) ▸ Finmap.mem_keys.mpr h)

end Helpers

/-! ### 1. `updateUHeaderAndExt S`: Shared In-Place Node Header + Extent Update -/

section UpdateU
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Update directory node `u`'s header (`rU[0] := nR 0`, `rU[4] := nR 1`, `rU[7] := nR 2`),
copy `loExt u ← (nR 0)[4]` and `hiExt u ← (nR 0)[5]` in place, and re-establish `StructInv`
and `PagesIsolated` with `pg1` replacing `(pgSlot u).rows`.
Modifies only `nR 1, 2, 3, 4` (and scratch `nR 17`); preserves all other `nR` registers. -/
def updateUHeaderAndExt (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.write (nR S 15) 0 (nR S 0),
           .write (nR S 15) 4 (nR S 1),
           .write (nR S 15) 7 (nR S 2),
           .read (nR S 0) 4 (nR S 1),
           .read (nR S 0) 5 (nR S 2),
           .read (nR S 15) 5 (nR S 3),
           .read (nR S 15) 6 (nR S 4)] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) ((copyKeyFields S (nR S 1) (nR S 3) (nR S 17)).code (nR S 17))
    ((copyKeyFields S (nR S 2) (nR S 4) (nR S 17)).code (nR S 17)))

theorem updateUHeaderAndExt_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned pg1 extFrame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {h u arity1 r1 : ℕ} {ar1W : Word} {a1 : List ℕ} {p1 : RecordKeys.Page (RecordKeys.Tree h)}
    {stOld : RecordKeys.Store (RecordKeys.Tree h)}
    (s : Store (NavRegs S) 12)
    (hst : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (huLive : u ∈ liveNodes)
    (hnU : NodeAt12 c addr loExt hiExt tickets owned u (.ptr (pgSlot u).root) (pgSlot u).arenaW
      stOld.arity stOld.dir.low stOld.dir.high)
    (hpgSubU : ∀ i row, (pgSlot u).rows.lookup i = some row → owned.lookup i = some row)
    (hheap : s.heap = (pg1 ∪ dropKeys owned (pgSlot u).rows.keys) ∪ extFrame)
    (hdisP1Rest : pg1.Disjoint (dropKeys owned (pgSlot u).rows.keys))
    (hdisP1EF : pg1.Disjoint extFrame)
    (hdisRestEF : (dropKeys owned (pgSlot u).rows.keys).Disjoint extFrame)
    (hpg1At : PageAt12 (fun ch => addr (nodeId h ch)) tickets pg1 p1 r1 ar1W a1)
    (hchLive : ∀ e0 ∈ pageItems p1, nodeId h e0.data ∈ liveNodes)
    (r0 : s.reg (nR S 0) = .ptr r1)
    (r1W : s.reg (nR S 1) = ar1W)
    (r2 : s.reg (nR S 2) = .scalar (arity1 : ℝ))
    (r15 : s.reg (nR S 15) = .ptr (addr u)) :
    let newSlot : PageSlot := ⟨pg1, r1, ar1W, a1⟩
    ∃ (t : Store (NavRegs S) 12) (owned1 : Rows 12) (work : ℕ),
      (updateUHeaderAndExt S).Runs s t work s.size ∧
      work ≤ 62 ∧
      t.heap = owned1 ∪ extFrame ∧
      owned1.Disjoint extFrame ∧
      t.size = s.size ∧
      owned1.keys = pg1.keys ∪ (owned.keys \ (pgSlot u).rows.keys) ∧
      StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr (Function.update pgSlot u newSlot)
        point tag tickets owned1 resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes ∧
      PagesIsolated addr (Function.update pgSlot u newSlot) owned1 resSet slot liveNodes ∧
      nonFleet owned1 resSet slot + (pgSlot u).rows.keys.card = nonFleet owned resSet slot + pg1.keys.card ∧
      NodeAt12 c addr loExt hiExt tickets owned1 u (.ptr r1) ar1W arity1 p1.low p1.high ∧
      (∀ i row, pg1.lookup i = some row → owned1.lookup i = some row) ∧
      (∀ v ∈ liveNodes, v ≠ u →
        owned1.lookup (addr v) = owned.lookup (addr v) ∧
        owned1.lookup (loExt v) = owned.lookup (loExt v) ∧
        owned1.lookup (hiExt v) = owned.lookup (hiExt v) ∧
        ∀ i ∈ (pgSlot v).rows.keys, owned1.lookup i = owned.lookup i) ∧
      (∀ k : Fin 20, k = 0 ∨ (5 ≤ k.val ∧ k ≠ 17) → t.reg (nR S k) = s.reg (nR S k)) := by
  intro newSlot
  let pgU := (pgSlot u).rows
  let ownedRest := dropKeys owned pgU.keys
  let owned0 : Rows 12 := pg1 ∪ ownedRest
  obtain ⟨_, _, _, hrestNode3, _, _, _, _⟩ := hst.split_nodePage huLive hpgSubU
  have hpgOldSub : pgU.keys ⊆ owned.keys := fun x hx =>
    Finmap.mem_of_lookup_eq_some (hpgSubU x _ (Finmap.mem_iff.mp (Finmap.mem_keys.mp hx)).choose_spec)
  have hdisO0_EF : owned0.Disjoint extFrame := rows_disj_union_left.mpr ⟨hdisP1EF, hdisRestEF⟩
  have hdisP1_RestKeys : Disjoint pg1.keys (owned.keys \ pgU.keys) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    exact hdisP1Rest x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp ((dropKeys_keys owned pgU.keys).symm ▸ hx2))
  obtain ⟨rUrow, hrURd, _, hrU3, _, hrU5, hrU6, _, hrU8, hrU9, hrU11⟩ := hnU.hdr
  obtain ⟨hrestA_u, hrestLo_u, hrestHi_u⟩ := hrestNode3 u huLive
  have hnotPgU : addr u ∉ pgU.keys ∧ loExt u ∉ pgU.keys ∧ hiExt u ∉ pgU.keys :=
    ⟨fun m => Finset.disjoint_left.mp (hst.nodePageDisjHdr u huLive) (by simp) m,
     fun m => Finset.disjoint_left.mp (hst.nodePageDisjHdr u huLive) (by simp) m,
     fun m => Finset.disjoint_left.mp (hst.nodePageDisjHdr u huLive) (by simp) m⟩
  have hrUInRest : addr u ∈ ownedRest := Finmap.mem_of_lookup_eq_some (hrestA_u.trans hrURd)
  have hloUInRest : loExt u ∈ ownedRest := by
    obtain ⟨_, rd, _⟩ := hnU.loKey; exact Finmap.mem_of_lookup_eq_some (hrestLo_u.trans rd)
  have hhiUInRest : hiExt u ∈ ownedRest := by
    obtain ⟨_, rd, _⟩ := hnU.hiKey; exact Finmap.mem_of_lookup_eq_some (hrestHi_u.trans rd)
  have hnotP1_3 : addr u ∉ pg1 ∧ loExt u ∉ pg1 ∧ hiExt u ∉ pg1 :=
    ⟨fun m => hdisP1Rest _ m hrUInRest, fun m => hdisP1Rest _ m hloUInRest, fun m => hdisP1Rest _ m hhiUInRest⟩
  have hrURdO0 : owned0.lookup (addr u) = some rUrow :=
    (Finmap.lookup_union_right hnotP1_3.1).trans (hrestA_u.trans hrURd)
  obtain ⟨r1Row, lo1, hi1, hr1Rd, hr1_4, hr1_5, _, _, hkoLo1, hkoHi1⟩ := hpg1At.tree.extrema
  have hr1InP1 : r1 ∈ pg1 := Finmap.mem_of_lookup_eq_some hr1Rd
  have hr1NeU : r1 ≠ addr u := fun eq => hnotP1_3.1 (eq ▸ hr1InP1)
  have hlo1InP1 : lo1 ∈ pg1 := by obtain ⟨_, rd, _⟩ := hkoLo1; exact Finmap.mem_of_lookup_eq_some rd
  have hhi1InP1 : hi1 ∈ pg1 := by obtain ⟨_, rd, _⟩ := hkoHi1; exact Finmap.mem_of_lookup_eq_some rd
  have hlo1NeU : lo1 ≠ addr u := fun eq => hnotP1_3.1 (eq ▸ hlo1InP1)
  have hhi1NeU : hi1 ≠ addr u := fun eq => hnotP1_3.1 (eq ▸ hhi1InP1)
  have hlo1NeLoU : lo1 ≠ loExt u := fun eq => hnotP1_3.2.1 (eq ▸ hlo1InP1)
  have hhi1NeHiU : hi1 ≠ hiExt u := fun eq => hnotP1_3.2.2 (eq ▸ hhi1InP1)
  have hhi1NeLoU : hi1 ≠ loExt u := fun eq => hnotP1_3.2.1 (eq ▸ hhi1InP1)
  -- Step 1: write `rU[0,4,7]` and load `lo1, hi1, loExt u, hiExt u`
  let rUrow' : Fin 12 → Word :=
    Function.update (Function.update (Function.update rUrow 0 (.ptr r1)) 4 ar1W) 7 (.scalar (arity1 : ℝ))
  let ownedA : Rows 12 := owned0.insert (addr u) rUrow'
  have hdisOA_EF : ownedA.Disjoint extFrame := by
    intro x hx1 hx2
    rcases Finmap.mem_insert.mp hx1 with rfl | hx0
    · exact hdisRestEF _ hrUInRest hx2
    · exact hdisO0_EF x hx0 hx2
  have hOAKeys : ownedA.keys = owned0.keys := by
    rw [rows_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hrURdO0))]
  let s1 : Store (NavRegs S) 12 :=
    ⟨Function.update (Function.update (Function.update (Function.update s.reg
      (nR S 1) (.ptr lo1)) (nR S 2) (.ptr hi1)) (nR S 3) (.ptr (loExt u))) (nR S 4) (.ptr (hiExt u)),
     ownedA ∪ extFrame⟩
  have hstep1Heap : s.heap.insert (addr u) rUrow' = ownedA ∪ extFrame := by
    rw [hheap]
    apply Finmap.ext_lookup; intro x
    by_cases hxu : x = addr u
    · subst hxu
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
    · rw [Finmap.lookup_insert_of_ne _ hxu]
      by_cases hx0 : x ∈ owned0
      · rw [Finmap.lookup_union_left hx0, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr hx0)),
          Finmap.lookup_insert_of_ne _ hxu]
      · have hxA : x ∉ ownedA := fun m => (Finmap.mem_insert.mp m).elim hxu hx0
        rw [Finmap.lookup_union_right hx0, Finmap.lookup_union_right hxA]
  have hrURdS : s.heap.lookup (addr u) = some rUrow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hrURdO0), hrURdO0]
  have hr1RdAfter : (ownedA ∪ extFrame).lookup r1 = some r1Row := by
    have hmem : r1 ∈ ownedA := Finmap.mem_insert.mpr (.inr (Finmap.mem_union.mpr (.inl hr1InP1)))
    rw [Finmap.lookup_union_left hmem, Finmap.lookup_insert_of_ne _ hr1NeU, Finmap.lookup_union_left hr1InP1, hr1Rd]
  have hrURdAfter : (ownedA ∪ extFrame).lookup (addr u) = some rUrow' := by
    rw [Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
  have hev1 : (ops [.write (nR S 15) 0 (nR S 0),
           .write (nR S 15) 4 (nR S 1),
           .write (nR S 15) 7 (nR S 2),
           .read (nR S 0) 4 (nR S 1),
           .read (nR S 0) 5 (nR S 2),
           .read (nR S 15) 5 (nR S 3),
           .read (nR S 15) 6 (nR S 4)] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, r0, r1W, r2, r15, hrURdS, Store.put,
      nR_eq_iff, hstep1Heap, hr1RdAfter, hr1_4, hr1_5, hrURdAfter, hrU5, hrU6, s1, rUrow']
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Sz : s1.size = s.size := by
    show (ownedA ∪ extFrame).keys.card = s.heap.keys.card
    rw [hheap, rows_union_card hdisOA_EF, rows_union_card hdisO0_EF, hOAKeys]
  -- Steps 2 & 3: `copyKeyFields` for `loExt u ← lo1` and `hiExt u ← hi1`
  have hlo1_OA : KeyOwned12 tickets ownedA lo1 p1.low :=
    hkoLo1.mono ((Finmap.lookup_insert_of_ne _ hlo1NeU).trans (Finmap.lookup_union_left hlo1InP1))
  have hhi1_OA : KeyOwned12 tickets ownedA hi1 p1.high :=
    hkoHi1.mono ((Finmap.lookup_insert_of_ne _ hhi1NeU).trans (Finmap.lookup_union_left hhi1InP1))
  have hloU_OA : KeyOwned12 tickets ownedA (loExt u) stOld.dir.low :=
    hnU.loKey.mono ((Finmap.lookup_insert_of_ne _ hnU.loNeAddr).trans
      ((Finmap.lookup_union_right hnotP1_3.2.1).trans hrestLo_u))
  have hhiU_OA : KeyOwned12 tickets ownedA (hiExt u) stOld.dir.high :=
    hnU.hiKey.mono ((Finmap.lookup_insert_of_ne _ hnU.hiNeAddr).trans
      ((Finmap.lookup_union_right hnotP1_3.2.2).trans hrestHi_u))
  obtain ⟨s2, rowLoNew, step2, hs2h, hdisOB_EF, hOBKeys, hloU_OB, _, hs2Keep, _⟩ :=
    copyKeyFields_inplace_runs S 1 3 (by decide) (by decide) s1 rfl hdisOA_EF
      (by simp [s1, nR_eq_iff]) (by simp [s1, nR_eq_iff]) hlo1_OA hloU_OA hlo1NeLoU
  let ownedB := ownedA.insert (loExt u) rowLoNew
  obtain ⟨t, rowHiNew, step3, hth, hdisO1_EF, hO1KeysEqB, hhiU_O1, _, htKeep, _⟩ :=
    copyKeyFields_inplace_runs S 2 4 (by decide) (by decide) s2 hs2h hdisOB_EF
      ((hs2Keep 2 (by decide)).trans (by simp [s1, nR_eq_iff]))
      ((hs2Keep 4 (by decide)).trans (by simp [s1]))
      (hhi1_OA.mono (Finmap.lookup_insert_of_ne _ hhi1NeLoU))
      (hhiU_OA.mono (Finmap.lookup_insert_of_ne _ hnU.loNeHi.symm))
      hhi1NeHiU
  let owned1 := ownedB.insert (hiExt u) rowHiNew
  have hfull := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) step2 step3)
  -- Keys and structural invariants
  have hO0Keys : owned0.keys = pg1.keys ∪ (owned.keys \ pgU.keys) := by
    simp only [owned0, Finmap.keys_union, ownedRest, dropKeys_keys]
  have hO1Keys : owned1.keys = pg1.keys ∪ (owned.keys \ pgU.keys) :=
    hO1KeysEqB.trans (hOBKeys.trans (hOAKeys.trans hO0Keys))
  have hs2Sz : s2.size = s.size := by
    show s2.heap.keys.card = s.heap.keys.card
    rw [hs2h, hheap, rows_union_card hdisOB_EF, rows_union_card hdisO0_EF, hOBKeys, hOAKeys]
  have htSz : t.size = s.size := by
    show t.heap.keys.card = s.heap.keys.card
    rw [hth, hheap, rows_union_card hdisO1_EF, rows_union_card hdisO0_EF, hO1KeysEqB, hOBKeys, hOAKeys]
  have hout1 : ∀ x ∈ owned.keys \ pgU.keys, x ≠ addr u → x ≠ loExt u → x ≠ hiExt u →
      owned1.lookup x = owned.lookup x := fun x hx hneA hneLo hneHi => by
    have hnotP : x ∉ pgU.keys := (Finset.mem_sdiff.mp hx).2
    have hnotP1 : x ∉ pg1 := fun m => Finset.disjoint_left.mp hdisP1_RestKeys (Finmap.mem_keys.mpr m) hx
    simp only [owned1, ownedB, ownedA, owned0]
    rw [Finmap.lookup_insert_of_ne _ hneHi, Finmap.lookup_insert_of_ne _ hneLo,
      Finmap.lookup_insert_of_ne _ hneA, Finmap.lookup_union_right hnotP1,
      dropKeys_lookup, ite_eq_right hnotP]
  have hrURdO1 : owned1.lookup (addr u) = some rUrow' := by
    simp only [owned1, ownedB, ownedA]
    rw [Finmap.lookup_insert_of_ne _ hnU.hiNeAddr.symm, Finmap.lookup_insert_of_ne _ hnU.loNeAddr.symm,
      Finmap.lookup_insert]
  have hloU_O1 : KeyOwned12 tickets owned1 (loExt u) p1.low :=
    hloU_OB.mono (Finmap.lookup_insert_of_ne _ hnU.loNeHi)
  have hkeepR : ∀ rRow, owned.lookup (addr u) = some rRow →
      ∃ rRow', owned1.lookup (addr u) = some rRow' ∧ rRow' 1 = rRow 1 ∧ rRow' 2 = rRow 2 ∧ rRow' 10 = rRow 10 := by
    intro rRow rd
    have heq : rRow = rUrow := Option.some.inj (rd.symm.trans hrURd)
    subst heq
    exact ⟨rUrow', hrURdO1, by simp [rUrow'], by simp [rUrow'], by simp [rUrow']⟩
  have hflSubRest : fleetKeys resSet slot ⊆ owned.keys \ pgU.keys := fun x hx =>
    Finset.mem_sdiff.mpr ⟨hst.bkt.fleet.keys_sub hx, fun hp =>
      Finset.disjoint_left.mp hst.structDisjFleet (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huLive, Finset.mem_union_right _ hp⟩))) hx⟩
  have hpg1DisFl : Disjoint pg1.keys (fleetKeys resSet slot) := hdisP1_RestKeys.mono_right hflSubRest
  have hO1NF : owned1.keys \ fleetKeys resSet slot = pg1.keys ∪ ((owned.keys \ pgU.keys) \ fleetKeys resSet slot) := by
    rw [hO1Keys, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hpg1DisFl]
  have htkInRestNF : tickets.keys ⊆ (owned.keys \ pgU.keys) \ fleetKeys resSet slot := fun x hx => by
    have hxOld : x ∈ owned.keys \ fleetKeys resSet slot := by
      rw [hst.ownedPartition]; exact Finset.mem_union_left _ hx
    have hxNotPg : x ∉ pgU.keys := fun hp =>
      Finset.disjoint_left.mp hst.ticketsDisjStruct hx (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huLive, Finset.mem_union_right _ hp⟩)))
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hxOld).1, hxNotPg⟩, (Finset.mem_sdiff.mp hxOld).2⟩
  have htkInO1NF : tickets.keys ⊆ owned1.keys \ fleetKeys resSet slot := fun x hx =>
    hO1NF ▸ Finset.mem_union_right _ (htkInRestNF hx)
  have huInRes : addr u ∈ resSet := hst.resEq ▸ Finset.mem_image_of_mem addr (List.mem_toFinset.mpr huLive)
  obtain ⟨_, _, ⟨rUH, rdUH, hUH1, hUH2⟩, _⟩ := S.header_mem (hst.bkt.fleet.slots (addr u) huInRes)
  have hrUHEq : rUH = rUrow := Option.some.inj (rdUH.symm.trans hrURd)
  subst rUH
  -- Helper: every `f : Fin 6` pointer out of `pg1` lands in `pg1 ∪ tickets ∪ {addr ch}`
  have hpg1Ptrs : ∀ j row, pg1.lookup j = some row → ∀ f : Fin 6, ∀ a0, row (Fin.castAdd 6 f) = .ptr a0 →
      a0 ∈ pg1.keys ∨ a0 ∈ tickets.keys ∨ (∃ e0 ∈ pageItems p1, a0 = addr (nodeId h e0.data)) := by
    intro j row rd f a0 hf
    have hf10 : row (Fin.castAdd 2 (Fin.castAdd 4 f)) = .ptr a0 := by
      have : Fin.castAdd 2 (Fin.castAdd 4 f) = Fin.castAdd 6 f := Fin.ext rfl
      rwa [this]
    rcases hpg1At.tree.closed09 j (hpg1At.keys ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
        row rd (Fin.castAdd 4 f) a0 hf10 with h1 | h2 | h3
    · exact .inl (hpg1At.keys.symm ▸ h1)
    · exact .inr (.inl h2)
    · exact .inr (.inr h3)
  have hclosed1 : ∀ j row, owned1.lookup j = some row → j ∉ fleetKeys resSet slot →
      ∀ f : Fin 6, ∀ a0, row (Fin.castAdd 6 f) = .ptr a0 →
        a0 ∈ owned1.keys \ fleetKeys resSet slot ∨ (∃ s0 ∈ resSet, a0 = (slot s0).header) := by
    intro j row rd hjNF f a0 hf
    by_cases hjHi : j = hiExt u
    · subst j; exact .inl (htkInO1NF (hhiU_O1.ptrs row rd (Fin.castAdd 4 f) a0 hf))
    · by_cases hjLo : j = loExt u
      · subst j; exact .inl (htkInO1NF (hloU_O1.ptrs row rd (Fin.castAdd 4 f) a0 hf))
      · by_cases hjU : j = addr u
        · subst j
          have hrowEq : row = rUrow' := Option.some.inj (rd.symm.trans hrURdO1)
          subst row
          fin_cases f
          · have h0 : rUrow' 0 = .ptr a0 := hf
            simp only [rUrow', Function.update_of_ne (by decide : (0 : Fin 12) ≠ 7),
              Function.update_of_ne (by decide : (0 : Fin 12) ≠ 4), Function.update_self, Word.ptr.injEq] at h0
            subst h0; left; rw [hO1NF]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr hr1InP1)
          · have h1 : rUrow' 1 = .ptr a0 := hf
            simp only [rUrow', Function.update_of_ne (by decide : (1 : Fin 12) ≠ 7),
              Function.update_of_ne (by decide : (1 : Fin 12) ≠ 4),
              Function.update_of_ne (by decide : (1 : Fin 12) ≠ 0), hUH1, Word.ptr.injEq] at h1
            subst h1; exact .inr ⟨addr u, huInRes, rfl⟩
          · have h2 : rUrow' 2 = .ptr a0 := hf
            simp only [rUrow', Function.update_of_ne (by decide : (2 : Fin 12) ≠ 7),
              Function.update_of_ne (by decide : (2 : Fin 12) ≠ 4),
              Function.update_of_ne (by decide : (2 : Fin 12) ≠ 0), hUH2, Word.ptr.injEq] at h2
            subst h2; exact .inr ⟨addr u, huInRes, rfl⟩
          · have h3 : rUrow' 3 = .ptr a0 := hf
            simp only [rUrow', Function.update_of_ne (by decide : (3 : Fin 12) ≠ 7),
              Function.update_of_ne (by decide : (3 : Fin 12) ≠ 4),
              Function.update_of_ne (by decide : (3 : Fin 12) ≠ 0), hrU3] at h3
            cases h3
          · have h4 : rUrow' 4 = .ptr a0 := hf
            simp only [rUrow', Function.update_of_ne (by decide : (4 : Fin 12) ≠ 7), Function.update_self, hpg1At.head] at h4
            cases ha1 : a1 with
            | nil => simp [Arena.front, ha1] at h4
            | cons x1 xs1 =>
              simp [Arena.front, ha1] at h4; subst h4
              left; rw [hO1NF]; exact Finset.mem_union_left _ (hpg1At.keys ▸ by simp [ha1])
          · have h5 : rUrow' 5 = .ptr a0 := hf
            simp only [rUrow', Function.update_of_ne (by decide : (5 : Fin 12) ≠ 7),
              Function.update_of_ne (by decide : (5 : Fin 12) ≠ 4),
              Function.update_of_ne (by decide : (5 : Fin 12) ≠ 0), hrU5, Word.ptr.injEq] at h5
            subst h5; left; rw [hO1NF]
            have hloInNF : loExt u ∈ owned.keys \ fleetKeys resSet slot := by
              rw [hst.ownedPartition]
              exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huLive, by simp [nodeOwnKeys]⟩)))
            exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hloInNF).1, hnotPgU.2.1⟩, (Finset.mem_sdiff.mp hloInNF).2⟩)
        · by_cases hjP1 : j ∈ pg1
          · have rdP1 : pg1.lookup j = some row := by
              simp only [owned1, ownedB, ownedA, owned0] at rd
              rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo,
                Finmap.lookup_insert_of_ne _ hjU, Finmap.lookup_union_left hjP1] at rd
            left; rw [hO1NF]
            rcases hpg1Ptrs j row rdP1 f a0 hf with hInP | hInT | ⟨e0, he0, rfl⟩
            · exact Finset.mem_union_left _ hInP
            · exact Finset.mem_union_right _ (htkInRestNF hInT)
            · have hvLive := hchLive e0 he0
              have hvNF : addr (nodeId h e0.data) ∈ owned.keys \ fleetKeys resSet slot := by
                rw [hst.ownedPartition]
                exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
                  (Finset.mem_biUnion.mpr ⟨nodeId h e0.data, List.mem_toFinset.mpr hvLive, by simp [nodeOwnKeys]⟩)))
              have hnotP : addr (nodeId h e0.data) ∉ pgU.keys := by
                by_cases heq : nodeId h e0.data = u
                · rw [heq]; exact hnotPgU.1
                · exact fun hp => Finset.disjoint_left.mp (hst.nodeOwnDisj _ hvLive u huLive heq)
                    (by simp [nodeOwnKeys]) (Finset.mem_union_right _ hp)
              exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hvNF).1, hnotP⟩, (Finset.mem_sdiff.mp hvNF).2⟩)
          · have hjRest : j ∈ ownedRest := by
              have hm := Finmap.mem_of_lookup_eq_some rd
              simp only [owned1, ownedB, ownedA, owned0, Finmap.mem_insert, Finmap.mem_union] at hm
              rcases hm with rfl | rfl | rfl | h1 | h2
              · exact (hjHi rfl).elim
              · exact (hjLo rfl).elim
              · exact (hjU rfl).elim
              · exact (hjP1 h1).elim
              · exact h2
            have hjNotPgU : j ∉ pgU.keys := (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr hjRest)).2
            have rdOld : owned.lookup j = some row := by
              simp only [owned1, ownedB, ownedA, owned0] at rd
              rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo,
                Finmap.lookup_insert_of_ne _ hjU, Finmap.lookup_union_right hjP1,
                dropKeys_lookup, ite_eq_right hjNotPgU] at rd
            rcases hst.bkt.closedNonFleet6 j row rdOld hjNF f a0 hf with h1 | h2
            · have haNotPgU : a0 ∉ pgU.keys := hiso u huLive j row rdOld hjNF hjNotPgU hjU f a0 hf
              left; rw [hO1NF]
              exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp h1).1, haNotPgU⟩, (Finset.mem_sdiff.mp h1).2⟩)
            · exact .inr h2
  obtain ⟨hst1, hnfEq⟩ := hst.replace_node huLive newSlot hpgOldSub hdisP1_RestKeys hO1Keys hout1 hkeepR hclosed1
  -- Re-establish `PagesIsolated` on `owned1`
  have hiso1 : PagesIsolated addr (Function.update pgSlot u newSlot) owned1 resSet slot liveNodes := by
    intro v hv j row rd hjNF hjNotPg hjNeAddr f a0 hf
    by_cases hvu : v = u
    · subst hvu
      simp only [Function.update_self, newSlot] at hjNotPg ⊢
      by_cases hjHi : j = hiExt v
      · subst j
        have htk := hhiU_O1.ptrs row rd (Fin.castAdd 4 f) a0 hf
        exact fun hm => Finset.disjoint_left.mp hdisP1_RestKeys hm (Finset.mem_sdiff.mp (htkInRestNF htk)).1
      · by_cases hjLo : j = loExt v
        · subst j
          have htk := hloU_O1.ptrs row rd (Fin.castAdd 4 f) a0 hf
          exact fun hm => Finset.disjoint_left.mp hdisP1_RestKeys hm (Finset.mem_sdiff.mp (htkInRestNF htk)).1
        · have hjNotP1 : j ∉ pg1 := fun m => hjNotPg (Finmap.mem_keys.mpr m)
          have hjRest : j ∈ ownedRest := by
            have hm := Finmap.mem_of_lookup_eq_some rd
            simp only [owned1, ownedB, ownedA, owned0, Finmap.mem_insert, Finmap.mem_union] at hm
            rcases hm with rfl | rfl | rfl | h1 | h2
            · exact (hjHi rfl).elim
            · exact (hjLo rfl).elim
            · exact (hjNeAddr rfl).elim
            · exact (hjNotP1 h1).elim
            · exact h2
          have hjNotPgU : j ∉ pgU.keys := (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr hjRest)).2
          have rdOld : owned.lookup j = some row := by
            simp only [owned1, ownedB, ownedA, owned0] at rd
            rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo,
              Finmap.lookup_insert_of_ne _ hjNeAddr, Finmap.lookup_union_right hjNotP1,
              dropKeys_lookup, ite_eq_right hjNotPgU] at rd
          have haOld : a0 ∈ owned.keys := hst.bkt.closed6 j row rdOld f a0 hf
          have haNotPgU : a0 ∉ pgU.keys := hiso v hv j row rdOld hjNF hjNotPgU hjNeAddr f a0 hf
          exact fun hm => Finset.disjoint_left.mp hdisP1_RestKeys hm (Finset.mem_sdiff.mpr ⟨haOld, haNotPgU⟩)
    · simp only [Function.update_of_ne hvu] at hjNotPg ⊢
      have hpgVSubRest : (pgSlot v).rows.keys ⊆ owned.keys \ pgU.keys := fun x hx =>
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hst.ownedPartition.symm ▸ Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, Finset.mem_union_right _ hx⟩))))).1,
          fun hp => Finset.disjoint_left.mp (hst.nodeOwnDisj v hv u huLive hvu)
            (Finset.mem_union_right _ hx) (Finset.mem_union_right _ hp)⟩
      have hpgVDisTk : Disjoint (pgSlot v).rows.keys tickets.keys :=
        (hst.ticketsDisjStruct.mono_right (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, Finset.mem_union_right _ hx⟩)))).symm
      by_cases hjHi : j = hiExt u
      · subst j; exact fun hm => Finset.disjoint_left.mp hpgVDisTk hm (hhiU_O1.ptrs row rd (Fin.castAdd 4 f) a0 hf)
      · by_cases hjLo : j = loExt u
        · subst j; exact fun hm => Finset.disjoint_left.mp hpgVDisTk hm (hloU_O1.ptrs row rd (Fin.castAdd 4 f) a0 hf)
        · by_cases hjU : j = addr u
          · subst j
            have hrowEq : row = rUrow' := Option.some.inj (rd.symm.trans hrURdO1)
            subst row
            fin_cases f
            · have h0 : rUrow' 0 = .ptr a0 := hf
              simp only [rUrow', Function.update_of_ne (by decide : (0 : Fin 12) ≠ 7),
                Function.update_of_ne (by decide : (0 : Fin 12) ≠ 4), Function.update_self, Word.ptr.injEq] at h0
              subst h0; exact fun hm => Finset.disjoint_left.mp hdisP1_RestKeys (Finmap.mem_keys.mpr hr1InP1) (hpgVSubRest hm)
            · have h1 : rUrow' 1 = .ptr a0 := hf
              simp only [rUrow', Function.update_of_ne (by decide : (1 : Fin 12) ≠ 7),
                Function.update_of_ne (by decide : (1 : Fin 12) ≠ 4),
                Function.update_of_ne (by decide : (1 : Fin 12) ≠ 0), hUH1, Word.ptr.injEq] at h1
              subst h1
              have hfl : (slot (addr u)).header ∈ fleetKeys resSet slot :=
                Finset.mem_biUnion.mpr ⟨addr u, huInRes, (S.header_mem (hst.bkt.fleet.slots (addr u) huInRes)).1⟩
              exact fun hm => Finset.disjoint_left.mp hst.structDisjFleet (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, Finset.mem_union_right _ hm⟩))) hfl
            · have h2 : rUrow' 2 = .ptr a0 := hf
              simp only [rUrow', Function.update_of_ne (by decide : (2 : Fin 12) ≠ 7),
                Function.update_of_ne (by decide : (2 : Fin 12) ≠ 4),
                Function.update_of_ne (by decide : (2 : Fin 12) ≠ 0), hUH2, Word.ptr.injEq] at h2
              subst h2
              have hfl : (slot (addr u)).header ∈ fleetKeys resSet slot :=
                Finset.mem_biUnion.mpr ⟨addr u, huInRes, (S.header_mem (hst.bkt.fleet.slots (addr u) huInRes)).1⟩
              exact fun hm => Finset.disjoint_left.mp hst.structDisjFleet (Finset.mem_union_left _ (Finset.mem_union_left _
                (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, Finset.mem_union_right _ hm⟩))) hfl
            · have h3 : rUrow' 3 = .ptr a0 := hf
              simp only [rUrow', Function.update_of_ne (by decide : (3 : Fin 12) ≠ 7),
                Function.update_of_ne (by decide : (3 : Fin 12) ≠ 4),
                Function.update_of_ne (by decide : (3 : Fin 12) ≠ 0), hrU3] at h3
              cases h3
            · have h4 : rUrow' 4 = .ptr a0 := hf
              simp only [rUrow', Function.update_of_ne (by decide : (4 : Fin 12) ≠ 7), Function.update_self, hpg1At.head] at h4
              cases ha1 : a1 with
              | nil => simp [Arena.front, ha1] at h4
              | cons x1 xs1 =>
                simp [Arena.front, ha1] at h4; subst h4
                exact fun hm => Finset.disjoint_left.mp hdisP1_RestKeys (hpg1At.keys ▸ by simp [ha1]) (hpgVSubRest hm)
            · have h5 : rUrow' 5 = .ptr a0 := hf
              simp only [rUrow', Function.update_of_ne (by decide : (5 : Fin 12) ≠ 7),
                Function.update_of_ne (by decide : (5 : Fin 12) ≠ 4),
                Function.update_of_ne (by decide : (5 : Fin 12) ≠ 0), hrU5, Word.ptr.injEq] at h5
              subst h5
              exact fun hm => Finset.disjoint_left.mp (hst.nodeOwnDisj u huLive v hv (Ne.symm hvu))
                (by simp [nodeOwnKeys]) (Finset.mem_union_right _ hm)
          · by_cases hjP1 : j ∈ pg1
            · have rdP1 : pg1.lookup j = some row := by
                simp only [owned1, ownedB, ownedA, owned0] at rd
                rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo,
                  Finmap.lookup_insert_of_ne _ hjU, Finmap.lookup_union_left hjP1] at rd
              rcases hpg1Ptrs j row rdP1 f a0 hf with hInP | hInT | ⟨e0, he0, rfl⟩
              · exact fun hm => Finset.disjoint_left.mp hdisP1_RestKeys hInP (hpgVSubRest hm)
              · exact fun hm => Finset.disjoint_left.mp hpgVDisTk hm hInT
              · have hwLive := hchLive e0 he0
                by_cases heq : nodeId h e0.data = v
                · rw [heq]; exact fun hm => Finset.disjoint_left.mp (hst.nodePageDisjHdr v hv) (by simp) hm
                · exact fun hm => Finset.disjoint_left.mp (hst.nodeOwnDisj _ hwLive v hv heq)
                    (by simp [nodeOwnKeys]) (Finset.mem_union_right _ hm)
            · have hjRest : j ∈ ownedRest := by
                have hm := Finmap.mem_of_lookup_eq_some rd
                simp only [owned1, ownedB, ownedA, owned0, Finmap.mem_insert, Finmap.mem_union] at hm
                rcases hm with rfl | rfl | rfl | h1 | h2
                · exact (hjHi rfl).elim
                · exact (hjLo rfl).elim
                · exact (hjU rfl).elim
                · exact (hjP1 h1).elim
                · exact h2
              have hjNotPgU : j ∉ pgU.keys := (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr hjRest)).2
              have rdOld : owned.lookup j = some row := by
                simp only [owned1, ownedB, ownedA, owned0] at rd
                rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo,
                  Finmap.lookup_insert_of_ne _ hjU, Finmap.lookup_union_right hjP1,
                  dropKeys_lookup, ite_eq_right hjNotPgU] at rd
              exact hiso v hv j row rdOld hjNF hjNotPg hjNeAddr f a0 hf
  have hnodeU1 : NodeAt12 c addr loExt hiExt tickets owned1 u (.ptr r1) ar1W arity1 p1.low p1.high :=
    ⟨⟨rUrow', hrURdO1, by simp [rUrow'], by simp [rUrow', hrU3], by simp [rUrow'], by simp [rUrow', hrU5],
      by simp [rUrow', hrU6], by simp [rUrow'], by simp [rUrow', hrU8], by simp [rUrow', hrU9], by simp [rUrow', hrU11]⟩,
      hloU_O1, hhiU_O1, hnU.loNeHi, hnU.loNeAddr, hnU.hiNeAddr⟩
  have hpg1Sub : ∀ i row, pg1.lookup i = some row → owned1.lookup i = some row := fun i row rd => by
    have hiIn : i ∈ pg1 := Finmap.mem_of_lookup_eq_some rd
    have hneA : i ≠ addr u := fun eq => hnotP1_3.1 (eq ▸ hiIn)
    have hneLo : i ≠ loExt u := fun eq => hnotP1_3.2.1 (eq ▸ hiIn)
    have hneHi : i ≠ hiExt u := fun eq => hnotP1_3.2.2 (eq ▸ hiIn)
    simp only [owned1, ownedB, ownedA, owned0]
    rw [Finmap.lookup_insert_of_ne _ hneHi, Finmap.lookup_insert_of_ne _ hneLo,
      Finmap.lookup_insert_of_ne _ hneA, Finmap.lookup_union_left hiIn, rd]
  have hownUnchanged : ∀ v ∈ liveNodes, v ≠ u →
      owned1.lookup (addr v) = owned.lookup (addr v) ∧
      owned1.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned1.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned1.lookup i = owned.lookup i := fun v hv hvu => by
    have hdisOwn := hst.nodeOwnDisj v hv u huLive hvu
    have hmemO : ∀ a0 ∈ nodeOwnKeys addr loExt hiExt pgSlot v, a0 ∈ owned.keys \ pgU.keys := fun a0 ha0 =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hst.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha0⟩))))).1,
        fun hpg => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_right _ hpg)⟩
    have hne3 : ∀ a0 ∈ nodeOwnKeys addr loExt hiExt pgSlot v, a0 ≠ addr u ∧ a0 ≠ loExt u ∧ a0 ≠ hiExt u := fun a0 ha0 =>
      ⟨fun e => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_left _ (e ▸ by simp)),
       fun e => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_left _ (e ▸ by simp)),
       fun e => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_left _ (e ▸ by simp))⟩
    refine ⟨hout1 _ (hmemO _ (by simp [nodeOwnKeys])) (hne3 _ (by simp [nodeOwnKeys])).1
        (hne3 _ (by simp [nodeOwnKeys])).2.1 (hne3 _ (by simp [nodeOwnKeys])).2.2,
      hout1 _ (hmemO _ (by simp [nodeOwnKeys])) (hne3 _ (by simp [nodeOwnKeys])).1
        (hne3 _ (by simp [nodeOwnKeys])).2.1 (hne3 _ (by simp [nodeOwnKeys])).2.2,
      hout1 _ (hmemO _ (by simp [nodeOwnKeys])) (hne3 _ (by simp [nodeOwnKeys])).1
        (hne3 _ (by simp [nodeOwnKeys])).2.1 (hne3 _ (by simp [nodeOwnKeys])).2.2,
      fun i hi => hout1 i (hmemO i (Finset.mem_union_right _ hi)) (hne3 i (Finset.mem_union_right _ hi)).1
        (hne3 i (Finset.mem_union_right _ hi)).2.1 (hne3 i (Finset.mem_union_right _ hi)).2.2⟩
  have hcost1 : (ops [.write (nR S 15) 0 (nR S 0),
           .write (nR S 15) 4 (nR S 1),
           .write (nR S 15) 7 (nR S 2),
           .read (nR S 0) 4 (nR S 1),
           .read (nR S 0) 5 (nR S 2),
           .read (nR S 15) 5 (nR S 3),
           .read (nR S 15) 6 (nR S 4)] : Script (NavRegs S) 12).cost ≤ 14 := by simp [ops, Script.cost]
  refine ⟨t, owned1, _,
    hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega⟩),
    by omega, hth, hdisO1_EF, htSz, hO1Keys, hst1, hiso1, hnfEq, hnodeU1, hpg1Sub, hownUnchanged, fun k hk => ?_⟩
  have h17 : k ≠ 17 := by rcases hk with rfl | ⟨_, h⟩; decide; exact h
  have h1 : k ≠ 1 := by rcases hk with rfl | ⟨h, _⟩; decide; intro e; subst e; omega
  have h2 : k ≠ 2 := by rcases hk with rfl | ⟨h, _⟩; decide; intro e; subst e; omega
  have h3 : k ≠ 3 := by rcases hk with rfl | ⟨h, _⟩; decide; intro e; subst e; omega
  have h4 : k ≠ 4 := by rcases hk with rfl | ⟨h, _⟩; decide; intro e; subst e; omega
  exact (htKeep k h17).trans ((hs2Keep k h17).trans (by simp [s1, nR_eq_iff, h1, h2, h3, h4]))

end UpdateU

/-! ### 2. `enqueueEvent S`: Allocate One Split Event Cell & Append to FIFO `EventQueue` -/

section EnqueueEvent
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Allocate one 6-field event cell for `(old = nR 15, sibling = nR 6)` and append it to the
FIFO `EventQueue (nR 16 = hdW, nR 14 = tlW)`. Sets `evCell[2] := .nil` if `nR 11 = .nil`
(pending root split), else `(nR 11[0])[8]`. Preserves `nR 5, 6, 9, 10, 11, 15, 18, 19`. -/
def enqueueEvent (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) (Barrier.allocReg (nR S 0))
  (.seq (nR S 17)
    ((ops [.read (nR S 15) 8 (nR S 1),
           .write (nR S 0) 0 (nR S 1),
           .read (nR S 6) 8 (nR S 1),
           .write (nR S 0) 1 (nR S 1)] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17)
    (.branch (.equal (nR S 11) (nR S 19))
      ((ops [.write (nR S 0) 2 (nR S 19)] : Script (NavRegs S) 12).code (nR S 17))
      ((ops [.read (nR S 11) 0 (nR S 1),
             .read (nR S 1) 8 (nR S 1),
             .write (nR S 0) 2 (nR S 1)] : Script (NavRegs S) 12).code (nR S 17)))
  (.seq (nR S 17)
    ((ops [.write (nR S 0) 3 (nR S 19),
           .read (nR S 15) 6 (nR S 1),
           .write (nR S 0) 4 (nR S 1),
           .read (nR S 6) 5 (nR S 1),
           .write (nR S 0) 5 (nR S 1)] : Script (NavRegs S) 12).code (nR S 17))
    (.branch (.equal (nR S 14) (nR S 19))
      ((ops [.assignment (.copy (nR S 0) (nR S 16)),
             .assignment (.copy (nR S 0) (nR S 14))] : Script (NavRegs S) 12).code (nR S 17))
      ((ops [.write (nR S 14) 3 (nR S 0),
             .assignment (.copy (nR S 0) (nR S 14))] : Script (NavRegs S) 12).code (nR S 17))))))

theorem enqueueEvent_runs (S : PhysSecondary hp X)
    {c addr loExt hiExt pgSlot tag tickets owned restStkRows evRows frame extents}
    {h hRoot rootPar u sib : ℕ} {cur : RecordKeys.Tree (h + 1)} {tRoot : RecordKeys.Tree hRoot}
    {up : AscentPath (h + 1) cur hRoot tRoot}
    {evs : List RecordKeys.Event} {evAddrs : List ℕ} {evNew : RecordKeys.Event}
    {dirU arU dirSib arSib : Word} {arityU aritySib : ℕ} {loU hiU loSib hiSib : RecordKeys.Key}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = restStkRows ∪ (evRows ∪ (owned ∪ frame)))
    (hdisR_E : restStkRows.Disjoint evRows) (hdisR_O : restStkRows.Disjoint owned) (hdisR_F : restStkRows.Disjoint frame)
    (hdisE_O : evRows.Disjoint owned) (hdisE_F : evRows.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevQ : EventQueue c loExt hiExt evRows false (s.reg (nR S 16)) (s.reg (nR S 14)) evs evAddrs)
    (hastk : AscentStack addr pgSlot tickets restStkRows (s.reg (nR S 11)) up)
    (hanc : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up)
    (hnU : NodeAt12 c addr loExt hiExt tickets owned u dirU arU arityU loU hiU)
    (hnSib : NodeAt12 c addr loExt hiExt tickets owned sib dirSib arSib aritySib loSib hiSib)
    (hevOld : evNew.old = u) (hevSib : evNew.sibling = sib) (hevPar : evNew.parent = up.parentOf rootPar)
    (r6 : s.reg (nR S 6) = .ptr (addr sib))
    (r15 : s.reg (nR S 15) = .ptr (addr u))
    (r19 : s.reg (nR S 19) = .nil) :
    ∃ (t : Store (NavRegs S) 12) (evRows' : Rows 12) (pNew : ℕ) (work : ℕ),
      (enqueueEvent S).Runs s t work (s.size + 1) ∧
      work ≤ 44 ∧
      t.heap = restStkRows ∪ (evRows' ∪ (owned ∪ frame)) ∧
      restStkRows.Disjoint evRows' ∧ evRows'.Disjoint owned ∧ evRows'.Disjoint frame ∧
      evRows'.keys = (evAddrs ++ [pNew]).toFinset ∧ (evAddrs ++ [pNew]).Nodup ∧
      EventQueue c loExt hiExt evRows' (pathIsTop up) (t.reg (nR S 16)) (t.reg (nR S 14))
        (evs ++ [evNew]) (evAddrs ++ [pNew]) ∧
      (∀ k : Fin 20, k = 5 ∨ k = 6 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 15 ∨ k = 18 ∨ k = 19 →
        t.reg (nR S k) = s.reg (nR S k)) := by
  have hOInS : ∀ x r, owned.lookup x = some r → s.heap.lookup x = some r := fun x r rd => by
    have hm := Finmap.mem_of_lookup_eq_some rd
    rw [hheap, Finmap.lookup_union_right (fun m => hdisR_O x m hm),
      Finmap.lookup_union_right (fun m => hdisE_O x m hm), Finmap.lookup_union_left hm, rd]
  obtain ⟨uRow, huRd, _, _, _, _, hu6, _, hu8, _, _⟩ := hnU.hdr
  obtain ⟨sibRow, hsibRd, _, _, _, hsib5, _, _, hsib8, _, _⟩ := hnSib.hdr
  -- Step 1: allocate `pNew` (`nR 0`)
  let pNew := s.heap.keys.sup Nat.succ
  have hpFresh : pNew ∉ s.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  let s1 : Store (NavRegs S) 12 := ⟨Function.update s.reg (nR S 0) (.ptr pNew), s.heap.insert pNew (fun _ => .nil)⟩
  have step1 : (Barrier.allocReg (nR S 0)).Runs s s1 1 (s.size + 1) := Barrier.allocReg_runs s (nR S 0)
  have hs1Sz : s1.size = s.size + 1 := by
    show (s.heap.insert pNew _).keys.card = s.heap.keys.card + 1
    rw [rows_keys_insert, Finset.card_insert_of_notMem hpFresh]
  have hpNotR : pNew ∉ restStkRows := fun m => hpFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr m))
  have hpNotE : pNew ∉ evRows := fun m => hpFresh (by rw [hheap, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finmap.mem_keys.mpr m)))
  have hpNotO : pNew ∉ owned := fun m => hpFresh (by rw [hheap, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finmap.mem_keys.mpr m))))
  have hpNotF : pNew ∉ frame := fun m => hpFresh (by rw [hheap, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finmap.mem_keys.mpr m))))
  have hneNew : ∀ x, x ∈ owned → x ≠ pNew := fun x hx eq => hpNotO (eq ▸ hx)
  have hOInIns : ∀ r0 x r, owned.lookup x = some r → (s.heap.insert pNew r0).lookup x = some r := fun r0 x r rd =>
    (Finmap.lookup_insert_of_ne _ (hneNew x (Finmap.mem_of_lookup_eq_some rd))).trans (hOInS x r rd)
  -- Step 2: write fields `0, 1` of `pNew`
  let row2 : Fin 12 → Word :=
    Function.update (Function.update (fun _ => .nil) 0 (.ptr (c.nodes.address (.head u)))) 1 (.ptr (c.nodes.address (.head sib)))
  let s2 : Store (NavRegs S) 12 := ⟨Function.update s1.reg (nR S 1) (.ptr (c.nodes.address (.head sib))), s.heap.insert pNew row2⟩
  have hev2 : (ops [.read (nR S 15) 8 (nR S 1),
           .write (nR S 0) 0 (nR S 1),
           .read (nR S 6) 8 (nR S 1),
           .write (nR S 0) 1 (nR S 1)] : Script (NavRegs S) 12).exec s1 = some s2 := by
    simp [ops, Script.exec, Atom.exec, Store.put, s1, s2, nR_eq_iff, r15, r6,
      hOInIns _ _ _ huRd, hu8, hOInIns _ _ _ hsibRd, hsib8, row2]
  have step2 := ((ops _).sound (nR S 17) hev2).1
  have hs2Sz : s2.size = s.size + 1 := by
    show (s.heap.insert pNew row2).keys.card = s.heap.keys.card + 1
    rw [rows_keys_insert, Finset.card_insert_of_notMem hpFresh]
  -- Step 3: write field `2` of `pNew` depending on `up` (`.top` vs `.step`)
  let parWord : Word := if pathIsTop up then .nil else .ptr (c.nodes.address (.head (up.parentOf rootPar)))
  let row3 : Fin 12 → Word := Function.update row2 2 parWord
  have hstep3 : ∃ (s3 : Store (NavRegs S) 12) (w3 : ℕ),
      (Routine.branch (.equal (nR S 11) (nR S 19))
        ((ops [.write (nR S 0) 2 (nR S 19)] : Script (NavRegs S) 12).code (nR S 17))
        ((ops [.read (nR S 11) 0 (nR S 1),
               .read (nR S 1) 8 (nR S 1),
               .write (nR S 0) 2 (nR S 1)] : Script (NavRegs S) 12).code (nR S 17))).Runs s2 s3 w3 s2.size ∧
      w3 ≤ 7 ∧ s3.heap = s.heap.insert pNew row3 ∧
      s3.reg (nR S 0) = .ptr pNew ∧
      (∀ k : Fin 20, k ≠ 0 → k ≠ 1 → s3.reg (nR S k) = s.reg (nR S k)) := by
    generalize hw11 : s.reg (nR S 11) = w11 at hastk
    cases hastk with
    | top =>
      have hr11 : s.reg (nR S 11) = .nil := hw11
      have hbr : (Comparison.equal (nR S 11) (nR S 19)).target s2 = some true := by
        simp [Comparison.target, s2, s1, nR_eq_iff, hr11, r19]
      let s3 : Store (NavRegs S) 12 := ⟨s2.reg, s.heap.insert pNew row3⟩
      have hev3 : (ops [.write (nR S 0) 2 (nR S 19)] : Script (NavRegs S) 12).exec s2 = some s3 := by
        have hpar : parWord = .nil := rfl
        simp [ops, Script.exec, Atom.exec, s2, s1, s3, nR_eq_iff, r19, row3, hpar]
      have run3 := ((ops _).sound (nR S 17) hev3).1
      have hc3 : (ops [.write (nR S 0) 2 (nR S 19)] : Script (NavRegs S) 12).cost ≤ 2 := by simp [ops, Script.cost]
      refine ⟨s3, _, (Routine.branch_runs hbr run3).mono le_rfl (by omega), by omega, rfl,
        by simp [s3, s2, s1, nR_eq_iff], fun k h0 h1 => by simp [s3, s2, s1, nR_eq_iff, h0, h1]⟩
    | @step _ _ _ _ uPar stPar focusPar hcurPar hclosePar upPar sfPar _ _ sfRow pgStkR restR _ _ _ hsfRow _ _ _ _ _ _ _ =>
      obtain ⟨hnPar, _, _, _, _, _, _, _, _⟩ := hanc
      obtain ⟨parRow, hparRd, _, _, _, _, _, _, hpar8, _, _⟩ := hnPar.hdr
      have hsfLk : (Finmap.singleton sfPar sfRow ∪ (pgStkR ∪ restR)).lookup sfPar = some sfRow := by
        rw [Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)), Finmap.lookup_singleton_eq]
      have hsfNeP : sfPar ≠ pNew := fun eq => hpNotR (eq ▸ Finmap.mem_of_lookup_eq_some hsfLk)
      have hsfInS2 : (s.heap.insert pNew row2).lookup sfPar = some sfRow := by
        rw [Finmap.lookup_insert_of_ne _ hsfNeP, hheap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hsfLk), hsfLk]
      have hr11 : s.reg (nR S 11) = .ptr sfPar := hw11
      have hbr : (Comparison.equal (nR S 11) (nR S 19)).target s2 = some false := by
        simp [Comparison.target, s2, s1, nR_eq_iff, hr11, r19]
      let s3 : Store (NavRegs S) 12 := ⟨Function.update s2.reg (nR S 1) (.ptr (c.nodes.address (.head uPar))), s.heap.insert pNew row3⟩
      have hev3 : (ops [.read (nR S 11) 0 (nR S 1),
             .read (nR S 1) 8 (nR S 1),
             .write (nR S 0) 2 (nR S 1)] : Script (NavRegs S) 12).exec s2 = some s3 := by
        have hpar : parWord = .ptr (c.nodes.address (.head uPar)) := rfl
        simp [ops, Script.exec, Atom.exec, Store.put, s2, s1, s3, nR_eq_iff, hr11, hsfInS2, hsfRow.1,
          hOInIns _ _ _ hparRd, hpar8, row3, hpar]
      have run3 := ((ops _).sound (nR S 17) hev3).1
      have hc3 : (ops [.read (nR S 11) 0 (nR S 1),
             .read (nR S 1) 8 (nR S 1),
             .write (nR S 0) 2 (nR S 1)] : Script (NavRegs S) 12).cost ≤ 6 := by simp [ops, Script.cost]
      refine ⟨s3, _, (Routine.branch_runs hbr run3).mono le_rfl (by omega), by omega, rfl,
        by simp [s3, s2, s1, nR_eq_iff], fun k h0 h1 => by simp [s3, s2, s1, nR_eq_iff, h0, h1]⟩
  obtain ⟨s3, w3, step3, hw3, hs3h, hs3_0, hs3Keep⟩ := hstep3
  have hs3Sz : s3.size = s.size + 1 := by
    show s3.heap.keys.card = s.heap.keys.card + 1
    rw [hs3h, rows_keys_insert, Finset.card_insert_of_notMem hpFresh]
  -- Step 4: write fields `3, 4, 5` of `pNew`
  let rowNew : Fin 12 → Word :=
    Function.update (Function.update (Function.update row3 3 .nil) 4 (.ptr (hiExt u))) 5 (.ptr (loExt sib))
  let s4 : Store (NavRegs S) 12 := ⟨Function.update s3.reg (nR S 1) (.ptr (loExt sib)), s.heap.insert pNew rowNew⟩
  have hev4 : (ops [.write (nR S 0) 3 (nR S 19),
           .read (nR S 15) 6 (nR S 1),
           .write (nR S 0) 4 (nR S 1),
           .read (nR S 6) 5 (nR S 1),
           .write (nR S 0) 5 (nR S 1)] : Script (NavRegs S) 12).exec s3 = some s4 := by
    simp [ops, Script.exec, Atom.exec, Store.put, hs3h, hs3_0,
      hs3Keep 19 (by decide) (by decide), r19, hs3Keep 15 (by decide) (by decide), r15,
      hs3Keep 6 (by decide) (by decide), r6, nR_eq_iff, hOInIns _ _ _ huRd, hu6,
      hOInIns _ _ _ hsibRd, hsib5, s4, rowNew]
  have step4 := ((ops _).sound (nR S 17) hev4).1
  have hs4Sz : s4.size = s.size + 1 := by
    show (s.heap.insert pNew rowNew).keys.card = s.heap.keys.card + 1
    rw [rows_keys_insert, Finset.card_insert_of_notMem hpFresh]
  have hs4Keep : ∀ k : Fin 20, k ≠ 0 → k ≠ 1 → s4.reg (nR S k) = s.reg (nR S k) := fun k h0 h1 => by
    simp only [s4, Function.update_of_ne (nR_ne h1)]; exact hs3Keep k h0 h1
  have hs4_0 : s4.reg (nR S 0) = .ptr pNew := by
    simp only [s4, Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 1))]; exact hs3_0
  have hrN0 : rowNew 0 = .ptr (c.nodes.address (.head evNew.old)) := by simp [rowNew, row3, row2, hevOld]
  have hrN1 : rowNew 1 = .ptr (c.nodes.address (.head evNew.sibling)) := by simp [rowNew, row3, row2, hevSib]
  have hrN2 : rowNew 2 = (if pathIsTop up then .nil else .ptr (c.nodes.address (.head evNew.parent))) := by
    simp [rowNew, row3, parWord, hevPar]
  have hrN3 : rowNew 3 = .nil := by simp [rowNew]
  have hrN4 : rowNew 4 = .ptr (hiExt evNew.old) := by simp [rowNew, hevOld]
  have hrN5 : rowNew 5 = .ptr (loExt evNew.sibling) := by simp [rowNew, hevSib]
  have hcost2 : (ops [.read (nR S 15) 8 (nR S 1),
           .write (nR S 0) 0 (nR S 1),
           .read (nR S 6) 8 (nR S 1),
           .write (nR S 0) 1 (nR S 1)] : Script (NavRegs S) 12).cost ≤ 8 := by simp [ops, Script.cost]
  have hcost4 : (ops [.write (nR S 0) 3 (nR S 19),
           .read (nR S 15) 6 (nR S 1),
           .write (nR S 0) 4 (nR S 1),
           .read (nR S 6) 5 (nR S 1),
           .write (nR S 0) 5 (nR S 1)] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  -- Step 5: append `pNew` to `(nR 16 = hdW, nR 14 = tlW)`
  rcases hevQ with ⟨rfl, rfl, hhd, htl, _⟩ | ⟨evsInit, evLast, addrsInit, pLast, rowLast, rfl, rfl,
      htl, hrdLast, l0, l1, l2, l3, l4, l5, hnotLast, hch⟩
  · -- Empty queue: `nR 14 = .nil`
    have hbr : (Comparison.equal (nR S 14) (nR S 19)).target s4 = some true := by
      simp [Comparison.target, hs4Keep 14 (by decide) (by decide), hs4Keep 19 (by decide) (by decide), htl, r19]
    let t : Store (NavRegs S) 12 := (s4.put (nR S 16) (.ptr pNew)).put (nR S 14) (.ptr pNew)
    have hev5 : (ops [.assignment (.copy (nR S 0) (nR S 16)),
           .assignment (.copy (nR S 0) (nR S 14))] : Script (NavRegs S) 12).exec s4 = some t := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs4_0, nR_eq_iff, t]
    have step5 := ((ops _).sound (nR S 17) hev5).1
    have hcost5 : (ops [.assignment (.copy (nR S 0) (nR S 16)),
           .assignment (.copy (nR S 0) (nR S 14))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
    have hfull : (enqueueEvent S).Runs s t _ _ :=
      Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2
      (Routine.seq_runs (nR S 17) step3
      (Routine.seq_runs (nR S 17) step4 (Routine.branch_runs hbr step5))))
    let evRows' : Rows 12 := evRows.insert pNew rowNew
    have hdisR_E' : restStkRows.Disjoint evRows' := fun x h1 h2 =>
      (Finmap.mem_insert.mp h2).elim (fun eq => hpNotR (eq ▸ h1)) (hdisR_E x h1)
    have hdisE'_O : evRows'.Disjoint owned := fun x h1 h2 =>
      (Finmap.mem_insert.mp h1).elim (fun eq => hpNotO (eq ▸ h2)) (hdisE_O x · h2)
    have hdisE'_F : evRows'.Disjoint frame := fun x h1 h2 =>
      (Finmap.mem_insert.mp h1).elim (fun eq => hpNotF (eq ▸ h2)) (hdisE_F x · h2)
    have htHeap : t.heap = restStkRows ∪ (evRows' ∪ (owned ∪ frame)) := by
      change s.heap.insert pNew rowNew = _
      rw [hheap]
      apply Finmap.ext_lookup; intro x
      by_cases hxp : x = pNew
      · subst hxp
        rw [Finmap.lookup_insert, Finmap.lookup_union_right hpNotR,
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ hxp]
        by_cases hr : x ∈ restStkRows
        · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
        · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
          by_cases he : x ∈ evRows
          · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr he)),
              Finmap.lookup_insert_of_ne _ hxp]
          · have hne' : x ∉ evRows' := fun m => (Finmap.mem_insert.mp m).elim hxp he
            rw [Finmap.lookup_union_right he, Finmap.lookup_union_right hne']
    have hevKeys' : evRows'.keys = ([pNew] : List ℕ).toFinset := by
      rw [rows_keys_insert, hevKeys]; simp
    have hq' : EventQueue c loExt hiExt evRows' (pathIsTop up) (t.reg (nR S 16)) (t.reg (nR S 14)) [evNew] [pNew] := by
      have ht16 : t.reg (nR S 16) = .ptr pNew := by simp [t, Store.put, nR_eq_iff]
      have ht14 : t.reg (nR S 14) = .ptr pNew := by simp [t, Store.put]
      rw [ht16, ht14]
      exact EventQueue.snoc_empty (.inl ⟨rfl, rfl, rfl, rfl, rfl⟩) hrN0 hrN1 hrN2 hrN3 hrN4 hrN5
    refine ⟨t, evRows', pNew, _,
      hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩),
      by omega, htHeap, hdisR_E', hdisE'_O, hdisE'_F, by simpa using hevKeys', by simp, by simpa using hq', fun k hk => ?_⟩
    have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 14 ∧ k ≠ 16 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [t, Store.put, nR_eq_iff, hne.2.2.1, hne.2.2.2, hs4Keep k hne.1 hne.2.1]
  · -- Nonempty queue: `nR 14 = .ptr pLast`
    have hbr : (Comparison.equal (nR S 14) (nR S 19)).target s4 = some false := by
      simp [Comparison.target, hs4Keep 14 (by decide) (by decide), hs4Keep 19 (by decide) (by decide), htl, r19]
    have hpLastInE : pLast ∈ evRows := Finmap.mem_of_lookup_eq_some hrdLast
    have hpLastNeNew : pLast ≠ pNew := fun eq => hpNotE (eq ▸ hpLastInE)
    have hpLastInS4 : (s.heap.insert pNew rowNew).lookup pLast = some rowLast := by
      rw [Finmap.lookup_insert_of_ne _ hpLastNeNew, hheap,
        Finmap.lookup_union_right (fun m => hdisR_E pLast m hpLastInE),
        Finmap.lookup_union_left hpLastInE, hrdLast]
    let evRows' : Rows 12 := (evRows.insert pNew rowNew).insert pLast (Function.update rowLast 3 (.ptr pNew))
    let t : Store (NavRegs S) 12 :=
      ⟨Function.update s4.reg (nR S 14) (.ptr pNew),
       (s.heap.insert pNew rowNew).insert pLast (Function.update rowLast 3 (.ptr pNew))⟩
    have hev5 : (ops [.write (nR S 14) 3 (nR S 0),
           .assignment (.copy (nR S 0) (nR S 14))] : Script (NavRegs S) 12).exec s4 = some t := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, s4, t,
        hs3Keep 14 (by decide) (by decide), htl, nR_eq_iff, hs3_0, hpLastInS4]
    have step5 := ((ops _).sound (nR S 17) hev5).1
    have hcost5 : (ops [.write (nR S 14) 3 (nR S 0),
           .assignment (.copy (nR S 0) (nR S 14))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
    have hfull : (enqueueEvent S).Runs s t _ _ :=
      Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2
      (Routine.seq_runs (nR S 17) step3
      (Routine.seq_runs (nR S 17) step4 (Routine.branch_runs hbr step5))))
    have hdisR_E' : restStkRows.Disjoint evRows' := fun x h1 h2 => by
      rcases Finmap.mem_insert.mp h2 with rfl | h2'
      · exact hdisR_E x h1 hpLastInE
      · exact (Finmap.mem_insert.mp h2').elim (fun eq => hpNotR (eq ▸ h1)) (hdisR_E x h1)
    have hdisE'_O : evRows'.Disjoint owned := fun x h1 h2 => by
      rcases Finmap.mem_insert.mp h1 with rfl | h1'
      · exact hdisE_O x hpLastInE h2
      · exact (Finmap.mem_insert.mp h1').elim (fun eq => hpNotO (eq ▸ h2)) (hdisE_O x · h2)
    have hdisE'_F : evRows'.Disjoint frame := fun x h1 h2 => by
      rcases Finmap.mem_insert.mp h1 with rfl | h1'
      · exact hdisE_F x hpLastInE h2
      · exact (Finmap.mem_insert.mp h1').elim (fun eq => hpNotF (eq ▸ h2)) (hdisE_F x · h2)
    have htHeap : t.heap = restStkRows ∪ (evRows' ∪ (owned ∪ frame)) := by
      change (s.heap.insert pNew rowNew).insert pLast (Function.update rowLast 3 (.ptr pNew)) = _
      rw [hheap]
      apply Finmap.ext_lookup; intro x
      by_cases hxl : x = pLast
      · subst x
        rw [Finmap.lookup_insert, Finmap.lookup_union_right (fun m => hdisR_E pLast m hpLastInE),
          Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl)), Finmap.lookup_insert]
      · rw [Finmap.lookup_insert_of_ne _ hxl]
        by_cases hxp : x = pNew
        · subst hxp
          rw [Finmap.lookup_insert, Finmap.lookup_union_right hpNotR,
            Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inl rfl)))),
            Finmap.lookup_insert_of_ne _ hxl, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ hxp]
          by_cases hr : x ∈ restStkRows
          · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
          · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
            by_cases he : x ∈ evRows
            · rw [Finmap.lookup_union_left he,
                Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inr (Finmap.mem_insert.mpr (.inr he)))),
                Finmap.lookup_insert_of_ne _ hxl, Finmap.lookup_insert_of_ne _ hxp]
            · have hne' : x ∉ evRows' := fun m => (Finmap.mem_insert.mp m).elim hxl (fun m' => (Finmap.mem_insert.mp m').elim hxp he)
              rw [Finmap.lookup_union_right he, Finmap.lookup_union_right hne']
    have hevKeys' : evRows'.keys = ((addrsInit ++ [pLast]) ++ [pNew]).toFinset := by
      rw [rows_keys_insert, rows_keys_insert, hevKeys]
      have hpLIn : pLast ∈ (addrsInit ++ [pLast]).toFinset := by simp
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem hpLIn)]
      ext x; simp [or_comm, or_assoc]
    have hpNotAddrs : pNew ∉ addrsInit ++ [pLast] := fun hm => hpNotE (Finmap.mem_keys.mp (hevKeys ▸ List.mem_toFinset.mpr hm))
    have hevNd' : ((addrsInit ++ [pLast]) ++ [pNew]).Nodup :=
      List.nodup_append.mpr ⟨hevNd, List.nodup_singleton pNew, fun a ha b hb eq => by
        simp only [List.mem_singleton] at hb; subst hb; exact hpNotAddrs (eq ▸ ha)⟩
    have hq' : EventQueue c loExt hiExt evRows' (pathIsTop up) (t.reg (nR S 16)) (t.reg (nR S 14))
        ((evsInit ++ [evLast]) ++ [evNew]) ((addrsInit ++ [pLast]) ++ [pNew]) := by
      have ht16 : t.reg (nR S 16) = s.reg (nR S 16) := by
        simp [t, nR_eq_iff, hs4Keep 16 (by decide) (by decide)]
      have ht14 : t.reg (nR S 14) = .ptr pNew := by simp [t]
      rw [ht16, ht14]
      exact EventQueue.snoc_nonempty (.inr ⟨evsInit, evLast, addrsInit, pLast, rowLast, rfl, rfl,
        rfl, hrdLast, l0, l1, l2, l3, l4, l5, hnotLast, hch⟩)
        hrdLast (fun hm => hpNotE (Finmap.mem_keys.mp hm)) hrN0 hrN1 hrN2 hrN3 hrN4 hrN5 hevKeys
    refine ⟨t, evRows', pNew, _,
      hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩),
      by omega, htHeap, hdisR_E', hdisE'_O, hdisE'_F, hevKeys', hevNd', hq', fun k hk => ?_⟩
    have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 14 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [t, nR_eq_iff, hne.2.2, hs4Keep k hne.1 hne.2.1]

end EnqueueEvent

/-! ### 3. `putAscendTwoNoSplit S`: Two-Child Repair Without Split (`st.arity < 2 * g`) -/

section PutAscendTwoNoSplit
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Post-`repairTwo12` branch when `st.arity < 2 * g` (`embRep (pR 1) = .nil`).
Updates `rU[0,4,7]`, overwrites `loExt u, hiExt u`, and sets `nR 12 := nR 15`, `nR 13 := .nil`. -/
def putAscendTwoNoSplit (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (embRep S (pR 0)) (nR S 0)),
           .assignment (.copy (embRep S (pR 2)) (nR S 1)),
           .read (nR S 15) 7 (nR S 2),
           .assignment (.constant 1 (nR S 3)),
           .assignment (.arithmetic .add (nR S 2) (nR S 3) (nR S 2))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (updateUHeaderAndExt S)
    ((ops [.assignment (.copy (nR S 15) (nR S 12)),
           .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).code (nR S 17)))

private theorem putAscendTwoNoSplit_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned pg1 restStkRows
      evRows frame resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {rootPar h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)} {focus : RecordKeys.Page.Focus (RecordKeys.Tree h)}
    {hcur : focus.entry.data = cur} {hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir}
    {up : AscentPath (h + 1) (u, st) hRoot tRoot}
    {a bChild : RecordKeys.Tree h} {evs : List RecordKeys.Event} {fresh : ℕ} {extents : ℕ → RecordKeys.Site}
    {r1 : ℕ} {ar1W : Word} {a1 : List ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = pg1 ∪ (restStkRows ∪ (evRows ∪ (dropKeys owned (pgSlot u).rows.keys ∪ frame))))
    (hdisP1_R : pg1.Disjoint restStkRows) (hdisP1_E : pg1.Disjoint evRows)
    (hdisP1_Rest : pg1.Disjoint (dropKeys owned (pgSlot u).rows.keys)) (hdisP1_F : pg1.Disjoint frame)
    (hdisR_O : restStkRows.Disjoint owned) (hdisE_O : evRows.Disjoint owned) (hdisOF : owned.Disjoint frame)
    (hm : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (.step u st focus hcur hclose up) ⟨.two a bChild, evs, fresh⟩ extents)
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (hevsOk : EventsOk liveNodes (growthNodes h (.two a bChild)) rootPar false loExt hiExt tag tickets owned evs.reverse)
    (hpg1At : PageAt12 (fun ch => addr (nodeId h ch)) tickets pg1
      (RecordKeys.Page.build (RecordKeys.entry h a)
        (RecordKeys.Page.collect (RecordKeys.Page.close focus.path
          (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret []).ret).ret
      r1 ar1W a1)
    (re0 : s.reg (embRep S (pR 0)) = .ptr r1)
    (re2 : s.reg (embRep S (pR 2)) = ar1W)
    (r15 : s.reg (nR S 15) = .ptr (addr u)) :
    let q := (RecordKeys.Page.close focus.path
      (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret
    let st1 : RecordKeys.Store (RecordKeys.Tree h) :=
      ⟨st.arity + 1, (RecordKeys.Page.build (RecordKeys.entry h a) (RecordKeys.Page.collect q []).ret).ret⟩
    let b' : RecordKeys.Batch (h + 1) := RecordKeys.attach u (up.parentOf rootPar) ⟨.two a bChild, evs, fresh⟩ (.one st1)
    let ws1 := RecordKeys.writeRoots (h + 1) b'.result []
    ∃ (t : Store (NavRegs S) 12) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12) (work : ℕ),
      (putAscendTwoNoSplit S).Runs s t work s.size ∧
      work ≤ 80 ∧
      t.heap = restStkRows ∪ (evRows ∪ (owned' ∪ frame)) ∧
      restStkRows.Disjoint owned' ∧ evRows.Disjoint owned' ∧ owned'.Disjoint frame ∧
      MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
        up b' (RecordKeys.publish extents ws1) ∧
      PagesIsolated addr pgSlot' owned' resSet slot liveNodes ∧
      EventsOk liveNodes (growthNodes (h + 1) b'.result) rootPar false loExt hiExt tag tickets owned' b'.events.reverse ∧
      (∀ v ∈ up.outsideNodes, pgSlot' v = pgSlot v) ∧
      nonFleet owned' resSet slot = nonFleet owned resSet slot + 8 ∧
      t.reg (nR S 12) = .ptr (addr u) ∧ t.reg (nR S 13) = .nil ∧
      (∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
        t.reg (nR S k) = s.reg (nR S k)) := by
  intro q st1 b' ws1
  obtain ⟨hlnkA, hvalA, htA, hlnkB, hvalB, htB⟩ := hm.growthOk
  obtain ⟨hnU, harU, hextU, hlnkU, hvalU, hpgAtU, hpgSubU, hsibsU, hancUp⟩ := hm.ancOk
  have huOut : u ∈ (AscentPath.step u st focus hcur hclose up).outsideNodes := List.mem_cons_self
  have huLive : u ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr huOut))
  let pgU := (pgSlot u).rows
  let ownedRest := dropKeys owned pgU.keys
  let extFrame := restStkRows ∪ (evRows ∪ frame)
  have hrestSubOwn : ∀ x, x ∈ ownedRest → x ∈ owned := fun x hx =>
    Finmap.mem_keys.mp (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr hx)).1
  have hdisRestEF : ownedRest.Disjoint extFrame :=
    rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisR_O x h2 (hrestSubOwn x h1),
      rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisE_O x h2 (hrestSubOwn x h1),
        fun x h1 h2 => hdisOF x (hrestSubOwn x h1) h2⟩⟩
  have hdisP1EF : pg1.Disjoint extFrame :=
    rows_disj_union_right.mpr ⟨hdisP1_R, rows_disj_union_right.mpr ⟨hdisP1_E, hdisP1_F⟩⟩
  have hsHeapEq : s.heap = (pg1 ∪ ownedRest) ∪ extFrame := by
    rw [hheap]
    apply Finmap.ext_lookup; intro x
    by_cases h1 : x ∈ pg1
    · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases hro : x ∈ ownedRest
      · have hnr : x ∉ restStkRows := fun m => hdisR_O x m (hrestSubOwn x hro)
        have hne : x ∉ evRows := fun m => hdisE_O x m (hrestSubOwn x hro)
        rw [Finmap.lookup_union_right hnr, Finmap.lookup_union_right hne, Finmap.lookup_union_left hro,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hro)), Finmap.lookup_union_right h1]
      · have hno : x ∉ pg1 ∪ ownedRest := fun m => (Finmap.mem_union.mp m).elim h1 hro
        rw [Finmap.lookup_union_right hno]
        by_cases hr : x ∈ restStkRows
        · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
        · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
          by_cases he : x ∈ evRows
          · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
          · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he, Finmap.lookup_union_right hro]
  -- Combinatorics of `q` and `st1.dir`
  have hcollEq : (RecordKeys.Page.collect q []).ret = pageItems q := by simpa using collect_eq_pageItems q []
  have hqPermItems : (pageItems q).Perm
      (focus.path.flatMap frameItems ++ [RecordKeys.entry h a, RecordKeys.entry h bChild]) := by
    simpa [q, RecordKeys.Page.link, pageItems] using
      pageItems_close_perm focus.path (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
  have hqLen : (pageItems q).length = st.arity + 1 := by
    obtain ⟨pre, post, h1, h2⟩ :=
      pageItems_close focus.path (.tip focus.entry) (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
    rw [hclose] at h1
    have hl1 := congrArg List.length h1
    have hl2 := congrArg List.length h2
    simp only [pageItems, RecordKeys.Page.link, List.length_append, List.length_cons, List.length_nil] at hl1 hl2
    dsimp only [q, RecordKeys.Page.link]; omega
  have hqNe : (pageItems q) ≠ [] := by intro h0; rw [h0] at hqLen; simp at hqLen
  have hst1Items : pageItems st1.dir = pageItems q := by
    dsimp only [st1]; rw [hcollEq]; exact pageItems_build _ _ hqNe
  have har1 : st1.arity = (pageItems st1.dir).length := by rw [hst1Items, hqLen]
  have hchLive : ∀ e0 ∈ pageItems st1.dir, nodeId h e0.data ∈ liveNodes := fun e0 he0 => by
    rw [hst1Items] at he0
    have hpm := hqPermItems.mem_iff.mp he0
    rw [← List.mem_toFinset, hm.liveEq, Finset.mem_union]
    rcases List.mem_append.mp hpm with hSib | hAB
    · left; obtain ⟨fr, hfr, heFr⟩ := List.mem_flatMap.mp hSib
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨fr, hfr, List.mem_flatMap.mpr ⟨e0, heFr, nodeId_mem_treeNodes h e0.data⟩⟩)))
    · right; simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
      rcases hAB with rfl | rfl
      · rw [entry_data_eq]; exact List.mem_toFinset.mpr (List.mem_append_left _ (nodeId_mem_treeNodes h a))
      · rw [entry_data_eq]; exact List.mem_toFinset.mpr (List.mem_append_right _ (nodeId_mem_treeNodes h bChild))
  -- Step 1: load `nR 0 = .ptr r1`, `nR 1 = ar1W`, `nR 2 = .scalar (st.arity + 1)`
  obtain ⟨rUrow, hrURd, _, _, _, _, _, hrU7, _, _, _⟩ := hnU.hdr
  obtain ⟨_, _, _, hrestNode3, _, _, _, _⟩ := hm.inv.split_nodePage huLive hpgSubU
  have hrUInRest : addr u ∈ ownedRest := Finmap.mem_of_lookup_eq_some ((hrestNode3 u huLive).1.trans hrURd)
  have hrURdS : s.heap.lookup (addr u) = some rUrow := by
    have hnotP1 : addr u ∉ pg1 := fun m => hdisP1_Rest _ m hrUInRest
    rw [hsHeapEq, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hrUInRest)),
      Finmap.lookup_union_right hnotP1, (hrestNode3 u huLive).1, hrURd]
  let s1 := ((((s.put (nR S 0) (.ptr r1)).put (nR S 1) ar1W).put (nR S 2) (.scalar (st.arity : ℝ))).put
    (nR S 3) (.scalar 1)).put (nR S 2) (.scalar ((st.arity + 1 : ℕ) : ℝ))
  have hev1 : (ops [.assignment (.copy (embRep S (pR 0)) (nR S 0)),
           .assignment (.copy (embRep S (pR 2)) (nR S 1)),
           .read (nR S 15) 7 (nR S 2),
           .assignment (.constant 1 (nR S 3)),
           .assignment (.arithmetic .add (nR S 2) (nR S 3) (nR S 2))] : Script (NavRegs S) 12).exec s = some s1 := by
    have hneE : embRep S (pR 2) ≠ nR S 0 := (nR_ne_embRep S 0 (pR 2)).symm
    simp only [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put]
    simp [re0, re2, r15, hrURdS, hrU7, nR_eq_iff, hneE]
    cases s; simp only [s1, Store.put, PointerMachine.Store.mk.injEq, and_true]; funext k
    by_cases hk2 : k = nR S 2; · subst hk2; simp
    by_cases hk3 : k = nR S 3; · subst hk3; simp [nR_eq_iff]
    by_cases hk1 : k = nR S 1; · subst hk1; simp [nR_eq_iff]
    by_cases hk0 : k = nR S 0; · subst hk0; simp [nR_eq_iff]
    simp [hk2, hk3, hk1, hk0]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Keep : ∀ k : Fin 20, 4 ≤ k.val → s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have h0 : k ≠ 0 := fun e => by subst e; omega
    have h1 : k ≠ 1 := fun e => by subst e; omega
    have h2 : k ≠ 2 := fun e => by subst e; omega
    have h3 : k ≠ 3 := fun e => by subst e; omega
    simp [s1, Store.put, nR_eq_iff, h0, h1, h2, h3]
  -- Step 2: `updateUHeaderAndExt S`
  obtain ⟨s2, owned', w2, step2, hw2, hs2h, hdisO'_EF, hs2Sz, _, hst', hiso', hnfEq,
      hnodeU', hpg1Sub, hownUnchanged, hs2Keep⟩ :=
    updateUHeaderAndExt_runs S (arity1 := st.arity + 1) (p1 := st1.dir) (stOld := st) s1
      hm.inv hiso huLive hnU hpgSubU hsHeapEq hdisP1_Rest hdisP1EF hdisRestEF hpg1At hchLive
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put])
      ((hs1Keep 15 (by decide)).trans r15)
  -- Step 3: `nR 12 := nR 15`, `nR 13 := .nil`
  have hs2_15 : s2.reg (nR S 15) = .ptr (addr u) :=
    (hs2Keep 15 (.inr ⟨by decide, by decide⟩)).trans ((hs1Keep 15 (by decide)).trans r15)
  let t := (s2.put (nR S 12) (.ptr (addr u))).put (nR S 13) .nil
  have hev3 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
        .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).exec s2 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_15, t]
  have step3 := ((ops _).sound (nR S 17) hev3).1
  have hfull := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) step2 step3)
  -- NonFleet exact increase `+ 8`
  have hnf' : nonFleet owned' resSet slot = nonFleet owned resSet slot + 8 := by
    have hcOld := pageAt12_card_eq hpgAtU
    have hcNew := pageAt12_card_eq hpg1At
    change pg1.keys.card + 5 = 8 * (pageItems st1.dir).length at hcNew
    rw [← harU] at hcOld; rw [← har1] at hcNew; dsimp only [st1] at hcNew
    omega
  -- MidNavRep & EventsOk
  let newSlot : PageSlot := ⟨pg1, r1, ar1W, a1⟩
  let pgSlot' := Function.update pgSlot u newSlot
  let extents' := RecordKeys.publish extents ws1
  have hb'Eq : b' = ⟨.one (u, st1), evs, fresh⟩ := rfl
  have hpubEq : extents' = Function.update extents u (RecordKeys.self (h + 1) (u, st1)) := rfl
  have houtNd := List.nodup_cons.mp hm.outsideNd
  have huNotSibsUp : u ∉ focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++ up.outsideNodes :=
    houtNd.1
  have hndSibsUp := List.nodup_append.mp houtNd.2
  have hneU_up : ∀ v ∈ up.outsideNodes, v ≠ u := fun v hv eq => huNotSibsUp (List.mem_append_right _ (eq ▸ hv))
  have hneU_sib : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ∀ v ∈ treeNodes h ch.data, v ≠ u := fun f hf ch hch v hv eq =>
    huNotSibsUp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, eq ▸ hv⟩⟩))
  have hneU_g : ∀ v ∈ growthNodes h (.two a bChild), v ≠ u := fun v hv eq =>
    Finset.disjoint_left.mp hm.liveDisj (List.mem_toFinset.mpr huOut) (List.mem_toFinset.mpr (eq ▸ hv))
  have hlive_up : ∀ v ∈ up.outsideNodes, v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hv))))
  have hlive_sib : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ∀ v ∈ treeNodes h ch.data, v ∈ liveNodes := fun f hf ch hch v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, hv⟩⟩)))))
  have hlive_g : ∀ v ∈ growthNodes h (.two a bChild), v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hv))
  have hfsVal := pageValidKeys_close_frames focus.path (.tip focus.entry) (hclose.symm ▸ hvalU)
  have hqVal : pageValidKeys tag q := by
    refine pageValidKeys_close focus.path _ ?_
      (fun f hf => by cases f with | left r => exact hfsVal _ hf | right l => exact hfsVal _ hf)
    exact pageValidKeys_link (treeValidKeys_entry hvalA) (treeValidKeys_entry hvalB)
  have htreeU' : TreeAt12 c addr loExt hiExt pgSlot' tickets owned' extents' (h + 1) (u, st1) := by
    refine ⟨by simpa [pgSlot', newSlot] using hnodeU', har1, by rw [hpubEq, Function.update_self],
      by simp only [pgSlot', Function.update_self, newSlot]; exact hpg1At,
      by intro i row rd; simp only [pgSlot', Function.update_self, newSlot] at rd; exact hpg1Sub i row rd,
      fun ch hch => ?_⟩
    rw [hst1Items] at hch
    rcases List.mem_append.mp (hqPermItems.mem_iff.mp hch) with hSib | hAB
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib
      obtain ⟨h1, h2, _, _, htCh⟩ := hsibsU f hf ch hchF
      exact ⟨h1, h2, treeAt12_congr_full htCh (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v hv => Function.update_of_ne (hneU_sib f hf ch hchF v hv) ..)
        (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_sib f hf ch hchF v hv) ..)
        (fun v hv => hownUnchanged v (hlive_sib f hf ch hchF v hv) (hneU_sib f hf ch hchF v hv))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
      rcases hAB with rfl | rfl
      · refine ⟨by cases h <;> rfl, by cases h <;> rfl, ?_⟩
        rw [entry_data_eq]
        exact treeAt12_congr_full htA (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun v hv => Function.update_of_ne (hneU_g v (List.mem_append_left _ hv)) ..)
          (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_g v (List.mem_append_left _ hv)) ..)
          (fun v hv => hownUnchanged v (hlive_g v (List.mem_append_left _ hv)) (hneU_g v (List.mem_append_left _ hv)))
      · refine ⟨by cases h <;> rfl, by cases h <;> rfl, ?_⟩
        rw [entry_data_eq]
        exact treeAt12_congr_full htB (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun v hv => Function.update_of_ne (hneU_g v (List.mem_append_right _ hv)) ..)
          (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_g v (List.mem_append_right _ hv)) ..)
          (fun v hv => hownUnchanged v (hlive_g v (List.mem_append_right _ hv)) (hneU_g v (List.mem_append_right _ hv)))
  have hlnkU' : treePageLinked (h + 1) (u, st1) := by
    refine ⟨pageLinked_build _ _, fun ch hch => ?_⟩
    rw [hst1Items] at hch
    rcases List.mem_append.mp (hqPermItems.mem_iff.mp hch) with hSib | hAB
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib; exact (hsibsU f hf ch hchF).2.2.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
      rcases hAB with rfl | rfl <;> rwa [entry_data_eq]
  have hvalU' : treeValidKeys tag (h + 1) (u, st1) := by
    refine ⟨?_, fun ch hch => ?_⟩
    · dsimp only [st1]; rw [hcollEq]
      exact pageValidKeys_build _ _ (treeValidKeys_entry hvalA) (fun e0 he0 => pageValidKeys_items hqVal e0 he0)
    · rw [hst1Items] at hch
      rcases List.mem_append.mp (hqPermItems.mem_iff.mp hch) with hSib | hAB
      · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib; exact (hsibsU f hf ch hchF).2.2.2.1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
        rcases hAB with rfl | rfl <;> rwa [entry_data_eq]
  have hancUp' : AscentNodesOk c addr loExt hiExt pgSlot' tag tickets owned' extents' up :=
    hancUp.mono (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun v hv => Function.update_of_ne (hneU_up v hv) ..)
      (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_up v hv) ..)
      (fun v hv => hownUnchanged v (hlive_up v hv) (hneU_up v hv))
  have hqPermNodes : (treeNodes (h + 1) (u, st1)).Perm
      (u :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++
        growthNodes h (.two a bChild))) := by
    have hpm : (pageItems st1.dir).Perm (focus.path.flatMap frameItems ++ [RecordKeys.entry h a, RecordKeys.entry h bChild]) :=
      hst1Items ▸ hqPermItems
    have hf := hpm.flatMap (f := fun c => treeNodes h c.data)
      (g := fun c => treeNodes h c.data) (fun _ _ => List.Perm.refl _)
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_assoc,
      entry_data_eq] at hf
    exact List.Perm.cons u hf
  have hgrowthNd' : (growthNodes (h + 1) b'.result).Nodup := by
    rw [hb'Eq]; dsimp only [growthNodes]; rw [hqPermNodes.nodup_iff]
    refine List.nodup_cons.mpr ⟨fun hm0 => ?_, List.nodup_append.mpr ⟨hndSibsUp.1, hm.growthNd, fun x hx1 y hy2 eq => ?_⟩⟩
    · rcases List.mem_append.mp hm0 with h1 | h2
      · exact huNotSibsUp (List.mem_append_left _ h1)
      · exact hneU_g u h2 rfl
    · exact Finset.disjoint_left.mp hm.liveDisj
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hx1)))
        (List.mem_toFinset.mpr (eq ▸ hy2))
  have hliveEq' : liveNodes.toFinset = up.outsideNodes.toFinset ∪ (growthNodes (h + 1) b'.result).toFinset := by
    rw [hm.liveEq, hb'Eq]; dsimp only [growthNodes]
    ext v; simp only [Finset.mem_union, List.mem_toFinset, hqPermNodes.mem_iff, AscentPath.outsideNodes]
    constructor
    · rintro (hO | hG)
      · rcases List.mem_cons.mp hO with rfl | hSU
        · exact .inr List.mem_cons_self
        · rcases List.mem_append.mp hSU with hS | hU
          · exact .inr (List.mem_cons_of_mem _ (List.mem_append_left _ hS))
          · exact .inl hU
      · exact .inr (List.mem_cons_of_mem _ (List.mem_append_right _ hG))
    · rintro (hU | hUG)
      · exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ hU))
      · rcases List.mem_cons.mp hUG with rfl | hSG
        · exact .inl List.mem_cons_self
        · rcases List.mem_append.mp hSG with hS | hG
          · exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ hS))
          · exact .inr hG
  have hliveDisj' : Disjoint up.outsideNodes.toFinset (growthNodes (h + 1) b'.result).toFinset := by
    rw [hb'Eq, Finset.disjoint_left]; intro v hv1 hv2
    dsimp only [growthNodes] at hv2
    have hvU := List.mem_toFinset.mp hv1
    have hvG := hqPermNodes.mem_iff.mp (List.mem_toFinset.mp hv2)
    rcases List.mem_cons.mp hvG with rfl | hSG
    · exact hneU_up v hvU rfl
    · rcases List.mem_append.mp hSG with hS | hG
      · exact hndSibsUp.2.2 v hS v hvU rfl
      · exact Finset.disjoint_left.mp hm.liveDisj
          (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hvU)))
          (List.mem_toFinset.mpr hG)
  have hmid' : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      up b' extents' :=
    ⟨hst', by rw [hb'Eq]; exact ⟨hlnkU', hvalU', htreeU'⟩, hancUp', hm.liveNd, hliveEq', hliveDisj',
      hgrowthNd', hndSibsUp.2.1, hm.liveFresh, hm.rootParLt⟩
  have hevsOk' : EventsOk liveNodes (growthNodes (h + 1) b'.result) rootPar false loExt hiExt tag tickets owned' b'.events.reverse :=
    hevsOk.mono (fun _ h => h)
      (fun v hv => by rw [hb'Eq]; dsimp only [growthNodes]; exact hqPermNodes.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun v hv => (hownUnchanged v (hlive_g v hv) (hneU_g v hv)).2.2.1)
      (fun v hv => (hownUnchanged v (hlive_g v hv) (hneU_g v hv)).2.1)
  have hdisR_O' : restStkRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp hdisO'_EF).1
  have hdisE_O' : evRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO'_EF).2).1
  have hdisO'_F : owned'.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO'_EF).2).2
  have htHeap : t.heap = restStkRows ∪ (evRows ∪ (owned' ∪ frame)) := by
    change s2.heap = _; rw [hs2h]
    apply Finmap.ext_lookup; intro x
    by_cases h1 : x ∈ owned'
    · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_right (fun m => hdisR_O' x m h1),
        Finmap.lookup_union_right (fun m => hdisE_O' x m h1), Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases hr : x ∈ restStkRows
      · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
      · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
        by_cases he : x ∈ evRows
        · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
        · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he, Finmap.lookup_union_right h1]
  have hs1Sz : s1.size = s.size := rfl
  have hcost1 : (ops [.assignment (.copy (embRep S (pR 0)) (nR S 0)),
           .assignment (.copy (embRep S (pR 2)) (nR S 1)),
           .read (nR S 15) 7 (nR S 2),
           .assignment (.constant 1 (nR S 3)),
           .assignment (.arithmetic .add (nR S 2) (nR S 3) (nR S 2))] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  have hcost3 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
           .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
  refine ⟨t, pgSlot', owned', _,
    hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega⟩),
    by omega, htHeap, hdisR_O', hdisE_O', hdisO'_F, hmid', hiso', hevsOk',
    fun v hv => Function.update_of_ne (hneU_up v hv) .., hnf',
    by simp [t, Store.put, nR_eq_iff], by simp [t, Store.put], fun k hk => ?_⟩
  have hne : k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 17 ∧ 5 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [t, Store.put, nR_eq_iff, hne.1, hne.2.1, hs2Keep k (.inr ⟨hne.2.2.2, hne.2.2.1⟩), hs1Keep k (by omega)]

end PutAscendTwoNoSplit

/-! ### 4. `putAscendTwoSplit S`: Two-Child Repair With Split (`2 * g ≤ st.arity`) -/

section PutAscendTwoSplit
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Post-`repairTwo12` branch when `2 * g ≤ st.arity` (`embRep (pR 1) = .ptr r2`).
Updates `u` with `(pg1, g)`, allocates fresh sibling `sib` with `(pg2, st.arity + 1 - g)`,
enqueues the split event onto `EventQueue`, and sets `nR 12 := addr u`, `nR 13 := addr sib`. -/
def putAscendTwoSplit (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (embRep S (pR 0)) (nR S 0)),
           .assignment (.copy (embRep S (pR 2)) (nR S 1)),
           .assignment (.copy (embRep S (pR 1)) (nR S 7)),
           .assignment (.copy (embRep S (pR 3)) (nR S 8)),
           .read (nR S 15) 7 (nR S 12),
           .assignment (.constant 1 (nR S 2)),
           .assignment (.arithmetic .add (nR S 12) (nR S 2) (nR S 12)),
           .assignment (.arithmetic .sub (nR S 12) (nR S 9) (nR S 12)),
           .assignment (.copy (nR S 9) (nR S 2))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (updateUHeaderAndExt S)
  (.seq (nR S 17)
    ((ops [.read (nR S 7) 4 (nR S 0),
           .read (nR S 7) 5 (nR S 1),
           .assignment (.copy (nR S 7) (nR S 2)),
           .assignment (.copy (nR S 8) (nR S 3)),
           .assignment (.copy (nR S 12) (nR S 4))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (allocDirNode S)
  (.seq (nR S 17) (enqueueEvent S)
    ((ops [.assignment (.copy (nR S 15) (nR S 12)),
           .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17))))))

private theorem putAscendTwoSplit_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned pg1 pg2 restStkRows
      evRows frame resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {rootPar g h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)} {focus : RecordKeys.Page.Focus (RecordKeys.Tree h)}
    {hcur : focus.entry.data = cur} {hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir}
    {up : AscentPath (h + 1) (u, st) hRoot tRoot}
    {a bChild : RecordKeys.Tree h} {evs : List RecordKeys.Event} {evAddrs : List ℕ}
    {fresh : ℕ} {extents : ℕ → RecordKeys.Site}
    {r1 r2 : ℕ} {ar1W ar2W : Word} {a1 a2 : List ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = pg1 ∪ (pg2 ∪ (restStkRows ∪ (evRows ∪ (dropKeys owned (pgSlot u).rows.keys ∪ frame)))))
    (hdisP1_P2 : pg1.Disjoint pg2)
    (hdisP1_R : pg1.Disjoint restStkRows) (hdisP1_E : pg1.Disjoint evRows)
    (hdisP1_Rest : pg1.Disjoint (dropKeys owned (pgSlot u).rows.keys)) (hdisP1_F : pg1.Disjoint frame)
    (hdisP2_R : pg2.Disjoint restStkRows) (hdisP2_E : pg2.Disjoint evRows)
    (hdisP2_Rest : pg2.Disjoint (dropKeys owned (pgSlot u).rows.keys)) (hdisP2_F : pg2.Disjoint frame)
    (hdisR_E : restStkRows.Disjoint evRows) (hdisR_O : restStkRows.Disjoint owned) (hdisR_F : restStkRows.Disjoint frame)
    (hdisE_O : evRows.Disjoint owned) (hdisE_F : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevQ : EventQueue c loExt hiExt evRows false (s.reg (nR S 16)) (s.reg (nR S 14)) evs.reverse evAddrs)
    (hevsOk : EventsOk liveNodes (growthNodes h (.two a bChild)) rootPar false loExt hiExt tag tickets owned evs.reverse)
    (hm : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (.step u st focus hcur hclose up) ⟨.two a bChild, evs, fresh⟩ extents)
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (hastkUp : AscentStack addr pgSlot tickets restStkRows (s.reg (nR S 11)) up)
    (hg1 : 1 ≤ g) (hge : 2 * g ≤ st.arity)
    (hpg1At : PageAt12 (fun ch => addr (nodeId h ch)) tickets pg1
      (RecordKeys.Page.build (RecordKeys.entry h a)
        ((RecordKeys.Page.collect (RecordKeys.Page.close focus.path
          (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret []).ret.take g)).ret
      r1 ar1W a1)
    (hpg2At : PageAt12 (fun ch => addr (nodeId h ch)) tickets pg2
      (RecordKeys.Page.build (RecordKeys.entry h bChild)
        ((RecordKeys.Page.collect (RecordKeys.Page.close focus.path
          (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret []).ret.drop g)).ret
      r2 ar2W a2)
    (re0 : s.reg (embRep S (pR 0)) = .ptr r1) (re1 : s.reg (embRep S (pR 1)) = .ptr r2)
    (re2 : s.reg (embRep S (pR 2)) = ar1W) (re3 : s.reg (embRep S (pR 3)) = ar2W)
    (r5 : s.reg (nR S 5) = nodeArW) (r9 : s.reg (nR S 9) = .scalar (g : ℝ))
    (r15 : s.reg (nR S 15) = .ptr (addr u)) (r19 : s.reg (nR S 19) = .nil) :
    let q := (RecordKeys.Page.close focus.path
      (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret
    let xs := (RecordKeys.Page.collect q []).ret
    let st1 : RecordKeys.Store (RecordKeys.Tree h) := ⟨g, (RecordKeys.Page.build (RecordKeys.entry h a) (xs.take g)).ret⟩
    let st2 : RecordKeys.Store (RecordKeys.Tree h) := ⟨st.arity + 1 - g, (RecordKeys.Page.build (RecordKeys.entry h bChild) (xs.drop g)).ret⟩
    let b' : RecordKeys.Batch (h + 1) := RecordKeys.attach u (up.parentOf rootPar) ⟨.two a bChild, evs, fresh⟩ (.two st1 st2)
    let ws1 := RecordKeys.writeRoots (h + 1) b'.result []
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' evRows' : Rows 12)
      (evAddrs' : List ℕ) (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (nodeArW' : Word)
      (nodeOrder' liveNodes' : List ℕ) (work : ℕ),
      (putAscendTwoSplit S).Runs s t work (s.size + S.spaceC + 10) ∧
      work ≤ S.rate + 360 ∧
      t.heap = restStkRows ∪ (evRows' ∪ (owned' ∪ frame)) ∧
      restStkRows.Disjoint evRows' ∧ restStkRows.Disjoint owned' ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧ owned'.Disjoint frame ∧
      evRows'.keys = evAddrs'.toFinset ∧ evAddrs'.Nodup ∧
      EventQueue c' loExt' hiExt' evRows' (pathIsTop up) (t.reg (nR S 16)) (t.reg (nR S 14))
        b'.events.reverse evAddrs' ∧
      EventsOk liveNodes' (growthNodes (h + 1) b'.result) rootPar (pathIsTop up)
        loExt' hiExt' tag tickets owned' b'.events.reverse ∧
      MidNavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' nodeArW' lineArW nodeOrder' lineOrder db bounds liveNodes' rootPar
        up b' (RecordKeys.publish extents ws1) ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' liveNodes' ∧
      ((∀ k ref i, e k ref i = .nil) → ∀ k ref i, e' k ref i = .nil) ∧
      AscentStack addr' pgSlot' tickets restStkRows (t.reg (nR S 11)) up ∧
      nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 10 ∧
      fleetCap resSet' slot' = fleetCap resSet slot + S.spaceC ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧
      t.reg (nR S 12) = .ptr (addr' u) ∧ t.reg (nR S 13) = .ptr (addr' fresh) ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  intro q xs st1 st2 b' ws1
  obtain ⟨hlnkA, hvalA, htA, hlnkB, hvalB, htB⟩ := hm.growthOk
  obtain ⟨hnU, harU, hextU, hlnkU, hvalU, hpgAtU, hpgSubU, hsibsU, hancUp⟩ := hm.ancOk
  have huOut : u ∈ (AscentPath.step u st focus hcur hclose up).outsideNodes := List.mem_cons_self
  have huLive : u ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr huOut))
  let pgU := (pgSlot u).rows
  let ownedRest := dropKeys owned pgU.keys
  let baseFrame := restStkRows ∪ (evRows ∪ frame)
  let extFrame1 := pg2 ∪ baseFrame
  have hrestSubOwn : ∀ x, x ∈ ownedRest → x ∈ owned := fun x hx =>
    Finmap.mem_keys.mp (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr hx)).1
  have hdisRestBF : ownedRest.Disjoint baseFrame :=
    rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisR_O x h2 (hrestSubOwn x h1),
      rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisE_O x h2 (hrestSubOwn x h1),
        fun x h1 h2 => hdisOF x (hrestSubOwn x h1) h2⟩⟩
  have hdisP2BF : pg2.Disjoint baseFrame :=
    rows_disj_union_right.mpr ⟨hdisP2_R, rows_disj_union_right.mpr ⟨hdisP2_E, hdisP2_F⟩⟩
  have hdisP1EF1 : pg1.Disjoint extFrame1 :=
    rows_disj_union_right.mpr ⟨hdisP1_P2, rows_disj_union_right.mpr ⟨hdisP1_R, rows_disj_union_right.mpr ⟨hdisP1_E, hdisP1_F⟩⟩⟩
  have hdisRestEF1 : ownedRest.Disjoint extFrame1 :=
    rows_disj_union_right.mpr ⟨rows_disj_symm hdisP2_Rest, hdisRestBF⟩
  have hsHeap1 : s.heap = (pg1 ∪ ownedRest) ∪ extFrame1 := by
    rw [hheap]
    apply Finmap.ext_lookup; intro x
    by_cases h1 : x ∈ pg1
    · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases hro : x ∈ ownedRest
      · have hn2 : x ∉ pg2 := fun m => hdisP2_Rest x m hro
        have hnr : x ∉ restStkRows := fun m => hdisR_O x m (hrestSubOwn x hro)
        have hne : x ∉ evRows := fun m => hdisE_O x m (hrestSubOwn x hro)
        rw [Finmap.lookup_union_right hn2, Finmap.lookup_union_right hnr, Finmap.lookup_union_right hne,
          Finmap.lookup_union_left hro, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hro)),
          Finmap.lookup_union_right h1]
      · have hno : x ∉ pg1 ∪ ownedRest := fun m => (Finmap.mem_union.mp m).elim h1 hro
        rw [Finmap.lookup_union_right hno]
        by_cases h2 : x ∈ pg2
        · rw [Finmap.lookup_union_left h2, Finmap.lookup_union_left h2]
        · rw [Finmap.lookup_union_right h2, Finmap.lookup_union_right h2]
          by_cases hr : x ∈ restStkRows
          · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
          · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
            by_cases he : x ∈ evRows
            · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
            · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he, Finmap.lookup_union_right hro]
  -- Combinatorics of `q`, `xs`, `st1`, `st2`
  have hcollEq : xs = pageItems q := by simpa [xs] using collect_eq_pageItems q []
  have hqPermItems : (pageItems q).Perm
      (focus.path.flatMap frameItems ++ [RecordKeys.entry h a, RecordKeys.entry h bChild]) := by
    simpa [q, RecordKeys.Page.link, pageItems] using
      pageItems_close_perm focus.path (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
  have hqLen : (pageItems q).length = st.arity + 1 := by
    obtain ⟨pre, post, h1, h2⟩ :=
      pageItems_close focus.path (.tip focus.entry) (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
    rw [hclose] at h1
    have hl1 := congrArg List.length h1
    have hl2 := congrArg List.length h2
    simp only [pageItems, RecordKeys.Page.link, List.length_append, List.length_cons, List.length_nil] at hl1 hl2
    dsimp only [q, RecordKeys.Page.link]; omega
  have hxsLen : xs.length = st.arity + 1 := by rw [hcollEq, hqLen]
  have htakeNe : xs.take g ≠ [] := by intro h0; have := congrArg List.length h0; simp [hxsLen] at this; omega
  have hdropNe : xs.drop g ≠ [] := by intro h0; have := congrArg List.length h0; simp [hxsLen] at this; omega
  have hst1Items : pageItems st1.dir = xs.take g := pageItems_build _ _ htakeNe
  have hst2Items : pageItems st2.dir = xs.drop g := pageItems_build _ _ hdropNe
  have hst12App : pageItems st1.dir ++ pageItems st2.dir = pageItems q := by
    rw [hst1Items, hst2Items, List.take_append_drop, hcollEq]
  have har1 : st1.arity = (pageItems st1.dir).length := by rw [hst1Items, List.length_take, hxsLen]; dsimp only [st1]; omega
  have har2 : st2.arity = (pageItems st2.dir).length := by rw [hst2Items, List.length_drop, hxsLen]
  have hchLiveQ : ∀ e0 ∈ pageItems q, nodeId h e0.data ∈ liveNodes := fun e0 he0 => by
    have hpm := hqPermItems.mem_iff.mp he0
    rw [← List.mem_toFinset, hm.liveEq, Finset.mem_union]
    rcases List.mem_append.mp hpm with hSib | hAB
    · left; obtain ⟨fr, hfr, heFr⟩ := List.mem_flatMap.mp hSib
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨fr, hfr, List.mem_flatMap.mpr ⟨e0, heFr, nodeId_mem_treeNodes h e0.data⟩⟩)))
    · right; simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
      rcases hAB with rfl | rfl
      · rw [entry_data_eq]; exact List.mem_toFinset.mpr (List.mem_append_left _ (nodeId_mem_treeNodes h a))
      · rw [entry_data_eq]; exact List.mem_toFinset.mpr (List.mem_append_right _ (nodeId_mem_treeNodes h bChild))
  have hchLive1 : ∀ e0 ∈ pageItems st1.dir, nodeId h e0.data ∈ liveNodes := fun e0 he0 =>
    hchLiveQ e0 (hst12App ▸ List.mem_append_left _ he0)
  have hchLive2 : ∀ e0 ∈ pageItems st2.dir, nodeId h e0.data ∈ liveNodes := fun e0 he0 =>
    hchLiveQ e0 (hst12App ▸ List.mem_append_right _ he0)
  -- Step 1: prep `nR 0 = r1`, `nR 1 = ar1W`, `nR 2 = g`, `nR 7 = r2`, `nR 8 = ar2W`, `nR 12 = st.arity + 1 - g`
  obtain ⟨rUrow, hrURd, _, _, _, _, _, hrU7, _, _, _⟩ := hnU.hdr
  obtain ⟨_, _, _, hrestNode3, _, _, _, _⟩ := hm.inv.split_nodePage huLive hpgSubU
  have hrUInRest : addr u ∈ ownedRest := Finmap.mem_of_lookup_eq_some ((hrestNode3 u huLive).1.trans hrURd)
  have hrURdS : s.heap.lookup (addr u) = some rUrow := by
    have hnotP1 : addr u ∉ pg1 := fun m => hdisP1_Rest _ m hrUInRest
    rw [hsHeap1, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hrUInRest)),
      Finmap.lookup_union_right hnotP1, (hrestNode3 u huLive).1, hrURd]
  let s1 := ((((((s.put (nR S 0) (.ptr r1)).put (nR S 1) ar1W).put (nR S 7) (.ptr r2)).put
    (nR S 8) ar2W).put (nR S 12) (.scalar ((st.arity + 1 - g : ℕ) : ℝ))).put (nR S 2) (.scalar (g : ℝ)))
  have hev1 : (ops [.assignment (.copy (embRep S (pR 0)) (nR S 0)),
           .assignment (.copy (embRep S (pR 2)) (nR S 1)),
           .assignment (.copy (embRep S (pR 1)) (nR S 7)),
           .assignment (.copy (embRep S (pR 3)) (nR S 8)),
           .read (nR S 15) 7 (nR S 12),
           .assignment (.constant 1 (nR S 2)),
           .assignment (.arithmetic .add (nR S 12) (nR S 2) (nR S 12)),
           .assignment (.arithmetic .sub (nR S 12) (nR S 9) (nR S 12)),
           .assignment (.copy (nR S 9) (nR S 2))] : Script (NavRegs S) 12).exec s = some s1 := by
    have hsub : ((st.arity : ℝ) + 1) - (g : ℝ) = ((st.arity + 1 - g : ℕ) : ℝ) := by
      have hgLe : g ≤ st.arity + 1 := by omega
      rw [Nat.cast_sub hgLe, Nat.cast_add, Nat.cast_one]
    have hne1 : embRep S (pR 2) ≠ nR S 0 := (nR_ne_embRep S 0 (pR 2)).symm
    have hne2 : embRep S (pR 1) ≠ nR S 1 := (nR_ne_embRep S 1 (pR 1)).symm
    have hne3 : embRep S (pR 1) ≠ nR S 0 := (nR_ne_embRep S 0 (pR 1)).symm
    have hne4 : embRep S (pR 3) ≠ nR S 7 := (nR_ne_embRep S 7 (pR 3)).symm
    have hne5 : embRep S (pR 3) ≠ nR S 1 := (nR_ne_embRep S 1 (pR 3)).symm
    have hne6 : embRep S (pR 3) ≠ nR S 0 := (nR_ne_embRep S 0 (pR 3)).symm
    simp only [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put]
    simp [re0, re1, re2, re3, r9, r15, hrURdS, hrU7, nR_eq_iff, hne1, hne2, hne3, hne4, hne5, hne6, hsub]
    cases s; simp only [s1, Store.put, PointerMachine.Store.mk.injEq, and_true]; funext k
    by_cases hk2 : k = nR S 2; · subst hk2; simp
    by_cases hk12 : k = nR S 12; · subst hk12; simp [nR_eq_iff]
    by_cases hk8 : k = nR S 8; · subst hk8; simp [nR_eq_iff]
    by_cases hk7 : k = nR S 7; · subst hk7; simp [nR_eq_iff]
    by_cases hk1 : k = nR S 1; · subst hk1; simp [nR_eq_iff]
    by_cases hk0 : k = nR S 0; · subst hk0; simp [nR_eq_iff]
    simp [hk2, hk12, hk8, hk7, hk1, hk0]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Keep : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 12 := by
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [s1, Store.put, nR_eq_iff, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
  -- Step 2: `updateUHeaderAndExt S`
  obtain ⟨s2, owned1, w2, step2, hw2, hs2h, hdisO1_EF1, hs2Sz, hO1Keys, hst1, hiso1, hnf1Eq,
      hnodeU1, hpg1Sub, hownUnchanged1, hs2Keep⟩ :=
    updateUHeaderAndExt_runs S (arity1 := g) (p1 := st1.dir) (stOld := st) s1
      hm.inv hiso huLive hnU hpgSubU hsHeap1 hdisP1_Rest hdisP1EF1 hdisRestEF1 hpg1At hchLive1
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put])
      ((hs1Keep 15 (by simp)).trans r15)
  have hdisP2_O1 : pg2.Disjoint owned1 := rows_disj_symm (rows_disj_union_right.mp hdisO1_EF1).1
  have hdisO1_BF : owned1.Disjoint baseFrame := (rows_disj_union_right.mp hdisO1_EF1).2
  -- Absorb `pg2` into `ownedMid := pg2 ∪ owned1` for `allocDirNode S`
  let ownedMid : Rows 12 := pg2 ∪ owned1
  have hdisMid_BF : ownedMid.Disjoint baseFrame := rows_disj_union_left.mpr ⟨hdisP2BF, hdisO1_BF⟩
  have hs2HeapMid : s2.heap = ownedMid ∪ baseFrame := by
    rw [hs2h]
    apply Finmap.ext_lookup; intro x
    by_cases h2 : x ∈ pg2
    · have hn1 : x ∉ owned1 := fun m => hdisP2_O1 x h2 m
      rw [Finmap.lookup_union_right hn1, Finmap.lookup_union_left h2,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2]
    · by_cases h1 : x ∈ owned1
      · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h1)),
          Finmap.lookup_union_right h2]
      · have hnm : x ∉ ownedMid := fun m => (Finmap.mem_union.mp m).elim h2 h1
        rw [Finmap.lookup_union_right h1, Finmap.lookup_union_right h2, Finmap.lookup_union_right hnm]
  have hpg2DisFl : Disjoint pg2.keys (fleetKeys resSet slot) :=
    Finset.disjoint_left.mpr fun x h1 h2 => hdisP2_O1 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (hst1.bkt.fleet.keys_sub h2))
  have hbktMid : BucketRep S c e addr point ownedMid resSet slot db := by
    refine BucketRep.absorb_nonFleet hst1.bkt hdisP2_O1 (fun j row rd fk a0 hf => .inl ?_)
    have htkNF : tickets.keys ⊆ owned1.keys \ fleetKeys resSet slot := by
      rw [hst1.ownedPartition]; exact Finset.subset_union_left
    have hchNF : ∀ e0 ∈ pageItems st2.dir, addr (nodeId h e0.data) ∈ owned1.keys \ fleetKeys resSet slot := fun e0 he0 => by
      rw [hst1.ownedPartition]
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨nodeId h e0.data, List.mem_toFinset.mpr (hchLive2 e0 he0), by simp [nodeOwnKeys]⟩)))
    exact pageAt12_closed6 hpg2At htkNF hchNF hpg2DisFl j row rd fk a0 hf
  -- Step 3: load `nR 0 = lo2`, `nR 1 = hi2`, `nR 2 = r2`, `nR 3 = ar2W`, `nR 4 = st.arity + 1 - g`
  obtain ⟨r2Row, lo2, hi2, hr2Rd, hr2_4, hr2_5, _, _, hkoLo2, hkoHi2⟩ := hpg2At.tree.extrema
  have hr2InS2 : s2.heap.lookup r2 = some r2Row := by
    have hmem : r2 ∈ pg2 := Finmap.mem_of_lookup_eq_some hr2Rd
    rw [hs2HeapMid, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hmem)), Finmap.lookup_union_left hmem, hr2Rd]
  have hs2_7 : s2.reg (nR S 7) = .ptr r2 :=
    (hs2Keep 7 (.inr ⟨by decide, by decide⟩)).trans (by simp [s1, Store.put, nR_eq_iff])
  have hs2_8 : s2.reg (nR S 8) = ar2W :=
    (hs2Keep 8 (.inr ⟨by decide, by decide⟩)).trans (by simp [s1, Store.put, nR_eq_iff])
  have hs2_12 : s2.reg (nR S 12) = .scalar ((st.arity + 1 - g : ℕ) : ℝ) :=
    (hs2Keep 12 (.inr ⟨by decide, by decide⟩)).trans (by simp [s1, Store.put, nR_eq_iff])
  let s3 := ((((s2.put (nR S 0) (.ptr lo2)).put (nR S 1) (.ptr hi2)).put (nR S 2) (.ptr r2)).put
    (nR S 3) ar2W).put (nR S 4) (.scalar ((st.arity + 1 - g : ℕ) : ℝ))
  have hev3 : (ops [.read (nR S 7) 4 (nR S 0),
           .read (nR S 7) 5 (nR S 1),
           .assignment (.copy (nR S 7) (nR S 2)),
           .assignment (.copy (nR S 8) (nR S 3)),
           .assignment (.copy (nR S 12) (nR S 4))] : Script (NavRegs S) 12).exec s2 = some s3 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_7, hs2_8, hs2_12,
      hr2InS2, hr2_4, hr2_5, nR_eq_iff, s3]
  have step3 := ((ops _).sound (nR S 17) hev3).1
  have hs3Keep : ∀ k : Fin 20, 5 ≤ k.val → s3.reg (nR S k) = s2.reg (nR S k) := fun k hk => by
    have h0 : k ≠ 0 := fun e => by subst e; omega
    have h1 : k ≠ 1 := fun e => by subst e; omega
    have h2 : k ≠ 2 := fun e => by subst e; omega
    have h3 : k ≠ 3 := fun e => by subst e; omega
    have h4 : k ≠ 4 := fun e => by subst e; omega
    simp [s3, Store.put, nR_eq_iff, h0, h1, h2, h3, h4]
  -- Step 4: `allocDirNode S` for `sib := fresh`
  let sib := fresh
  have hsibNotLive : sib ∉ liveNodes := fun hm0 => by have := (hm.liveFresh sib hm0).1; dsimp only [sib] at this; omega
  have hsibFresh : Incidence.Ref.head sib ∉ c.nodes.live := fun hm0 => hsibNotLive ((hst1.liveHeads sib).mp hm0)
  have hsibEmpty : db.heaps sib = SecondaryStore.empty hp.toVerticalHeap := hst1.freshEmpty sib hsibNotLive
  have htkSubMid : ∀ j row, tickets.lookup j = some row → ownedMid.lookup j = some row := fun j row rd => by
    have h1 := hst1.ticketsSub j row rd
    rw [Finmap.lookup_union_right (fun hm0 => hdisP2_O1 j hm0 (Finmap.mem_of_lookup_eq_some h1)), h1]
  have hlo2S3 : KeyOwned12 tickets s3.heap lo2 st2.dir.low := by
    have ⟨_, rd, _⟩ := hkoLo2
    exact hkoLo2.mono (by change s2.heap.lookup lo2 = _; rw [hs2HeapMid,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)])
  have hhi2S3 : KeyOwned12 tickets s3.heap hi2 st2.dir.high := by
    have ⟨_, rd, _⟩ := hkoHi2
    exact hkoHi2.mono (by change s2.heap.lookup hi2 = _; rw [hs2HeapMid,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)])
  have hr2InMidNF : ∀ a0, (.ptr r2 : Word) = .ptr a0 → a0 ∈ ownedMid.keys \ fleetKeys resSet slot := fun a0 h0 => by
    cases h0
    have hmem : r2 ∈ pg2.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hr2Rd)
    exact Finset.mem_sdiff.mpr ⟨by rw [Finmap.keys_union]; exact Finset.mem_union_left _ hmem,
      Finset.disjoint_left.mp hpg2DisFl hmem⟩
  have har2InMidNF : ∀ a0, ar2W = .ptr a0 → a0 ∈ ownedMid.keys \ fleetKeys resSet slot := fun a0 h0 => by
    rw [hpg2At.head] at h0
    cases ha2 : a2 with
    | nil => simp [Arena.front, ha2] at h0
    | cons x2 xs2 =>
      simp [Arena.front, ha2] at h0; subst h0
      have hmem : x2 ∈ pg2.keys := hpg2At.keys ▸ by simp [ha2]
      exact Finset.mem_sdiff.mpr ⟨by rw [Finmap.keys_union]; exact Finset.mem_union_left _ hmem,
        Finset.disjoint_left.mp hpg2DisFl hmem⟩
  obtain ⟨s4, c', rSib, loESib, hiESib, aHdr, ownedR, regRows, owned', w4, run4, hw4, hs4h, hdisO'_BF,
      hrNotMid, hloNotMid, hhiNotMid, hrNeLo, hrNeHi, hloNeHi, hownRKeys, hownRDisMid, haNeR, haNeLo, haNeHi,
      hregDisMid, hregDisOR, hrNotReg, hloNotReg, hhiNotReg, hc'Live, hc'Stable, hregCells, hown'Keys,
      hown'Old, hnodeSib, hr10, hbkt', hnf4, hcap4, hcred4, hs4_5, hs4_6, _, _, hs4Keep, hregCl6⟩ :=
    allocDirNode_runs S (loExt := loExt) (hiExt := hiExt) (u := sib) (arity := st.arity + 1 - g)
      (dirW := .ptr r2) (pgArW := ar2W) (nodeArW := nodeArW)
      s3 hs2HeapMid hdisMid_BF hbktMid htkSubMid hst1.ticketsDisjFleet hsibFresh hsibEmpty hlo2S3 hhi2S3
      hr2InMidNF har2InMidNF
      (by simp [s3, Store.put, nR_eq_iff])
      (by simp [s3, Store.put, nR_eq_iff])
      (by simp [s3, Store.put, nR_eq_iff])
      (by simp [s3, Store.put, nR_eq_iff])
      (by simp [s3, Store.put])
      ((hs3Keep 5 (by decide)).trans ((hs2Keep 5 (.inr ⟨by decide, by decide⟩)).trans ((hs1Keep 5 (by simp)).trans r5)))
  -- Structural invariants via `StructInv.add_node` + `PagesIsolated.of_add_node`
  let newSlot1 : PageSlot := ⟨pg1, r1, ar1W, a1⟩
  let newSlot2 : PageSlot := ⟨pg2, r2, ar2W, a2⟩
  let addr' := Function.update addr sib rSib
  let loExt' := Function.update loExt sib loESib
  let hiExt' := Function.update hiExt sib hiESib
  let pgSlot1 := Function.update pgSlot u newSlot1
  let pgSlot' := Function.update pgSlot1 sib newSlot2
  let resSet' := insert rSib resSet
  let slot' := Function.update slot rSib ⟨aHdr, S.emptyState, ownedR⟩
  have hst' := StructInv.add_node hst1 newSlot2 rfl hsibNotLive hdisP2_O1
    hrNotMid hloNotMid hhiNotMid hrNeLo hrNeHi hloNeHi hownRKeys hownRDisMid haNeR haNeLo haNeHi
    hregDisMid hregDisOR hrNotReg hloNotReg hhiNotReg hc'Live hc'Stable hregCells hown'Keys
    hown'Old hr10 hbkt'
  have hiso' : PagesIsolated addr' pgSlot' owned' resSet' slot' (sib :: liveNodes) := by
    refine PagesIsolated.of_add_node newSlot2 rfl hst1 hiso1 hsibNotLive hdisP2_O1
      hrNotMid hloNotMid hhiNotMid hownRKeys hownRDisMid hregDisMid hown'Keys hown'Old
      hnodeSib hbkt' hregCl6
      (fun a0 h0 => by cases h0; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hr2Rd))
      (fun a0 h0 => by
        rw [hpg2At.head] at h0
        cases ha2 : a2 with
        | nil => simp [Arena.front, ha2] at h0
        | cons x2 xs2 => simp [Arena.front, ha2] at h0; subst h0; exact hpg2At.keys ▸ by simp [ha2])
      (fun j row rd fk a0 hf => ?_)
    have hf10 : row (Fin.castAdd 2 (Fin.castAdd 4 fk)) = .ptr a0 := by
      have : Fin.castAdd 2 (Fin.castAdd 4 fk) = Fin.castAdd 6 fk := Fin.ext rfl
      rwa [this]
    rcases hpg2At.tree.closed09 j (hpg2At.keys ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
        row rd (Fin.castAdd 4 fk) a0 hf10 with h1 | h2 | ⟨e0, he0, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hpg2At.keys.symm ▸ h1))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem addr (List.mem_toFinset.mpr (hchLive2 e0 he0)))
  -- Exact `nonFleet` increase `+ 10`
  have hnfMid : nonFleet ownedMid resSet slot = nonFleet owned1 resSet slot + pg2.keys.card := by
    unfold nonFleet ownedMid
    rw [Finmap.keys_union, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hpg2DisFl,
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        hdisP2_O1 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (Finset.mem_sdiff.mp h2).1))]
    omega
  have hnf' : nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 10 := by
    have hcU := pageAt12_card_eq hpgAtU
    have hc1 := pageAt12_card_eq hpg1At
    have hc2 := pageAt12_card_eq hpg2At
    change pg1.keys.card + 5 = 8 * (pageItems st1.dir).length at hc1
    change pg2.keys.card + 5 = 8 * (pageItems st2.dir).length at hc2
    rw [← harU] at hcU; rw [← har1] at hc1; rw [← har2] at hc2
    dsimp only [st1, st2, resSet', slot'] at hc1 hc2 hnf4 ⊢
    omega
  -- Lift `owned1` facts to `owned'` and reassociate `s4.heap` for `enqueueEvent S`
  have hown'OfO1 : ∀ j ∈ owned1.keys, owned'.lookup j = owned1.lookup j := fun j hj => by
    have h1 := hown'Old j (by rw [Finmap.keys_union]; exact Finset.mem_union_right _ hj)
    rw [h1, Finmap.lookup_union_right (fun hm0 => hdisP2_O1 j hm0 (Finmap.mem_keys.mp hj))]
  have hown'OfPg2 : ∀ j row, pg2.lookup j = some row → owned'.lookup j = some row := fun j row rd => by
    have hmem : j ∈ pg2 := Finmap.mem_of_lookup_eq_some rd
    have h1 := hown'Old j (by rw [Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr hmem))
    rw [h1, Finmap.lookup_union_left hmem, rd]
  have hownUnchanged' : ∀ v ∈ liveNodes, v ≠ u →
      owned'.lookup (addr v) = owned.lookup (addr v) ∧
      owned'.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned'.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned'.lookup i = owned.lookup i := fun v hv hvu => by
    have h1 := hownUnchanged1 v hv hvu
    have hmO1 : ∀ a0 ∈ nodeOwnKeys addr loExt hiExt pgSlot1 v, a0 ∈ owned1.keys := fun a0 ha0 =>
      (Finset.mem_sdiff.mp (hst1.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha0⟩))))).1
    have hpgEqV : pgSlot1 v = pgSlot v := Function.update_of_ne hvu ..
    refine ⟨(hown'OfO1 _ (hmO1 _ (by simp [nodeOwnKeys]))).trans h1.1,
      (hown'OfO1 _ (hmO1 _ (by simp [nodeOwnKeys]))).trans h1.2.1,
      (hown'OfO1 _ (hmO1 _ (by simp [nodeOwnKeys]))).trans h1.2.2.1,
      fun i hi => (hown'OfO1 i (hmO1 i (Finset.mem_union_right _ (hpgEqV.symm ▸ hi)))).trans (h1.2.2.2 i hi)⟩
  have hneSibLive : ∀ v ∈ liveNodes, v ≠ sib := fun v hv eq => hsibNotLive (eq ▸ hv)
  have huNeSib : u ≠ sib := hneSibLive u huLive
  have hdisR_O' : restStkRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp hdisO'_BF).1
  have hdisE_O' : evRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO'_BF).2).1
  have hdisO'_F : owned'.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO'_BF).2).2
  have hs4HeapEq : s4.heap = restStkRows ∪ (evRows ∪ (owned' ∪ frame)) := by
    rw [hs4h]
    apply Finmap.ext_lookup; intro x
    by_cases h1 : x ∈ owned'
    · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_right (fun m => hdisR_O' x m h1),
        Finmap.lookup_union_right (fun m => hdisE_O' x m h1), Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases hr : x ∈ restStkRows
      · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
      · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
        by_cases he : x ∈ evRows
        · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
        · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he, Finmap.lookup_union_right h1]
  have hs4KeepS : ∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      s4.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have h1 : k.val ≤ 4 ∨ 9 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : k ≠ 17 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h3 : 5 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hs4Keep k h1 h2).trans ((hs3Keep k h3).trans
      ((hs2Keep k (.inr ⟨h3, h2⟩)).trans (hs1Keep k (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))))
  -- Lift `NodeAt12 u`, `AscentStack up`, `AscentNodesOk up`, `EventQueue` into `s4`
  have houtNd := List.nodup_cons.mp hm.outsideNd
  have huNotSibsUp : u ∉ focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++ up.outsideNodes :=
    houtNd.1
  have hndSibsUp := List.nodup_append.mp houtNd.2
  have hneU_up : ∀ v ∈ up.outsideNodes, v ≠ u := fun v hv eq => huNotSibsUp (List.mem_append_right _ (eq ▸ hv))
  have hneU_sib : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ∀ v ∈ treeNodes h ch.data, v ≠ u := fun f hf ch hch v hv eq =>
    huNotSibsUp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, eq ▸ hv⟩⟩))
  have hneU_g : ∀ v ∈ growthNodes h (.two a bChild), v ≠ u := fun v hv eq =>
    Finset.disjoint_left.mp hm.liveDisj (List.mem_toFinset.mpr huOut) (List.mem_toFinset.mpr (eq ▸ hv))
  have hlive_up : ∀ v ∈ up.outsideNodes, v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hv))))
  have hlive_sib : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ∀ v ∈ treeNodes h ch.data, v ∈ liveNodes := fun f hf ch hch v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, hv⟩⟩)))))
  have hlive_g : ∀ v ∈ growthNodes h (.two a bChild), v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hv))
  have hnodeU' : NodeAt12 c' addr' loExt' hiExt' tickets owned' u (.ptr r1) ar1W g st1.dir.low st1.dir.high := by
    have hlocU : c'.nodes.address (.head u) = c.nodes.address (.head u) :=
      hc'Stable none (.head u) ((hst1.liveHeads u).mpr huLive)
    obtain ⟨rRow, rd, r0, r3, r4, r5', r6', r7, r8, r9', r11⟩ := hnodeU1.hdr
    have hloM : loExt u ∈ owned1.keys := by obtain ⟨_, rd0, _⟩ := hnodeU1.loKey; exact Finmap.mem_of_lookup_eq_some rd0
    have hhiM : hiExt u ∈ owned1.keys := by obtain ⟨_, rd0, _⟩ := hnodeU1.hiKey; exact Finmap.mem_of_lookup_eq_some rd0
    refine ⟨⟨rRow, by rw [show addr' u = addr u from Function.update_of_ne huNeSib ..]; exact (hown'OfO1 _ (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))).trans rd,
      r0, r3, r4, by simp [loExt', huNeSib, r5'], by simp [hiExt', huNeSib, r6'], r7,
      by rw [hlocU]; exact r8, r9', r11⟩,
      by simp only [loExt', Function.update_of_ne huNeSib]; exact hnodeU1.loKey.mono (hown'OfO1 _ hloM),
      by simp only [hiExt', Function.update_of_ne huNeSib]; exact hnodeU1.hiKey.mono (hown'OfO1 _ hhiM),
      by simp [loExt', hiExt', huNeSib, hnodeU1.loNeHi],
      by simp [loExt', addr', huNeSib, hnodeU1.loNeAddr],
      by simp [hiExt', addr', huNeSib, hnodeU1.hiNeAddr]⟩
  let extents' := RecordKeys.publish extents ws1
  have hb'Eq : b' = ⟨.two (u, st1) (sib, st2), ⟨u, sib, up.parentOf rootPar, st1.dir.high, st2.dir.low, h + 1⟩ :: evs, sib + 1⟩ := rfl
  have hpubEq : extents' = Function.update (Function.update extents sib (RecordKeys.self (h + 1) (sib, st2))) u
      (RecordKeys.self (h + 1) (u, st1)) := rfl
  have hancUp' : AscentNodesOk c' addr' loExt' hiExt' pgSlot' tag tickets owned' extents' up :=
    hancUp.mono
      (fun v hv => hc'Stable none (.head v) ((hst1.liveHeads v).mpr (hlive_up v hv)))
      (fun v hv => Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..)
      (Function.update_of_ne huNeSib ..)
      (fun v hv => Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..)
      (fun v hv => Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..)
      (fun v hv => (Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..).trans
        (Function.update_of_ne (hneU_up v hv) ..))
      (fun v hv => by rw [hpubEq, Function.update_of_ne (hneU_up v hv), Function.update_of_ne (hneSibLive v (hlive_up v hv))])
      (fun v hv => hownUnchanged' v (hlive_up v hv) (hneU_up v hv))
  have hastkUp' : AscentStack addr' pgSlot' tickets restStkRows (s4.reg (nR S 11)) up := by
    rw [hs4KeepS 11 (by simp)]
    exact hastkUp.congr_nodes
      (fun v hv => Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..)
      (Function.update_of_ne huNeSib ..)
      (fun v hv => (Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..).trans
        (Function.update_of_ne (hneU_up v hv) ..))
  have hevQ4 : EventQueue c' loExt' hiExt' evRows false (s4.reg (nR S 16)) (s4.reg (nR S 14)) evs.reverse evAddrs := by
    rw [hs4KeepS 16 (by simp), hs4KeepS 14 (by simp)]
    refine hevQ.mono_dir (fun ev hev => ?_) (fun ev hev => ?_) (fun ev hev => ?_)
    · obtain ⟨ho, hs, hp, _, _, _, _⟩ := hevsOk ev hev
      have hpL : ev.parent ∈ liveNodes := hp.elim id (fun h => by cases h.1)
      exact ⟨hc'Stable none (.head ev.old) ((hst1.liveHeads _).mpr (hlive_g _ ho)),
        hc'Stable none (.head ev.sibling) ((hst1.liveHeads _).mpr (hlive_g _ hs)),
        fun _ => hc'Stable none (.head ev.parent) ((hst1.liveHeads _).mpr hpL)⟩
    · exact Function.update_of_ne (hneSibLive _ (hlive_g _ (hevsOk ev hev).1)) ..
    · exact Function.update_of_ne (hneSibLive _ (hlive_g _ (hevsOk ev hev).2.1)) ..
  -- Step 5: `enqueueEvent S`
  let evNew : RecordKeys.Event := ⟨u, sib, up.parentOf rootPar, st1.dir.high, st2.dir.low, h + 1⟩
  obtain ⟨s5, evRows', pNew, w5, step5, hw5, hs5h, hdisR_E', hdisE'_O', hdisE'_F,
      hevKeys', hevNd', hevQ5, hs5Keep⟩ :=
    enqueueEvent_runs S (up := up) (evNew := evNew) (rootPar := rootPar) s4
      hs4HeapEq hdisR_E hdisR_O' hdisR_F hdisE_O' hdisE_F hevKeys hevNd hevQ4 hastkUp' hancUp'
      hnodeU' hnodeSib rfl rfl rfl
      (by simp [addr', hs4_6])
      (by rw [hs4KeepS 15 (by simp), r15]; simp [addr', huNeSib])
      ((hs4KeepS 19 (by simp)).trans r19)
  -- Step 6: `nR 12 := nR 15`, `nR 13 := nR 6`
  have hs5_15 : s5.reg (nR S 15) = .ptr (addr' u) := by
    rw [hs5Keep 15 (by simp), hs4KeepS 15 (by simp), r15]; simp [addr', huNeSib]
  have hs5_6 : s5.reg (nR S 6) = .ptr (addr' sib) := by
    rw [hs5Keep 6 (by simp), hs4_6]; simp [addr']
  let t := (s5.put (nR S 12) (.ptr (addr' u))).put (nR S 13) (.ptr (addr' sib))
  have hev6 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
        .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).exec s5 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs5_15, hs5_6, nR_eq_iff, t]
  have step6 := ((ops _).sound (nR S 17) hev6).1
  have hfull := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2
    (Routine.seq_runs (nR S 17) step3
    (Routine.seq_runs (nR S 17) run4
    (Routine.seq_runs (nR S 17) step5 step6))))
  -- `TreeAt12`, `treePageLinked`, `treeValidKeys` for `(u, st1)` and `(sib, st2)`
  have hfsVal := pageValidKeys_close_frames focus.path (.tip focus.entry) (hclose.symm ▸ hvalU)
  have hqVal : pageValidKeys tag q :=
    pageValidKeys_close focus.path _ (pageValidKeys_link (treeValidKeys_entry hvalA) (treeValidKeys_entry hvalB))
      (fun f hf => by cases f with | left r => exact hfsVal _ hf | right l => exact hfsVal _ hf)
  have hchTreeLift : ∀ ch ∈ pageItems q,
      ch.lo = (RecordKeys.entry h ch.data).lo ∧ ch.hi = (RecordKeys.entry h ch.data).hi ∧
      treePageLinked h ch.data ∧ treeValidKeys tag h ch.data ∧
      TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' extents' h ch.data := fun ch hch => by
    rcases List.mem_append.mp (hqPermItems.mem_iff.mp hch) with hSib | hAB
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib
      obtain ⟨h1, h2, h3, h4, htCh⟩ := hsibsU f hf ch hchF
      refine ⟨h1, h2, h3, h4, treeAt12_congr_full htCh
        (fun v hv => hc'Stable none (.head v) ((hst1.liveHeads v).mpr (hlive_sib f hf ch hchF v hv)))
        (fun v hv => Function.update_of_ne (hneSibLive v (hlive_sib f hf ch hchF v hv)) ..)
        (fun v hv => Function.update_of_ne (hneSibLive v (hlive_sib f hf ch hchF v hv)) ..)
        (fun v hv => Function.update_of_ne (hneSibLive v (hlive_sib f hf ch hchF v hv)) ..)
        (fun v hv => (Function.update_of_ne (hneSibLive v (hlive_sib f hf ch hchF v hv)) ..).trans
          (Function.update_of_ne (hneU_sib f hf ch hchF v hv) ..))
        (fun v hv => by rw [hpubEq, Function.update_of_ne (hneU_sib f hf ch hchF v hv),
            Function.update_of_ne (hneSibLive v (hlive_sib f hf ch hchF v hv))])
        (fun v hv => hownUnchanged' v (hlive_sib f hf ch hchF v hv) (hneU_sib f hf ch hchF v hv))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
      rcases hAB with rfl | rfl
      · refine ⟨by cases h <;> rfl, by cases h <;> rfl, by rw [entry_data_eq]; exact hlnkA,
          by rw [entry_data_eq]; exact hvalA, ?_⟩
        rw [entry_data_eq]
        exact treeAt12_congr_full htA
          (fun v hv => hc'Stable none (.head v) ((hst1.liveHeads v).mpr (hlive_g v (List.mem_append_left _ hv))))
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_left _ hv))) ..)
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_left _ hv))) ..)
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_left _ hv))) ..)
          (fun v hv => (Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_left _ hv))) ..).trans
            (Function.update_of_ne (hneU_g v (List.mem_append_left _ hv)) ..))
          (fun v hv => by rw [hpubEq, Function.update_of_ne (hneU_g v (List.mem_append_left _ hv)),
              Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_left _ hv)))])
          (fun v hv => hownUnchanged' v (hlive_g v (List.mem_append_left _ hv)) (hneU_g v (List.mem_append_left _ hv)))
      · refine ⟨by cases h <;> rfl, by cases h <;> rfl, by rw [entry_data_eq]; exact hlnkB,
          by rw [entry_data_eq]; exact hvalB, ?_⟩
        rw [entry_data_eq]
        exact treeAt12_congr_full htB
          (fun v hv => hc'Stable none (.head v) ((hst1.liveHeads v).mpr (hlive_g v (List.mem_append_right _ hv))))
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_right _ hv))) ..)
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_right _ hv))) ..)
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_right _ hv))) ..)
          (fun v hv => (Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_right _ hv))) ..).trans
            (Function.update_of_ne (hneU_g v (List.mem_append_right _ hv)) ..))
          (fun v hv => by rw [hpubEq, Function.update_of_ne (hneU_g v (List.mem_append_right _ hv)),
              Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_right _ hv)))])
          (fun v hv => hownUnchanged' v (hlive_g v (List.mem_append_right _ hv)) (hneU_g v (List.mem_append_right _ hv)))
  have hpg1At' : PageAt12 (fun ch => addr' (nodeId h ch)) tickets pg1 st1.dir r1 ar1W a1 :=
    pageAt12_congr_childAddr hpg1At (fun e0 he0 => (Function.update_of_ne (hneSibLive _ (hchLive1 e0 he0)) ..).symm)
  have hpg2At' : PageAt12 (fun ch => addr' (nodeId h ch)) tickets pg2 st2.dir r2 ar2W a2 :=
    pageAt12_congr_childAddr hpg2At (fun e0 he0 => (Function.update_of_ne (hneSibLive _ (hchLive2 e0 he0)) ..).symm)
  have htreeU' : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' extents' (h + 1) (u, st1) := by
    refine ⟨by simpa [pgSlot', pgSlot1, huNeSib, newSlot1] using hnodeU', har1,
      by rw [hpubEq, Function.update_self],
      by simp only [pgSlot', Function.update_of_ne huNeSib, pgSlot1, Function.update_self, newSlot1]; exact hpg1At',
      fun i row rd => by
        simp only [pgSlot', Function.update_of_ne huNeSib, pgSlot1, Function.update_self, newSlot1] at rd
        have h1 := hpg1Sub i row rd
        exact (hown'OfO1 i (Finmap.mem_of_lookup_eq_some h1)).trans h1,
      fun ch hch => by
        obtain ⟨h1, h2, _, _, h5⟩ := hchTreeLift ch (hst12App ▸ List.mem_append_left _ hch)
        exact ⟨h1, h2, h5⟩⟩
  have htreeSib' : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' extents' (h + 1) (sib, st2) := by
    refine ⟨by simpa [pgSlot', newSlot2] using hnodeSib, har2,
      by rw [hpubEq, Function.update_of_ne huNeSib.symm, Function.update_self],
      by simp only [pgSlot', Function.update_self, newSlot2]; exact hpg2At',
      fun i row rd => by
        simp only [pgSlot', Function.update_self, newSlot2] at rd
        exact hown'OfPg2 i row rd,
      fun ch hch => by
        obtain ⟨h1, h2, _, _, h5⟩ := hchTreeLift ch (hst12App ▸ List.mem_append_right _ hch)
        exact ⟨h1, h2, h5⟩⟩
  have hlnkU' : treePageLinked (h + 1) (u, st1) :=
    ⟨pageLinked_build _ _, fun ch hch => (hchTreeLift ch (hst12App ▸ List.mem_append_left _ hch)).2.2.1⟩
  have hlnkSib' : treePageLinked (h + 1) (sib, st2) :=
    ⟨pageLinked_build _ _, fun ch hch => (hchTreeLift ch (hst12App ▸ List.mem_append_right _ hch)).2.2.1⟩
  have hvalU' : treeValidKeys tag (h + 1) (u, st1) :=
    ⟨pageValidKeys_build _ _ (treeValidKeys_entry hvalA) (fun e0 he0 =>
        pageValidKeys_items hqVal e0 (hst12App ▸ List.mem_append_left _ (hst1Items.symm ▸ he0))),
      fun ch hch => (hchTreeLift ch (hst12App ▸ List.mem_append_left _ hch)).2.2.2.1⟩
  have hvalSib' : treeValidKeys tag (h + 1) (sib, st2) :=
    ⟨pageValidKeys_build _ _ (treeValidKeys_entry hvalB) (fun e0 he0 =>
        pageValidKeys_items hqVal e0 (hst12App ▸ List.mem_append_right _ (hst2Items.symm ▸ he0))),
      fun ch hch => (hchTreeLift ch (hst12App ▸ List.mem_append_right _ hch)).2.2.2.1⟩
  -- Permutations for `liveEq`, `liveDisj`, `growthNd`, `EventsOk`
  have hgrowPerm : (growthNodes (h + 1) b'.result).Perm
      (u :: sib :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++
        growthNodes h (.two a bChild))) := by
    rw [hb'Eq]; dsimp only [growthNodes, treeNodes]
    have hswap : (u :: (pageItems st1.dir).flatMap (fun c => treeNodes h c.data) ++
        sib :: (pageItems st2.dir).flatMap (fun c => treeNodes h c.data)).Perm
        (u :: sib :: ((pageItems st1.dir ++ pageItems st2.dir).flatMap (fun c => treeNodes h c.data))) := by
      rw [List.flatMap_append]
      exact List.Perm.cons u List.perm_middle
    have hpm : (pageItems st1.dir ++ pageItems st2.dir).Perm
        (focus.path.flatMap frameItems ++ [RecordKeys.entry h a, RecordKeys.entry h bChild]) := hst12App ▸ hqPermItems
    have hf := hpm.flatMap (f := fun c => treeNodes h c.data)
      (g := fun c => treeNodes h c.data) (fun _ _ => List.Perm.refl _)
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_assoc,
      entry_data_eq] at hf
    rw [List.flatMap_append] at hswap
    exact hswap.trans (List.Perm.cons u (List.Perm.cons sib hf))
  have hgrowthNd' : (growthNodes (h + 1) b'.result).Nodup := by
    rw [hgrowPerm.nodup_iff]
    refine List.nodup_cons.mpr ⟨fun hm0 => ?_, List.nodup_cons.mpr ⟨fun hm1 => ?_,
      List.nodup_append.mpr ⟨hndSibsUp.1, hm.growthNd, fun x hx1 y hy2 eq => ?_⟩⟩⟩
    · rcases List.mem_cons.mp hm0 with hEq | hSG
      · exact huNeSib hEq
      · rcases List.mem_append.mp hSG with h1 | h2
        · exact huNotSibsUp (List.mem_append_left _ h1)
        · exact hneU_g u h2 rfl
    · rcases List.mem_append.mp hm1 with h1 | h2
      · exact hsibNotLive (List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _
          (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ h1)))))
      · exact hsibNotLive (hlive_g sib h2)
    · exact Finset.disjoint_left.mp hm.liveDisj
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hx1)))
        (List.mem_toFinset.mpr (eq ▸ hy2))
  have hliveEq' : (sib :: liveNodes).toFinset = up.outsideNodes.toFinset ∪ (growthNodes (h + 1) b'.result).toFinset := by
    rw [List.toFinset_cons, hm.liveEq]
    ext v; simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, hgrowPerm.mem_iff,
      AscentPath.outsideNodes, List.mem_cons, List.mem_append]
    constructor
    · rintro (rfl | (((rfl | hS) | hU) | hG))
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr (.inl hS)))
      · exact .inl hU
      · exact .inr (.inr (.inr (.inr hG)))
    · rintro (hU | rfl | rfl | hS | hG)
      · exact .inr (.inl (.inr hU))
      · exact .inr (.inl (.inl (.inl rfl)))
      · exact .inl rfl
      · exact .inr (.inl (.inl (.inr hS)))
      · exact .inr (.inr hG)
  have hliveDisj' : Disjoint up.outsideNodes.toFinset (growthNodes (h + 1) b'.result).toFinset := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hvU := List.mem_toFinset.mp hv1
    have hvG := hgrowPerm.mem_iff.mp (List.mem_toFinset.mp hv2)
    rcases List.mem_cons.mp hvG with rfl | h1
    · exact hneU_up v hvU rfl
    · rcases List.mem_cons.mp h1 with rfl | hSG
      · exact hsibNotLive (hlive_up sib hvU)
      · rcases List.mem_append.mp hSG with hS | hG
        · exact hndSibsUp.2.2 v hS v hvU rfl
        · exact Finset.disjoint_left.mp hm.liveDisj
            (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hvU)))
            (List.mem_toFinset.mpr hG)
  have hmid' : MidNavRep S c' (Registry.Native.moreExtra e (.head sib))
      addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet' lineSet slot' (.ptr rSib) lineArW (sib :: nodeOrder) lineOrder db bounds
      (sib :: liveNodes) rootPar up b' extents' :=
    ⟨hst', by rw [hb'Eq]; exact ⟨hlnkU', hvalU', htreeU', hlnkSib', hvalSib', htreeSib'⟩,
      hancUp', List.nodup_cons.mpr ⟨hsibNotLive, hm.liveNd⟩, hliveEq', hliveDisj',
      hgrowthNd', hndSibsUp.2.1,
      fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hold
        · have hrl : rootPar < v := hm.rootParLt
          rw [hb'Eq]; exact ⟨by dsimp only; omega, by omega⟩
        · have hlf := hm.liveFresh v hold
          rw [hb'Eq]; exact ⟨by dsimp only [sib] at hlf ⊢; omega, hlf.2⟩,
      by have hrl : rootPar < fresh := hm.rootParLt; rw [hb'Eq]; dsimp only [sib]; omega⟩
  have hevsOk' : EventsOk (sib :: liveNodes) (growthNodes (h + 1) b'.result) rootPar (pathIsTop up)
      loExt' hiExt' tag tickets owned' b'.events.reverse := by
    rw [hb'Eq]; dsimp only; rw [List.reverse_cons]
    intro ev hev
    rcases List.mem_append.mp hev with hOld | hNew
    · obtain ⟨ho, hs, hp, vh, vl, kh, kl⟩ := hevsOk ev hOld
      have hpL : ev.parent ∈ liveNodes := hp.elim id (fun h => by cases h.1)
      refine ⟨hgrowPerm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ho))),
        hgrowPerm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hs))),
        .inl (List.mem_cons_of_mem _ hpL), vh, vl, ?_, ?_⟩
      · simp only [hiExt', Function.update_of_ne (hneSibLive _ (hlive_g _ ho))]
        exact kh.mono (hownUnchanged' _ (hlive_g _ ho) (hneU_g _ ho)).2.2.1
      · simp only [loExt', Function.update_of_ne (hneSibLive _ (hlive_g _ hs))]
        exact kl.mono (hownUnchanged' _ (hlive_g _ hs) (hneU_g _ hs)).2.1
    · simp only [List.mem_singleton] at hNew; subst hNew
      refine ⟨hgrowPerm.mem_iff.mpr List.mem_cons_self,
        hgrowPerm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self), ?_,
        pageValidKeys_high hvalU'.1, pageValidKeys_low hvalSib'.1, hnodeU'.hiKey, hnodeSib.loKey⟩
      cases up with
      | top => right; exact ⟨rfl, by simp, rfl⟩
      | step uPar _ _ _ _ _ => left; exact List.mem_cons_of_mem _ (hlive_up uPar List.mem_cons_self)
  -- Sizes, costs, registers
  have hs1Sz : s1.size = s.size := rfl
  have hs3Sz : s3.size = s.size := hs2Sz.trans hs1Sz
  have hs4Sz : s4.size ≤ s.size + S.spaceC + 9 := by
    have := run4.output_size; rw [hs3Sz] at this; exact this
  have hs5Sz : s5.size ≤ s.size + S.spaceC + 10 := by
    have := step5.output_size; omega
  have hcost1 : (ops [.assignment (.copy (embRep S (pR 0)) (nR S 0)),
           .assignment (.copy (embRep S (pR 2)) (nR S 1)),
           .assignment (.copy (embRep S (pR 1)) (nR S 7)),
           .assignment (.copy (embRep S (pR 3)) (nR S 8)),
           .read (nR S 15) 7 (nR S 12),
           .assignment (.constant 1 (nR S 2)),
           .assignment (.arithmetic .add (nR S 12) (nR S 2) (nR S 12)),
           .assignment (.arithmetic .sub (nR S 12) (nR S 9) (nR S 12)),
           .assignment (.copy (nR S 9) (nR S 2))] : Script (NavRegs S) 12).cost ≤ 18 := by simp [ops, Script.cost]
  have hcost3 : (ops [.read (nR S 7) 4 (nR S 0),
           .read (nR S 7) 5 (nR S 1),
           .assignment (.copy (nR S 7) (nR S 2)),
           .assignment (.copy (nR S 8) (nR S 3)),
           .assignment (.copy (nR S 12) (nR S 4))] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  have hcost6 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
           .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
  have htKeep : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      t.reg (nR S k) = s5.reg (nR S k) := fun k hk => by
    have h12 : k ≠ 12 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h13 : k ≠ 13 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [t, Store.put, nR_eq_iff, h12, h13]
  have ht11 : t.reg (nR S 11) = s4.reg (nR S 11) := (htKeep 11 (by simp)).trans (hs5Keep 11 (by simp))
  refine ⟨t, c', Registry.Native.moreExtra e (.head sib), addr', loExt', hiExt', pgSlot', owned',
    evRows', evAddrs ++ [pNew], resSet', slot', .ptr rSib, sib :: nodeOrder, sib :: liveNodes, _,
    hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩),
    by omega, hs5h, hdisR_E', hdisR_O', hdisE'_O', hdisE'_F, hdisO'_F, hevKeys', hevNd',
    by rw [htKeep 16 (by simp), htKeep 14 (by simp), hb'Eq]; dsimp only; rw [List.reverse_cons]; exact hevQ5,
    hevsOk', hmid', hiso', fun he => moreExtra_nil he _, ht11.symm ▸ hastkUp', hnf', hcap4, hcred4,
    (htKeep 5 (by simp)).trans ((hs5Keep 5 (by simp)).trans hs4_5),
    by simp [t, Store.put, nR_eq_iff], by simp [t, Store.put, sib],
    fun k hk => (htKeep k (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)).trans
      ((hs5Keep k (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)).trans
        (hs4KeepS k (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)))⟩

end PutAscendTwoSplit

/-! ### 5. `putAscendTwo S`: Complete Two-Child Ascent Repair Step -/

section PutAscendTwo
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Complete two-child ascent step (`b.result = .two a bChild`, `nR 13 ≠ .nil`):
allocates 2 temporary item cells (`aCell`, `bCell`), runs `repairTwo12` via `embRep S`,
hardware-`.release`s `aCell` and `bCell`, and dispatches between `putAscendTwoNoSplit S`
and `putAscendTwoSplit S`. -/
def putAscendTwo (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) (Barrier.allocReg (nR S 6))
  (.seq (nR S 17) (Barrier.allocReg (nR S 7))
  (.seq (nR S 17)
    ((ops [.write (nR S 6) 0 (nR S 12),
           .read (nR S 12) 5 (nR S 2),
           .write (nR S 6) 1 (nR S 2),
           .read (nR S 12) 6 (nR S 2),
           .write (nR S 6) 2 (nR S 2),
           .write (nR S 7) 0 (nR S 13),
           .read (nR S 13) 5 (nR S 2),
           .write (nR S 7) 1 (nR S 2),
           .read (nR S 13) 6 (nR S 2),
           .write (nR S 7) 2 (nR S 2),
           .assignment (.copy (nR S 0) (embRep S (pR 0))),
           .assignment (.copy (nR S 1) (embRep S (pR 2))),
           .read (nR S 15) 4 (embRep S (pR 15)),
           .assignment (.copy (nR S 19) (embRep S (pR 19))),
           .read (nR S 15) 0 (embRep S (sR 0)),
           .assignment (.copy (nR S 6) (embRep S (sR 2))),
           .assignment (.copy (nR S 7) (embRep S (sR 3))),
           .assignment (.copy (nR S 9) (embRep S (sR 4))),
           .read (nR S 15) 7 (embRep S (sR 5))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program repairTwo12 (embRep S))
  (.seq (nR S 17) (Barrier.freeReg (nR S 6))
  (.seq (nR S 17) (Barrier.freeReg (nR S 7))
    (.branch (.equal (embRep S (pR 1)) (nR S 19))
      (putAscendTwoNoSplit S)
      (putAscendTwoSplit S)))))))

theorem putAscendTwo_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned pgStkRows restStkRows
      evRows frame resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {rootPar g h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)} {focus : RecordKeys.Page.Focus (RecordKeys.Tree h)}
    {hcur : focus.entry.data = cur} {hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir}
    {up : AscentPath (h + 1) (u, st) hRoot tRoot}
    {a bChild : RecordKeys.Tree h} {evs : List RecordKeys.Event} {evAddrs : List ℕ}
    {fresh : ℕ} {extents : ℕ → RecordKeys.Site}
    {tipNd : ℕ} {tipSet : Finset ℕ} {pgStkW : Word} {pgStkAddrs : List ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = pgStkRows ∪ (restStkRows ∪ (evRows ∪ (owned ∪ frame))))
    (hdisPS_R : pgStkRows.Disjoint restStkRows) (hdisPS_E : pgStkRows.Disjoint evRows)
    (hdisPS_O : pgStkRows.Disjoint owned) (hdisPS_F : pgStkRows.Disjoint frame)
    (hdisR_E : restStkRows.Disjoint evRows) (hdisR_O : restStkRows.Disjoint owned) (hdisR_F : restStkRows.Disjoint frame)
    (hdisE_O : evRows.Disjoint owned) (hdisE_F : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hpgStkKeys : pgStkRows.keys = pgStkAddrs.toFinset)
    (htip : PageTree (fun ch => addr (nodeId h ch)) tickets (pgSlot u).rows (.tip focus.entry) tipNd tipSet)
    (hpgStk : SeekStack (fun ch => addr (nodeId h ch)) tickets (pgSlot u).rows pgStkRows
      tipNd tipSet (.tip focus.entry) pgStkW pgStkAddrs focus.path (pgSlot u).root (pgSlot u).arenaList.toFinset)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevQ : EventQueue c loExt hiExt evRows false (s.reg (nR S 16)) (s.reg (nR S 14)) evs.reverse evAddrs)
    (hevsOk : EventsOk liveNodes (growthNodes h (.two a bChild)) rootPar false loExt hiExt tag tickets owned evs.reverse)
    (hm : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (.step u st focus hcur hclose up) ⟨.two a bChild, evs, fresh⟩ extents)
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (hastkUp : AscentStack addr pgSlot tickets restStkRows (s.reg (nR S 11)) up)
    (hg1 : 1 ≤ g)
    (r0 : s.reg (nR S 0) = .ptr tipNd) (r1 : s.reg (nR S 1) = pgStkW)
    (r5 : s.reg (nR S 5) = nodeArW) (r9 : s.reg (nR S 9) = .scalar (g : ℝ))
    (r12 : s.reg (nR S 12) = .ptr (addr (nodeId h a)))
    (r13 : s.reg (nR S 13) = .ptr (addr (nodeId h bChild)))
    (r15 : s.reg (nR S 15) = .ptr (addr u)) (r19 : s.reg (nR S 19) = .nil) :
    let rep := st.repair g focus (.two (RecordKeys.entry h a) (RecordKeys.entry h bChild))
    let b' := RecordKeys.attach u (up.parentOf rootPar) ⟨.two a bChild, evs, fresh⟩ rep.ret
    let ws1 := RecordKeys.writeRoots (h + 1) b'.result []
    let pend' : Bool := match rep.ret with | .one _ => false | .two _ _ => pathIsTop up
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' evRows' : Rows 12)
      (evAddrs' : List ℕ) (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (nodeArW' : Word)
      (nodeOrder' liveNodes' : List ℕ) (work : ℕ),
      (putAscendTwo S).Runs s t work (s.size + 18 * (st.arity + 1) + S.spaceC + 26) ∧
      work ≤ (S.rate + 1400) * rep.time ∧
      t.heap = restStkRows ∪ (evRows' ∪ (owned' ∪ frame)) ∧
      restStkRows.Disjoint evRows' ∧ restStkRows.Disjoint owned' ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧ owned'.Disjoint frame ∧
      evRows'.keys = evAddrs'.toFinset ∧ evAddrs'.Nodup ∧
      EventQueue c' loExt' hiExt' evRows' pend' (t.reg (nR S 16)) (t.reg (nR S 14))
        b'.events.reverse evAddrs' ∧
      EventsOk liveNodes' (growthNodes (h + 1) b'.result) rootPar pend'
        loExt' hiExt' tag tickets owned' b'.events.reverse ∧
      MidNavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' nodeArW' lineArW nodeOrder' lineOrder db bounds liveNodes' rootPar
        up b' (RecordKeys.publish extents ws1) ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' liveNodes' ∧
      ((∀ k ref i, e k ref i = .nil) → ∀ k ref i, e' k ref i = .nil) ∧
      AscentStack addr' pgSlot' tickets restStkRows (t.reg (nR S 11)) up ∧
      nonFleet owned resSet slot + 8 ≤ nonFleet owned' resSet' slot' ∧
      fleetCap resSet slot ≤ fleetCap resSet' slot' ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧
      (match b'.result with
       | .one x1 => t.reg (nR S 12) = .ptr (addr' (nodeId (h + 1) x1)) ∧ t.reg (nR S 13) = .nil
       | .two x1 x2 => t.reg (nR S 12) = .ptr (addr' (nodeId (h + 1) x1)) ∧ t.reg (nR S 13) = .ptr (addr' (nodeId (h + 1) x2))) ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  intro rep b' ws1 pend'
  obtain ⟨_, _, htA, _, _, htB⟩ := hm.growthOk
  obtain ⟨hnU, harU, _, _, _, hpgAtU, hpgSubU, _, _⟩ := hm.ancOk
  have huOut : u ∈ (AscentPath.step u st focus hcur hclose up).outsideNodes := List.mem_cons_self
  have huLive : u ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr huOut))
  have haLive : nodeId h a ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_right _
    (List.mem_toFinset.mpr (List.mem_append_left _ (nodeId_mem_treeNodes h a))))
  have hbLive : nodeId h bChild ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_right _
    (List.mem_toFinset.mpr (List.mem_append_right _ (nodeId_mem_treeNodes h bChild))))
  obtain ⟨_, _, _, hnA⟩ := treeAt12_root_node htA
  obtain ⟨_, _, _, hnB⟩ := treeAt12_root_node htB
  obtain ⟨aRow0, haRd, _, _, _, ha5, ha6, _, _, _, _⟩ := hnA.hdr
  obtain ⟨bRow0, hbRd, _, _, _, hb5, hb6, _, _, _, _⟩ := hnB.hdr
  obtain ⟨uRow0, huRd, hu0, _, hu4, _, _, hu7, _, _, _⟩ := hnU.hdr
  -- Steps 1 & 2: allocate fresh `aCell` (`nR 6`) and `bCell` (`nR 7`)
  let aCell := s.heap.keys.sup Nat.succ
  have haFresh : aCell ∉ s.heap.keys := fun hm0 => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm0)
  let s1 : Store (NavRegs S) 12 := ⟨Function.update s.reg (nR S 6) (.ptr aCell), s.heap.insert aCell (fun _ => .nil)⟩
  have step1 : (Barrier.allocReg (nR S 6)).Runs s s1 1 (s.size + 1) := Barrier.allocReg_runs s (nR S 6)
  have hs1Sz : s1.size = s.size + 1 := by
    show (s.heap.insert aCell _).keys.card = s.heap.keys.card + 1
    rw [rows_keys_insert, Finset.card_insert_of_notMem haFresh]
  let bCell := s1.heap.keys.sup Nat.succ
  have hbFresh1 : bCell ∉ s1.heap.keys := fun hm0 => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm0)
  have hbNeA : bCell ≠ aCell := fun eq => hbFresh1 (eq ▸ by show aCell ∈ (s.heap.insert aCell _).keys; rw [rows_keys_insert]; exact Finset.mem_insert_self ..)
  have hbFresh : bCell ∉ s.heap.keys := fun hm0 => hbFresh1 (by show bCell ∈ (s.heap.insert aCell _).keys; rw [rows_keys_insert]; exact Finset.mem_insert_of_mem hm0)
  let s2 : Store (NavRegs S) 12 := ⟨Function.update s1.reg (nR S 7) (.ptr bCell), s1.heap.insert bCell (fun _ => .nil)⟩
  have step2 : (Barrier.allocReg (nR S 7)).Runs s1 s2 1 (s1.size + 1) := Barrier.allocReg_runs s1 (nR S 7)
  have hs2Sz : s2.size = s.size + 2 := by
    show (s1.heap.insert bCell _).keys.card = s.heap.keys.card + 2
    rw [rows_keys_insert, Finset.card_insert_of_notMem hbFresh1]; exact congrArg (· + 1) hs1Sz
  -- Step 3: write `aCell[0..2]`, `bCell[0..2]` and populate `embRep S`
  have hOInS : ∀ x r, owned.lookup x = some r → s.heap.lookup x = some r := fun x r rd => by
    have hm0 := Finmap.mem_of_lookup_eq_some rd
    rw [hheap, Finmap.lookup_union_right (fun m => hdisPS_O x m hm0),
      Finmap.lookup_union_right (fun m => hdisR_O x m hm0),
      Finmap.lookup_union_right (fun m => hdisE_O x m hm0), Finmap.lookup_union_left hm0, rd]
  have hOInAB : ∀ rA rB x r, owned.lookup x = some r →
      ((s.heap.insert aCell rA).insert bCell rB).lookup x = some r := fun rA rB x r rd => by
    have hxS : x ∈ s.heap.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some (hOInS x r rd))
    have hneB : x ≠ bCell := fun eq => hbFresh (eq ▸ hxS)
    have hneA : x ≠ aCell := fun eq => haFresh (eq ▸ hxS)
    rw [Finmap.lookup_insert_of_ne _ hneB, Finmap.lookup_insert_of_ne _ hneA, hOInS x r rd]
  let aRowC : Fin 12 → Word :=
    Function.update (Function.update (Function.update (fun _ => .nil) 0 (.ptr (addr (nodeId h a)))) 1
      (.ptr (loExt (nodeId h a)))) 2 (.ptr (hiExt (nodeId h a)))
  let bRowC : Fin 12 → Word :=
    Function.update (Function.update (Function.update (fun _ => .nil) 0 (.ptr (addr (nodeId h bChild)))) 1
      (.ptr (loExt (nodeId h bChild)))) 2 (.ptr (hiExt (nodeId h bChild)))
  let reg3 : Fin (NavRegs S) → Word :=
    (((((((((Function.update s2.reg (nR S 2) (.ptr (hiExt (nodeId h bChild))))
      |> fun r => Function.update r (embRep S (pR 0)) (.ptr tipNd))
      |> fun r => Function.update r (embRep S (pR 2)) pgStkW)
      |> fun r => Function.update r (embRep S (pR 15)) (pgSlot u).arenaW)
      |> fun r => Function.update r (embRep S (pR 19)) .nil)
      |> fun r => Function.update r (embRep S (sR 0)) (.ptr (pgSlot u).root))
      |> fun r => Function.update r (embRep S (sR 2)) (.ptr aCell))
      |> fun r => Function.update r (embRep S (sR 3)) (.ptr bCell))
      |> fun r => Function.update r (embRep S (sR 4)) (.scalar (g : ℝ)))
      |> fun r => Function.update r (embRep S (sR 5)) (.scalar (st.arity : ℝ))
  let s3 : Store (NavRegs S) 12 := ⟨reg3, (s.heap.insert aCell aRowC).insert bCell bRowC⟩
  have hev3 : (ops [.write (nR S 6) 0 (nR S 12),
           .read (nR S 12) 5 (nR S 2),
           .write (nR S 6) 1 (nR S 2),
           .read (nR S 12) 6 (nR S 2),
           .write (nR S 6) 2 (nR S 2),
           .write (nR S 7) 0 (nR S 13),
           .read (nR S 13) 5 (nR S 2),
           .write (nR S 7) 1 (nR S 2),
           .read (nR S 13) 6 (nR S 2),
           .write (nR S 7) 2 (nR S 2),
           .assignment (.copy (nR S 0) (embRep S (pR 0))),
           .assignment (.copy (nR S 1) (embRep S (pR 2))),
           .read (nR S 15) 4 (embRep S (pR 15)),
           .assignment (.copy (nR S 19) (embRep S (pR 19))),
           .read (nR S 15) 0 (embRep S (sR 0)),
           .assignment (.copy (nR S 6) (embRep S (sR 2))),
           .assignment (.copy (nR S 7) (embRep S (sR 3))),
           .assignment (.copy (nR S 9) (embRep S (sR 4))),
           .read (nR S 15) 7 (embRep S (sR 5))] : Script (NavRegs S) 12).exec s2 = some s3 := by
    have hinsComm : ∀ (h0 : Rows 12) rA rB, (h0.insert aCell rA).insert bCell rB = (h0.insert bCell rB).insert aCell rA := fun h0 rA rB => by
      apply Finmap.ext_lookup; intro x
      by_cases hxb : x = bCell
      · subst hxb; rw [Finmap.lookup_insert, Finmap.lookup_insert_of_ne _ hbNeA, Finmap.lookup_insert]
      · by_cases hxa : x = aCell
        · subst hxa; rw [Finmap.lookup_insert_of_ne _ hbNeA.symm, Finmap.lookup_insert, Finmap.lookup_insert]
        · rw [Finmap.lookup_insert_of_ne _ hxb, Finmap.lookup_insert_of_ne _ hxa,
            Finmap.lookup_insert_of_ne _ hxa, Finmap.lookup_insert_of_ne _ hxb]
    have hA_in : ∀ rA rB, ((s.heap.insert aCell rA).insert bCell rB).lookup aCell = some rA := fun rA rB => by
      rw [Finmap.lookup_insert_of_ne _ hbNeA.symm, Finmap.lookup_insert]
    have hwriteA : ∀ rA rA' rB, ((s.heap.insert aCell rA).insert bCell rB).insert aCell rA' =
        (s.heap.insert aCell rA').insert bCell rB := fun rA rA' rB => by
      rw [hinsComm, Finmap.insert_insert, ← hinsComm]
    simp only [ops, Script.exec, Atom.exec, Assignment.eval, Store.put]
    simp [s2, s1, nR_eq_iff, r0, r1, r9, r12, r13, r15, r19, nR_ne_embRep,
      hA_in, hwriteA, hOInAB _ _ _ _ haRd, ha5, ha6, hOInAB _ _ _ _ hbRd, hb5, hb6,
      hOInAB _ _ _ _ huRd, hu0, hu4, hu7, aRowC, bRowC, s3]
    funext k
    by_cases h : k ∈ ({embRep S (sR 5), embRep S (sR 4), embRep S (sR 3), embRep S (sR 2), embRep S (sR 0),
        embRep S (pR 19), embRep S (pR 15), embRep S (pR 2), embRep S (pR 0), nR S 2} : Finset (Fin (NavRegs S)))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [reg3, s2, s1, (embRep S).injective.eq_iff, pR_eq_iff, sR_eq_iff, pR_ne_sR, nR_ne_embRep]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
      simp [reg3, s2, s1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
  have step3 := ((ops _).sound (nR S 17) hev3).1
  have hs3Sz : s3.size = s.size + 2 := by
    show ((s.heap.insert aCell aRowC).insert bCell bRowC).keys.card = s.heap.keys.card + 2
    rw [rows_keys_insert, rows_keys_insert, Finset.card_insert_of_notMem (by
      intro hm0; rw [Finset.mem_insert] at hm0; exact hm0.elim hbNeA hbFresh),
      Finset.card_insert_of_notMem haFresh]
  -- Step 4: `repairTwo12` via `embRep S`
  let pgU := (pgSlot u).rows
  let ownedRest := dropKeys owned pgU.keys
  obtain ⟨hownSplit, hdisPgRest, htkRest, hrestNode3, _, _, _, _⟩ := hm.inv.split_nodePage huLive hpgSubU
  have hpgSubOwn : ∀ x, x ∈ pgU → x ∈ owned := fun x hx =>
    Finmap.mem_of_lookup_eq_some (hpgSubU x _ (Finmap.mem_iff.mp hx).choose_spec)
  have hrestSubOwn : ∀ x, x ∈ ownedRest → x ∈ owned := fun x hx =>
    Finmap.mem_keys.mp (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr hx)).1
  let abRows : Rows 12 := Finmap.singleton bCell bRowC ∪ Finmap.singleton aCell aRowC
  let baseRestFrame : Rows 12 := restStkRows ∪ (evRows ∪ (ownedRest ∪ frame))
  let frameRep : Rows 12 := abRows ∪ baseRestFrame
  have habNotS : ∀ x, x ∈ abRows → x ∉ s.heap := fun x hx hm0 => by
    rcases Finmap.mem_union.mp hx with h1 | h2
    · exact hbFresh (Finmap.mem_keys.mpr ((mem_singleton_eq h1) ▸ hm0))
    · exact haFresh (Finmap.mem_keys.mpr ((mem_singleton_eq h2) ▸ hm0))
  have hdisPS_Pg : pgStkRows.Disjoint pgU := fun x h1 h2 => hdisPS_O x h1 (hpgSubOwn x h2)
  have hdisPS_FR : pgStkRows.Disjoint frameRep := fun x h1 h2 => by
    rcases Finmap.mem_union.mp h2 with hAB | hBF
    · exact habNotS x hAB (hheap ▸ Finmap.mem_union.mpr (.inl h1))
    · rcases Finmap.mem_union.mp hBF with hR | h3
      · exact hdisPS_R x h1 hR
      · rcases Finmap.mem_union.mp h3 with hE | h4
        · exact hdisPS_E x h1 hE
        · rcases Finmap.mem_union.mp h4 with hO | hF
          · exact hdisPS_O x h1 (hrestSubOwn x hO)
          · exact hdisPS_F x h1 hF
  have hdisPg_FR : pgU.Disjoint frameRep := fun x h1 h2 => by
    rcases Finmap.mem_union.mp h2 with hAB | hBF
    · exact habNotS x hAB (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (hpgSubOwn x h1)))))))))
    · rcases Finmap.mem_union.mp hBF with hR | h3
      · exact hdisR_O x hR (hpgSubOwn x h1)
      · rcases Finmap.mem_union.mp h3 with hE | h4
        · exact hdisE_O x hE (hpgSubOwn x h1)
        · rcases Finmap.mem_union.mp h4 with hO | hF
          · exact hdisPgRest x h1 hO
          · exact hdisOF x (hpgSubOwn x h1) hF
  have hs3HeapRep : s3.heap = pgStkRows ∪ (pgU ∪ frameRep) := by
    change (s.heap.insert aCell aRowC).insert bCell bRowC = _
    apply Finmap.ext_lookup; intro x
    by_cases hxb : x = bCell
    · subst hxb
      have hnbS : bCell ∉ s.heap := fun m => hbFresh (Finmap.mem_keys.mpr m)
      have hnbPS : bCell ∉ pgStkRows := fun m => hnbS (hheap ▸ Finmap.mem_union.mpr (.inl m))
      have hnbPg : bCell ∉ pgU := fun m => hnbS (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (hpgSubOwn _ m)))))))))
      rw [Finmap.lookup_insert, Finmap.lookup_union_right hnbPS, Finmap.lookup_union_right hnbPg,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)))),
        Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)), Finmap.lookup_singleton_eq]
    · by_cases hxa : x = aCell
      · subst hxa
        have hnaS : aCell ∉ s.heap := fun m => haFresh (Finmap.mem_keys.mpr m)
        have hnaPS : aCell ∉ pgStkRows := fun m => hnaS (hheap ▸ Finmap.mem_union.mpr (.inl m))
        have hnaPg : aCell ∉ pgU := fun m => hnaS (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (hpgSubOwn _ m)))))))))
        have hnaB : aCell ∉ (Finmap.singleton bCell bRowC : Rows 12) := fun m => hbNeA.symm (mem_singleton_eq m)
        rw [Finmap.lookup_insert_of_ne _ hbNeA.symm, Finmap.lookup_insert,
          Finmap.lookup_union_right hnaPS, Finmap.lookup_union_right hnaPg,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)))),
          Finmap.lookup_union_right hnaB, Finmap.lookup_singleton_eq]
      · rw [Finmap.lookup_insert_of_ne _ hxb, Finmap.lookup_insert_of_ne _ hxa]
        have hxNotAB : x ∉ abRows := fun m => (Finmap.mem_union.mp m).elim
          (fun m1 => hxb (mem_singleton_eq m1)) (fun m2 => hxa (mem_singleton_eq m2))
        rw [hheap, hownSplit]
        by_cases hps : x ∈ pgStkRows
        · rw [Finmap.lookup_union_left hps, Finmap.lookup_union_left hps]
        · rw [Finmap.lookup_union_right hps, Finmap.lookup_union_right hps]
          by_cases hpg : x ∈ pgU
          · have hnr : x ∉ restStkRows := fun m => hdisR_O x m (hpgSubOwn x hpg)
            have hne : x ∉ evRows := fun m => hdisE_O x m (hpgSubOwn x hpg)
            rw [Finmap.lookup_union_right hnr, Finmap.lookup_union_right hne,
              Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hpg)), Finmap.lookup_union_left hpg,
              Finmap.lookup_union_left hpg]
          · rw [Finmap.lookup_union_right hpg, Finmap.lookup_union_right hxNotAB]
            by_cases hr : x ∈ restStkRows
            · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
            · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
              by_cases he : x ∈ evRows
              · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
              · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he]
                by_cases hro : x ∈ ownedRest
                · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hro)), Finmap.lookup_union_right hpg,
                    Finmap.lookup_union_left hro]
                · have hno : x ∉ pgU ∪ ownedRest := fun m => (Finmap.mem_union.mp m).elim hpg hro
                  rw [Finmap.lookup_union_right hno, Finmap.lookup_union_right hro]
  have hRestInFR : ∀ x r, ownedRest.lookup x = some r → frameRep.lookup x = some r := fun x r rd => by
    have hmem := Finmap.mem_of_lookup_eq_some rd
    have hxO := hrestSubOwn x hmem
    have hnotAB : x ∉ abRows := fun m => habNotS x m
      (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hxO))))))))
    rw [Finmap.lookup_union_right hnotAB,
      Finmap.lookup_union_right (fun m => hdisR_O x m hxO),
      Finmap.lookup_union_right (fun m => hdisE_O x m hxO),
      Finmap.lookup_union_left hmem, rd]
  have htkFR : ∀ i r, tickets.lookup i = some r → frameRep.lookup i = some r := fun i r rd =>
    hRestInFR i r (htkRest i r rd)
  have haCellFR : frameRep.lookup aCell = some aRowC := by
    have hnaB : aCell ∉ (Finmap.singleton bCell bRowC : Rows 12) := fun m => hbNeA.symm (mem_singleton_eq m)
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)))),
      Finmap.lookup_union_right hnaB, Finmap.lookup_singleton_eq]
  have hbCellFR : frameRep.lookup bCell = some bRowC := by
    rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..)), Finmap.lookup_singleton_eq]
  have haLoFR : KeyOwned12 tickets frameRep (loExt (nodeId h a)) (RecordKeys.entry h a).lo := by
    have ⟨_, rd, _⟩ := hnA.loKey
    have h1 := (hrestNode3 (nodeId h a) haLive).2.1.trans rd
    exact hnA.loKey.mono ((hRestInFR _ _ h1).trans rd.symm)
  have haHiFR : KeyOwned12 tickets frameRep (hiExt (nodeId h a)) (RecordKeys.entry h a).hi := by
    have ⟨_, rd, _⟩ := hnA.hiKey
    have h1 := (hrestNode3 (nodeId h a) haLive).2.2.trans rd
    exact hnA.hiKey.mono ((hRestInFR _ _ h1).trans rd.symm)
  have hbLoFR : KeyOwned12 tickets frameRep (loExt (nodeId h bChild)) (RecordKeys.entry h bChild).lo := by
    have ⟨_, rd, _⟩ := hnB.loKey
    have h1 := (hrestNode3 (nodeId h bChild) hbLive).2.1.trans rd
    exact hnB.loKey.mono ((hRestInFR _ _ h1).trans rd.symm)
  have hbHiFR : KeyOwned12 tickets frameRep (hiExt (nodeId h bChild)) (RecordKeys.entry h bChild).hi := by
    have ⟨_, rd, _⟩ := hnB.hiKey
    have h1 := (hrestNode3 (nodeId h bChild) hbLive).2.2.trans rd
    exact hnB.hiKey.mono ((hRestInFR _ _ h1).trans rd.symm)
  obtain ⟨t4Sub, run4Sub, hrep4⟩ :=
    repairTwo12_runs (a := RecordKeys.entry h a) (b := RecordKeys.entry h bChild)
      ⟨s3.reg ∘ embRep S, s3.heap⟩ hs3HeapRep hdisPS_Pg hdisPS_FR hdisPg_FR hpgStkKeys htkFR
      hpgAtU htip hpgStk hclose harU hg1
      haCellFR (by simp [aRowC, entry_data_eq]) (by simp [aRowC]) (by simp [aRowC]) haLoFR haHiFR
      hbCellFR (by simp [bRowC, entry_data_eq]) (by simp [bRowC]) (by simp [bRowC]) hbLoFR hbHiFR
      (by simp [s3, reg3, (embRep S).injective.eq_iff, pR_eq_iff, pR_ne_sR])
      (by simp [s3, reg3, (embRep S).injective.eq_iff, pR_eq_iff, pR_ne_sR])
      (by simp [s3, reg3, (embRep S).injective.eq_iff, pR_eq_iff, pR_ne_sR])
      (by simp [s3, reg3, (embRep S).injective.eq_iff, pR_ne_sR])
      (by simp [s3, reg3, (embRep S).injective.eq_iff, sR_eq_iff])
      (by simp [s3, reg3, (embRep S).injective.eq_iff, sR_eq_iff])
      (by simp [s3, reg3, (embRep S).injective.eq_iff, sR_eq_iff])
      (by simp [s3, reg3, (embRep S).injective.eq_iff, sR_eq_iff])
      (by simp [s3, reg3])
  obtain ⟨s4, step4, hs4h, hs4Emb, hs4Out⟩ := regMap_emb_runs repairTwo12 (embRep S) s3 run4Sub
  have hs4_nR : ∀ k : Fin 20, s4.reg (nR S k) = s3.reg (nR S k) := fun k =>
    hs4Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embRep S k j hj.symm)
  have hs4KeepS : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      s4.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    rw [hs4_nR k]
    have hne : k ≠ 2 ∧ k ≠ 6 ∧ k ≠ 7 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [s3, reg3, s2, s1, nR_ne_embRep, nR_eq_iff, hne.1, hne.2.1, hne.2.2]
  have hs4_6 : s4.reg (nR S 6) = .ptr aCell := by
    rw [hs4_nR 6]; simp [s3, reg3, s2, s1, nR_ne_embRep, nR_eq_iff]
  have hs4_7 : s4.reg (nR S 7) = .ptr bCell := by
    rw [hs4_nR 7]; simp [s3, reg3, s2, s1, nR_ne_embRep, nR_eq_iff]
  -- Steps 5 & 6: hardware-`.release` `aCell` (`nR 6`) and `bCell` (`nR 7`), then branch on `st.arity < 2 * g`
  have hsub3Sz : (Store.mk (s3.reg ∘ embRep S) s3.heap).size = s.size + 2 := hs3Sz
  have hrepTime := store_repair_time_two_ge g st focus (RecordKeys.entry h a) (RecordKeys.entry h bChild) hclose harU
  have hcost3 : (ops [.write (nR S 6) 0 (nR S 12),
           .read (nR S 12) 5 (nR S 2),
           .write (nR S 6) 1 (nR S 2),
           .read (nR S 12) 6 (nR S 2),
           .write (nR S 6) 2 (nR S 2),
           .write (nR S 7) 0 (nR S 13),
           .read (nR S 13) 5 (nR S 2),
           .write (nR S 7) 1 (nR S 2),
           .read (nR S 13) 6 (nR S 2),
           .write (nR S 7) 2 (nR S 2),
           .assignment (.copy (nR S 0) (embRep S (pR 0))),
           .assignment (.copy (nR S 1) (embRep S (pR 2))),
           .read (nR S 15) 4 (embRep S (pR 15)),
           .assignment (.copy (nR S 19) (embRep S (pR 19))),
           .read (nR S 15) 0 (embRep S (sR 0)),
           .assignment (.copy (nR S 6) (embRep S (sR 2))),
           .assignment (.copy (nR S 7) (embRep S (sR 3))),
           .assignment (.copy (nR S 9) (embRep S (sR 4))),
           .read (nR S 15) 7 (embRep S (sR 5))] : Script (NavRegs S) 12).cost ≤ 38 := by simp [ops, Script.cost]
  -- Helper: erasing `aCell` and `bCell` from `extra ∪ frameRep` yields `extra ∪ baseRestFrame`
  have heraseAB : ∀ (extra : Rows 12), extra.Disjoint frameRep →
      ((extra ∪ frameRep).erase aCell).erase bCell = extra ∪ baseRestFrame := fun extra hdis => by
    apply Finmap.ext_lookup; intro x
    by_cases hxb : x = bCell
    · subst hxb
      have hnbE : bCell ∉ extra := fun m => hdis _ m (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..))))))
      have hnbB : bCell ∉ baseRestFrame := fun m => by
        rcases Finmap.mem_union.mp m with hR | h1
        · exact hbFresh (Finmap.mem_keys.mpr (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hR)))))
        · rcases Finmap.mem_union.mp h1 with hE | h2
          · exact hbFresh (Finmap.mem_keys.mpr (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hE)))))))
          · rcases Finmap.mem_union.mp h2 with hO | hF
            · exact hbFresh (Finmap.mem_keys.mpr (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (hrestSubOwn _ hO))))))))))
            · exact hbFresh (Finmap.mem_keys.mpr (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hF)))))))))
      rw [Finmap.lookup_erase, Finmap.lookup_union_right hnbE, Finmap.lookup_eq_none.mpr hnbB]
    · by_cases hxa : x = aCell
      · subst hxa
        have hnaE : aCell ∉ extra := fun m => hdis _ m (Finmap.mem_union.mpr (.inl (Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some (Finmap.lookup_singleton_eq ..))))))
        have hnaB : aCell ∉ baseRestFrame := fun m => by
          rcases Finmap.mem_union.mp m with hR | h1
          · exact haFresh (Finmap.mem_keys.mpr (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hR)))))
          · rcases Finmap.mem_union.mp h1 with hE | h2
            · exact haFresh (Finmap.mem_keys.mpr (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hE)))))))
            · rcases Finmap.mem_union.mp h2 with hO | hF
              · exact haFresh (Finmap.mem_keys.mpr (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl (hrestSubOwn _ hO))))))))))
              · exact haFresh (Finmap.mem_keys.mpr (hheap ▸ Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hF)))))))))
        rw [Finmap.lookup_erase_ne hbNeA.symm, Finmap.lookup_erase, Finmap.lookup_union_right hnaE, Finmap.lookup_eq_none.mpr hnaB]
      · have hxNotAB : x ∉ abRows := fun m => (Finmap.mem_union.mp m).elim
          (fun m1 => hxb (mem_singleton_eq m1)) (fun m2 => hxa (mem_singleton_eq m2))
        rw [Finmap.lookup_erase_ne hxb, Finmap.lookup_erase_ne hxa]
        by_cases hxE : x ∈ extra
        · rw [Finmap.lookup_union_left hxE, Finmap.lookup_union_left hxE]
        · rw [Finmap.lookup_union_right hxE, Finmap.lookup_union_right hxE, Finmap.lookup_union_right hxNotAB]
  -- Case split on `st.arity < 2 * g`
  by_cases hlt : st.arity < 2 * g
  · -- No-split branch (`.one st1`)
    have hrepEq : rep.ret = .one ⟨st.arity + 1, (RecordKeys.Page.build (RecordKeys.entry h a)
        (RecordKeys.Page.collect (RecordKeys.Page.close focus.path
          (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret []).ret).ret⟩ := by
      simp [rep, RecordKeys.Store.repair, RecordKeys.Store.pack, hlt]
    rw [hrepEq] at hrep4
    obtain ⟨pg1, r1, a1, ht4h, hdisP1_FR, ht4_p0, ht4_p1, hpg1At, _⟩ := hrep4
    have haLive4 : aCell ∈ s4.heap := by
      rw [hs4h, ht4h]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some haCellFR))
    let s5 : Store (NavRegs S) 12 := ⟨s4.reg, s4.heap.erase aCell⟩
    have step5 : (Barrier.freeReg (nR S 6)).Runs s4 s5 1 s4.size := Barrier.freeReg_runs s4 (nR S 6) hs4_6 haLive4
    have hbLive5 : bCell ∈ s5.heap := by
      show bCell ∈ s4.heap.erase aCell
      rw [Finmap.mem_erase]; refine ⟨hbNeA, ?_⟩
      rw [hs4h, ht4h]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some hbCellFR))
    let s6 : Store (NavRegs S) 12 := ⟨s4.reg, s5.heap.erase bCell⟩
    have step6 : (Barrier.freeReg (nR S 7)).Runs s5 s6 1 s5.size := Barrier.freeReg_runs s5 (nR S 7) hs4_7 hbLive5
    have hs6h : s6.heap = pg1 ∪ baseRestFrame := by
      change (s4.heap.erase aCell).erase bCell = _; rw [hs4h, ht4h]; exact heraseAB pg1 hdisP1_FR
    have hdisP1_BR : pg1.Disjoint baseRestFrame := (rows_disj_union_right.mp hdisP1_FR).2
    have hdisP1_R : pg1.Disjoint restStkRows := (rows_disj_union_right.mp hdisP1_BR).1
    have hdisP1_E : pg1.Disjoint evRows := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP1_BR).2).1
    have hdisP1_Rest : pg1.Disjoint ownedRest := (rows_disj_union_right.mp (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP1_BR).2).2).1
    have hdisP1_F : pg1.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP1_BR).2).2).2
    have hbr : (Comparison.equal (embRep S (pR 1)) (nR S 19)).target s6 = some true := by
      simp [Comparison.target, s6, hs4Emb (pR 1), ht4_p1, hs4KeepS 19 (by simp), r19]
    obtain ⟨t, pgSlot', owned', w7, step7, hw7, hth, hdisR_O', hdisE_O', hdisO'_F,
        hmid', hiso', hevsOk', hpgOut, hnf', ht12, ht13, htKeep⟩ :=
      putAscendTwoNoSplit_runs S s6 hs6h hdisP1_R hdisP1_E hdisP1_Rest hdisP1_F
        hdisR_O hdisE_O hdisOF hm hiso hevsOk hpg1At
        ((hs4Emb (pR 0)).trans ht4_p0) (hs4Emb (pR 2)) ((hs4KeepS 15 (by simp)).trans r15)
    have htot : (putAscendTwo S).Runs s t _ _ :=
      Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2
      (Routine.seq_runs (nR S 17) step3
      (Routine.seq_runs (nR S 17) step4
      (Routine.seq_runs (nR S 17) step5
      (Routine.seq_runs (nR S 17) step6 (Routine.branch_runs hbr step7))))))
    have hs4Sz : s4.size ≤ s.size + 18 * (st.arity + 1) + 22 := by
      have := step4.output_size; rw [hsub3Sz] at this; omega
    have hs5Sz : s5.size ≤ s4.size := step5.output_size
    have hs6Sz : s6.size ≤ s4.size := step6.output_size.trans hs5Sz
    have ht11 : t.reg (nR S 11) = s.reg (nR S 11) := (htKeep 11 (by simp)).trans (hs4KeepS 11 (by simp))
    have ht14 : t.reg (nR S 14) = s.reg (nR S 14) := (htKeep 14 (by simp)).trans (hs4KeepS 14 (by simp))
    have ht16 : t.reg (nR S 16) = s.reg (nR S 16) := (htKeep 16 (by simp)).trans (hs4KeepS 16 (by simp))
    refine ⟨t, c, e, addr, loExt, hiExt, pgSlot', owned', evRows, evAddrs, resSet, slot, nodeArW, nodeOrder, liveNodes, _,
      htot.mono le_rfl (by simp only [max_le_iff]; rw [hsub3Sz]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩),
      by
        have hmul : (S.rate + 1400) * (5 * focus.path.length + (st.arity + 1) + 10) ≤ (S.rate + 1400) * rep.time :=
          Nat.mul_le_mul_left _ hrepTime
        have hlin : 202 * focus.path.length + 1350 * (st.arity + 1) + 1050 ≤ 1400 * (5 * focus.path.length + (st.arity + 1) + 10) := by
          clear * -; omega
        have hsr : 1400 * (5 * focus.path.length + (st.arity + 1) + 10) ≤ (S.rate + 1400) * (5 * focus.path.length + (st.arity + 1) + 10) :=
          Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
        clear * - hcost3 hw7 hmul hlin hsr; omega,
      hth, hdisR_E, hdisR_O', hdisE_O', hdisE_F, hdisO'_F, hevKeys, hevNd,
      by simp only [pend', b', hrepEq]; rw [ht16, ht14]; exact hevQ,
      by simpa only [pend', b', hrepEq] using hevsOk',
      by simpa only [ws1, b', hrepEq] using hmid', hiso', id,
      ht11.symm ▸ hastkUp.congr_nodes (fun _ _ => rfl) rfl hpgOut,
      by omega, le_rfl, rfl,
      (htKeep 5 (by simp)).trans ((hs4KeepS 5 (by simp)).trans r5),
      by simp only [b', hrepEq, RecordKeys.attach, nodeId]; exact ⟨ht12, ht13⟩,
      fun k hk => (htKeep k (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)).trans
        (hs4KeepS k (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp))⟩
  · -- Split branch (`.two st1 st2`)
    have hge : 2 * g ≤ st.arity := by omega
    have hrepEq : rep.ret = .two
        ⟨g, (RecordKeys.Page.build (RecordKeys.entry h a)
          ((RecordKeys.Page.collect (RecordKeys.Page.close focus.path
            (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret []).ret.take g)).ret⟩
        ⟨st.arity + 1 - g, (RecordKeys.Page.build (RecordKeys.entry h bChild)
          ((RecordKeys.Page.collect (RecordKeys.Page.close focus.path
            (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret []).ret.drop g)).ret⟩ := by
      simp [rep, RecordKeys.Store.repair, RecordKeys.Store.pack, hlt]
    rw [hrepEq] at hrep4
    obtain ⟨pg1, pg2, r1, r2, a1, a2, ht4h, hdisP1_P2, hdisP1_FR, hdisP2_FR, ht4_p0, ht4_p1, hpg1At, hpg2At⟩ := hrep4
    have hdisP12_FR : (pg1 ∪ pg2).Disjoint frameRep := rows_disj_union_left.mpr ⟨hdisP1_FR, hdisP2_FR⟩
    have haLive4 : aCell ∈ s4.heap := by
      rw [hs4h, ht4h]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some haCellFR))
    let s5 : Store (NavRegs S) 12 := ⟨s4.reg, s4.heap.erase aCell⟩
    have step5 : (Barrier.freeReg (nR S 6)).Runs s4 s5 1 s4.size := Barrier.freeReg_runs s4 (nR S 6) hs4_6 haLive4
    have hbLive5 : bCell ∈ s5.heap := by
      show bCell ∈ s4.heap.erase aCell
      rw [Finmap.mem_erase]; refine ⟨hbNeA, ?_⟩
      rw [hs4h, ht4h]; exact Finmap.mem_union.mpr (.inr (Finmap.mem_of_lookup_eq_some hbCellFR))
    let s6 : Store (NavRegs S) 12 := ⟨s4.reg, s5.heap.erase bCell⟩
    have step6 : (Barrier.freeReg (nR S 7)).Runs s5 s6 1 s5.size := Barrier.freeReg_runs s5 (nR S 7) hs4_7 hbLive5
    have hs6h : s6.heap = pg1 ∪ (pg2 ∪ baseRestFrame) := by
      change (s4.heap.erase aCell).erase bCell = _
      rw [hs4h, ht4h, heraseAB (pg1 ∪ pg2) hdisP12_FR, Finmap.union_assoc]
    have hdisP1_BR : pg1.Disjoint baseRestFrame := (rows_disj_union_right.mp hdisP1_FR).2
    have hdisP2_BR : pg2.Disjoint baseRestFrame := (rows_disj_union_right.mp hdisP2_FR).2
    have hdisP1_R : pg1.Disjoint restStkRows := (rows_disj_union_right.mp hdisP1_BR).1
    have hdisP1_E : pg1.Disjoint evRows := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP1_BR).2).1
    have hdisP1_Rest : pg1.Disjoint ownedRest := (rows_disj_union_right.mp (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP1_BR).2).2).1
    have hdisP1_F : pg1.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP1_BR).2).2).2
    have hdisP2_R : pg2.Disjoint restStkRows := (rows_disj_union_right.mp hdisP2_BR).1
    have hdisP2_E : pg2.Disjoint evRows := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP2_BR).2).1
    have hdisP2_Rest : pg2.Disjoint ownedRest := (rows_disj_union_right.mp (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP2_BR).2).2).1
    have hdisP2_F : pg2.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP2_BR).2).2).2
    have hbr : (Comparison.equal (embRep S (pR 1)) (nR S 19)).target s6 = some false := by
      simp [Comparison.target, s6, hs4Emb (pR 1), ht4_p1, hs4KeepS 19 (by simp), r19]
    obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', evAddrs', resSet', slot', nodeArW',
        nodeOrder', liveNodes', w7, step7, hw7, hth, hdisR_E', hdisR_O', hdisE'_O', hdisE'_F, hdisO'_F,
        hevKeys', hevNd', hevQ', hevsOk', hmid', hiso', heNil', hastkUp', hnf', hcap', hcred', ht5, ht12, ht13, htKeep⟩ :=
      putAscendTwoSplit_runs S s6 hs6h hdisP1_P2 hdisP1_R hdisP1_E hdisP1_Rest hdisP1_F
        hdisP2_R hdisP2_E hdisP2_Rest hdisP2_F hdisR_E hdisR_O hdisR_F hdisE_O hdisE_F hdisOF
        hevKeys hevNd (by rw [show s6.reg (nR S 16) = s.reg (nR S 16) from hs4KeepS 16 (by simp),
          show s6.reg (nR S 14) = s.reg (nR S 14) from hs4KeepS 14 (by simp)]; exact hevQ)
        hevsOk hm hiso (by rw [show s6.reg (nR S 11) = s.reg (nR S 11) from hs4KeepS 11 (by simp)]; exact hastkUp)
        hg1 hge hpg1At hpg2At
        ((hs4Emb (pR 0)).trans ht4_p0) ((hs4Emb (pR 1)).trans ht4_p1) (hs4Emb (pR 2)) (hs4Emb (pR 3))
        ((hs4KeepS 5 (by simp)).trans r5) ((hs4KeepS 9 (by simp)).trans r9)
        ((hs4KeepS 15 (by simp)).trans r15) ((hs4KeepS 19 (by simp)).trans r19)
    have htot : (putAscendTwo S).Runs s t _ _ :=
      Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2
      (Routine.seq_runs (nR S 17) step3
      (Routine.seq_runs (nR S 17) step4
      (Routine.seq_runs (nR S 17) step5
      (Routine.seq_runs (nR S 17) step6 (Routine.branch_runs hbr step7))))))
    -- Tight bound on `s6.size ≤ s.size + 3` using exact `pageAt12_card_eq`!
    have hs6Sz : s6.size ≤ s.size + 3 := by
      have hcU := pageAt12_card_eq hpgAtU
      have hc1 := pageAt12_card_eq hpg1At
      have hc2 := pageAt12_card_eq hpg2At
      let q0 := (RecordKeys.Page.close focus.path
          (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret
      have hcollEq : (RecordKeys.Page.collect q0 []).ret = pageItems q0 := by
        simpa using collect_eq_pageItems q0 []
      have hqLen : (pageItems q0).length = st.arity + 1 := by
        obtain ⟨pre, post, h1, h2⟩ :=
          pageItems_close focus.path (.tip focus.entry) (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
        rw [hclose] at h1
        have hl1 := congrArg List.length h1; have hl2 := congrArg List.length h2
        simp only [pageItems, RecordKeys.Page.link, List.length_append, List.length_cons, List.length_nil] at hl1 hl2
        dsimp only [q0, RecordKeys.Page.link]; omega
      have htakeLen : (pageItems (RecordKeys.Page.build (RecordKeys.entry h a)
          ((RecordKeys.Page.collect q0 []).ret.take g)).ret).length = g := by
        rw [pageItems_build _ _ (by intro h0; have := congrArg List.length h0; simp [hcollEq, hqLen] at this; omega),
          List.length_take, hcollEq, hqLen]; omega
      have hdropLen : (pageItems (RecordKeys.Page.build (RecordKeys.entry h bChild)
          ((RecordKeys.Page.collect q0 []).ret.drop g)).ret).length = st.arity + 1 - g := by
        rw [pageItems_build _ _ (by intro h0; have := congrArg List.length h0; simp [hcollEq, hqLen] at this; omega),
          List.length_drop, hcollEq, hqLen]
      dsimp only at hc1 hc2
      rw [← harU] at hcU; rw [htakeLen] at hc1; rw [hdropLen] at hc2
      have hsCard : s.size = pgStkRows.keys.card + (pgU.keys.card + baseRestFrame.keys.card) := by
        show s.heap.keys.card = _
        have hdisPS_OBF : pgStkRows.Disjoint (pgU ∪ baseRestFrame) :=
          rows_disj_union_right.mpr ⟨hdisPS_Pg, (rows_disj_union_right.mp hdisPS_FR).2⟩
        have hdisPg_BR : pgU.Disjoint baseRestFrame := (rows_disj_union_right.mp hdisPg_FR).2
        have hsEq : s.heap = pgStkRows ∪ (pgU ∪ baseRestFrame) := by
          -- Direct extensionality from `hheap` + `hownSplit`
          rw [hheap, hownSplit]
          apply Finmap.ext_lookup; intro x
          by_cases hps : x ∈ pgStkRows
          · rw [Finmap.lookup_union_left hps, Finmap.lookup_union_left hps]
          · rw [Finmap.lookup_union_right hps, Finmap.lookup_union_right hps]
            by_cases hpg : x ∈ pgU
            · have hnr : x ∉ restStkRows := fun m => hdisR_O x m (hpgSubOwn x hpg)
              have hne : x ∉ evRows := fun m => hdisE_O x m (hpgSubOwn x hpg)
              rw [Finmap.lookup_union_right hnr, Finmap.lookup_union_right hne,
                Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hpg)), Finmap.lookup_union_left hpg,
                Finmap.lookup_union_left hpg]
            · rw [Finmap.lookup_union_right hpg]
              by_cases hr : x ∈ restStkRows
              · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
              · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
                by_cases he : x ∈ evRows
                · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
                · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he]
                  by_cases hro : x ∈ ownedRest
                  · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hro)), Finmap.lookup_union_right hpg,
                      Finmap.lookup_union_left hro]
                  · have hno : x ∉ pgU ∪ ownedRest := fun m => (Finmap.mem_union.mp m).elim hpg hro
                    rw [Finmap.lookup_union_right hno, Finmap.lookup_union_right hro]
        rw [hsEq, rows_union_card hdisPS_OBF, rows_union_card hdisPg_BR]
      have hs6Card : s6.size = pg1.keys.card + (pg2.keys.card + baseRestFrame.keys.card) := by
        show s6.heap.keys.card = _
        rw [hs6h, rows_union_card (rows_disj_union_right.mpr ⟨hdisP1_P2, hdisP1_BR⟩), rows_union_card hdisP2_BR]
      dsimp only [pgU] at hsCard
      omega
    have hs4Sz : s4.size ≤ s.size + 18 * (st.arity + 1) + 22 := by
      have := step4.output_size; rw [hsub3Sz] at this; omega
    have hs5Sz : s5.size ≤ s4.size := step5.output_size
    refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', evRows', evAddrs', resSet', slot', nodeArW',
      nodeOrder', liveNodes', _,
      htot.mono le_rfl (by simp only [max_le_iff]; rw [hsub3Sz]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩),
      by
        have hmul : (S.rate + 1400) * (5 * focus.path.length + (st.arity + 1) + 10) ≤ (S.rate + 1400) * rep.time :=
          Nat.mul_le_mul_left _ hrepTime
        have hlin : S.rate + 202 * focus.path.length + 1350 * (st.arity + 1) + 1320 ≤
            (S.rate + 1400) * (5 * focus.path.length + (st.arity + 1) + 10) := by
          have h1 : S.rate * 10 ≤ S.rate * (5 * focus.path.length + (st.arity + 1) + 10) :=
            Nat.mul_le_mul_left _ (by clear * -; omega)
          have h2 : 1400 * (5 * focus.path.length + (st.arity + 1) + 10) =
              7000 * focus.path.length + 1400 * (st.arity + 1) + 14000 := by clear * -; omega
          rw [Nat.add_mul]; clear * - h1 h2; omega
        clear * - hcost3 hw7 hmul hlin; omega,
      hth, hdisR_E', hdisR_O', hdisE'_O', hdisE'_F, hdisO'_F, hevKeys', hevNd',
      by simpa only [pend', b', hrepEq] using hevQ',
      by simpa only [pend', b', hrepEq] using hevsOk',
      by simpa only [ws1, b', hrepEq] using hmid', hiso', heNil', hastkUp',
      by omega, by omega, hcred', ht5,
      by simp only [b', hrepEq, RecordKeys.attach, nodeId]; exact ⟨ht12, ht13⟩,
      fun k hk => (htKeep k hk).trans (hs4KeepS k (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp))⟩

end PutAscendTwo

end DCH.Unified.Bootstrap.PolyNav
