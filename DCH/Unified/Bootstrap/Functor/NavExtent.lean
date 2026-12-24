module

public import DCH.Unified.Bootstrap.Functor.NavAscent
public import DCH.Unified.Bootstrap.PolyNavPutTwo
import all DCH.Unified.Bootstrap.PolyNavPutTwo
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
open DCH.Unified.Bootstrap.PolyNavAlloc
open DCH.Unified.Bootstrap.PolyNavZipper
open DCH.Unified.Bootstrap.PolyNavPutStep
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem safe_updateUHeaderAndExt_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned pg1 extFrame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {h u arity1 r1 : ℕ} {ar1W : Word} {a1 : List ℕ} {p1 : RecordKeys.Page (RecordKeys.Tree h)}
    {stOld : RecordKeys.Store (RecordKeys.Tree h)}
    (s : Store (NavRegs S) 12)
    (hst : SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      SafeStruct S c e addr loExt hiExt loBnd hiBnd tkAddr (Function.update pgSlot u newSlot)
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

end DCH.Unified.Bootstrap.PolyNav
