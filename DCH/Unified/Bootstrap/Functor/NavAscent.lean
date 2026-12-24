module

public import DCH.Unified.Bootstrap.Functor.NavLeaf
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


theorem safe_putAscendOne_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned pgStkRows restStkRows
      evRows frame resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {rootPar g h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)} {focus : RecordKeys.Page.Focus (RecordKeys.Tree h)}
    {hcur : focus.entry.data = cur} {hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir}
    {up : AscentPath (h + 1) (u, st) hRoot tRoot}
    {a : RecordKeys.Tree h} {evs : List RecordKeys.Event} {fresh : ℕ} {extents : ℕ → RecordKeys.Site}
    {tipNd : ℕ} {tipSet : Finset ℕ} {pgStkW : Word} {pgStkAddrs : List ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = pgStkRows ∪ (restStkRows ∪ (evRows ∪ (owned ∪ frame))))
    (hdisPS_R : pgStkRows.Disjoint restStkRows) (hdisPS_E : pgStkRows.Disjoint evRows)
    (hdisPS_O : pgStkRows.Disjoint owned) (hdisPS_F : pgStkRows.Disjoint frame)
    (hdisR_O : restStkRows.Disjoint owned)
    (hdisE_O : evRows.Disjoint owned) (hdisOF : owned.Disjoint frame)
    (hpgStkKeys : pgStkRows.keys = pgStkAddrs.toFinset)
    (htip : PageTree (fun ch => addr (nodeId h ch)) tickets (pgSlot u).rows (.tip focus.entry) tipNd tipSet)
    (hpgStk : SeekStack (fun ch => addr (nodeId h ch)) tickets (pgSlot u).rows pgStkRows
      tipNd tipSet (.tip focus.entry) pgStkW pgStkAddrs focus.path (pgSlot u).root (pgSlot u).arenaList.toFinset)
    (hm : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (.step u st focus hcur hclose up) ⟨.one a, evs, fresh⟩ extents)
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (r0 : s.reg (nR S 0) = .ptr tipNd)
    (r1 : s.reg (nR S 1) = pgStkW)
    (r12 : s.reg (nR S 12) = .ptr (addr (nodeId h a)))
    (r15 : s.reg (nR S 15) = .ptr (addr u))
    (r19 : s.reg (nR S 19) = .nil) :
    let rep := st.repair g focus (.one (RecordKeys.entry h a))
    let b' := RecordKeys.attach u (up.parentOf rootPar) ⟨.one a, evs, fresh⟩ rep.ret
    let ws1 := RecordKeys.writeRoots (h + 1) b'.result []
    ∃ (t : Store (NavRegs S) 12) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12) (work : ℕ),
      (putAscendOne S).Runs s t work s.size ∧
      work ≤ 202 * focus.path.length + 140 ∧
      t.heap = restStkRows ∪ (evRows ∪ (owned' ∪ frame)) ∧
      restStkRows.Disjoint owned' ∧ evRows.Disjoint owned' ∧ owned'.Disjoint frame ∧
      SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
        up b' (RecordKeys.publish extents ws1) ∧
      (∀ v ∈ up.outsideNodes, pgSlot' v = pgSlot v) ∧
      (∀ v ∈ liveNodes, v ≠ u → owned'.lookup (loExt v) = owned.lookup (loExt v) ∧ owned'.lookup (hiExt v) = owned.lookup (hiExt v)) ∧
      PagesIsolated addr pgSlot' owned' resSet slot liveNodes ∧
      nonFleet owned' resSet slot = nonFleet owned resSet slot ∧
      t.reg (nR S 12) = .ptr (addr u) ∧ t.reg (nR S 13) = .nil ∧
      (∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
        t.reg (nR S k) = s.reg (nR S k)) := by
  intro rep b' ws1
  obtain ⟨hlnkA, hvalA, htA⟩ := hm.growthOk
  obtain ⟨hnU, harU, hextU, hlnkU, hvalU, hpgAtU, hpgSubU, hsibsU, hancUp⟩ := hm.ancOk
  have huOut : u ∈ (AscentPath.step u st focus hcur hclose up).outsideNodes := List.mem_cons_self
  have huLive : u ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr huOut))
  have haLive : nodeId h a ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_right _
    (List.mem_toFinset.mpr (nodeId_mem_treeNodes h a)))
  obtain ⟨_, _, _, hnA⟩ := treeAt12_root_node htA
  obtain ⟨aRow, haRd, _, _, _, ha5, ha6, _, _, _, _⟩ := hnA.hdr
  have haRdS : s.heap.lookup (addr (nodeId h a)) = some aRow := by
    have hmem : addr (nodeId h a) ∈ owned := Finmap.mem_of_lookup_eq_some haRd
    rw [hheap, Finmap.lookup_union_right (fun m => hdisPS_O _ m hmem),
      Finmap.lookup_union_right (fun m => hdisR_O _ m hmem),
      Finmap.lookup_union_right (fun m => hdisE_O _ m hmem),
      Finmap.lookup_union_left hmem, haRd]
  let s1 := (((((s.put (embPage S (pReg 0)) (.ptr tipNd)).put
    (embPage S (pReg 2)) pgStkW).put
    (embPage S (pReg 3)) (.ptr (addr (nodeId h a)))).put
    (embPage S (pReg 4)) (.ptr (loExt (nodeId h a)))).put
    (embPage S (pReg 5)) (.ptr (hiExt (nodeId h a)))).put
    (embPage S (pReg 19)) .nil
  have hev1 : (ops [.assignment (.copy (nR S 0) (embPage S (pReg 0))),
           .assignment (.copy (nR S 1) (embPage S (pReg 2))),
           .assignment (.copy (nR S 12) (embPage S (pReg 3))),
           .read (nR S 12) 5 (embPage S (pReg 4)),
           .read (nR S 12) 6 (embPage S (pReg 5)),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r0, r1, r12, haRdS, ha5, ha6, r19,
      nR_ne_embPage, s1]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1_nR : ∀ k : Fin 20, s1.reg (nR S k) = s.reg (nR S k) := fun k => by
    simp [s1, Store.put, nR_ne_embPage]
  obtain ⟨hownSplit, hdisPgRest, htkRest, hrestNode3, _, _, _, _⟩ :=
    hm.inv.split_nodePage huLive hpgSubU
  let pgU := (pgSlot u).rows
  let ownedRest := dropKeys owned pgU.keys
  let framePg := restStkRows ∪ (evRows ∪ (ownedRest ∪ frame))
  have hpgSubOwn : ∀ x, x ∈ pgU → x ∈ owned := fun x hx =>
    Finmap.mem_of_lookup_eq_some (hpgSubU x _ (Finmap.mem_iff.mp hx).choose_spec)
  have hrestSubOwn : ∀ x, x ∈ ownedRest → x ∈ owned := fun x hx =>
    Finmap.mem_keys.mp (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr hx)).1
  have hdisPS_Pg : pgStkRows.Disjoint pgU := fun x h1 h2 => hdisPS_O x h1 (hpgSubOwn x h2)
  have hdisPS_FP : pgStkRows.Disjoint framePg :=
    rows_disj_union_right.mpr ⟨hdisPS_R, rows_disj_union_right.mpr ⟨hdisPS_E,
      rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisPS_O x h1 (hrestSubOwn x h2), hdisPS_F⟩⟩⟩
  have hdisPg_FP : pgU.Disjoint framePg :=
    rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisR_O x h2 (hpgSubOwn x h1),
      rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisE_O x h2 (hpgSubOwn x h1),
        rows_disj_union_right.mpr ⟨hdisPgRest, fun x h1 h2 => hdisOF x (hpgSubOwn x h1) h2⟩⟩⟩
  have hs1HeapPg : s1.heap = pgStkRows ∪ (pgU ∪ framePg) := by
    change s.heap = _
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
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hro)),
                Finmap.lookup_union_right hpg, Finmap.lookup_union_left hro]
            · have hno : x ∉ pgU ∪ ownedRest := fun m => (Finmap.mem_union.mp m).elim hpg hro
              rw [Finmap.lookup_union_right hno, Finmap.lookup_union_right hro]
  have htkFP : ∀ i r, tickets.lookup i = some r → framePg.lookup i = some r := fun i r rd => by
    have h1 := htkRest i r rd
    have hiO : i ∈ owned := hrestSubOwn i (Finmap.mem_of_lookup_eq_some h1)
    rw [Finmap.lookup_union_right (fun m => hdisR_O i m hiO),
      Finmap.lookup_union_right (fun m => hdisE_O i m hiO),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some h1), h1]
  have hloA_FP : KeyOwned12 tickets framePg (loExt (nodeId h a)) (RecordKeys.entry h a).lo := by
    obtain ⟨_, hloRest, _⟩ := hrestNode3 (nodeId h a) haLive
    have hmem : loExt (nodeId h a) ∈ ownedRest := by
      obtain ⟨r, rd, _⟩ := hnA.loKey; exact Finmap.mem_of_lookup_eq_some (hloRest.trans rd)
    have hiO := hrestSubOwn _ hmem
    exact (hnA.loKey.mono hloRest).mono (by
      rw [Finmap.lookup_union_right (fun m => hdisR_O _ m hiO),
        Finmap.lookup_union_right (fun m => hdisE_O _ m hiO), Finmap.lookup_union_left hmem])
  have hhiA_FP : KeyOwned12 tickets framePg (hiExt (nodeId h a)) (RecordKeys.entry h a).hi := by
    obtain ⟨_, _, hhiRest⟩ := hrestNode3 (nodeId h a) haLive
    have hmem : hiExt (nodeId h a) ∈ ownedRest := by
      obtain ⟨r, rd, _⟩ := hnA.hiKey; exact Finmap.mem_of_lookup_eq_some (hhiRest.trans rd)
    have hiO := hrestSubOwn _ hmem
    exact (hnA.hiKey.mono hhiRest).mono (by
      rw [Finmap.lookup_union_right (fun m => hdisR_O _ m hiO),
        Finmap.lookup_union_right (fun m => hdisE_O _ m hiO), Finmap.lookup_union_left hmem])
  have heNe : ∀ i j : Fin 20, i ≠ j → embPage S (pReg i) ≠ embPage S (pReg j) := fun _ _ h =>
    (embPage S).injective.ne (pReg_ne h)
  obtain ⟨t2Sub, pgU', run2Sub, ht2h, hdisP'_FP, hpg'Keys, hpg'At⟩ :=
    closeInPlace12_runs (eNew := RecordKeys.entry h a) ⟨s1.reg ∘ embPage S, s1.heap⟩
      hs1HeapPg hdisPS_Pg hdisPS_FP hdisPg_FP hpgStkKeys
      hpgAtU.keys hpgAtU.nodup hpgAtU.spine hpgAtU.head htkFP htip hpgStk hloA_FP hhiA_FP
      (by simp [s1, Store.put, heNe (0 : Fin 20) 19 (by decide), heNe 0 5 (by decide), heNe 0 4 (by decide), heNe 0 3 (by decide), heNe 0 2 (by decide)])
      (by simp [s1, Store.put, heNe (2 : Fin 20) 19 (by decide), heNe 2 5 (by decide), heNe 2 4 (by decide), heNe 2 3 (by decide)])
      (by simp [s1, Store.put, heNe (3 : Fin 20) 19 (by decide), heNe 3 5 (by decide), heNe 3 4 (by decide), entry_data_eq])
      (by simp [s1, Store.put, heNe (4 : Fin 20) 19 (by decide), heNe 4 5 (by decide)])
      (by simp [s1, Store.put, heNe (5 : Fin 20) 19 (by decide)])
      (by simp [s1, Store.put])
  obtain ⟨s2, step2, hs2h, _, hs2Out⟩ := regMap_emb_runs closeInPlace12 (embPage S) s1 run2Sub
  have hs2_nR : ∀ k : Fin 20, s2.reg (nR S k) = s.reg (nR S k) := fun k =>
    (hs2Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embPage S k j hj.symm)).trans (hs1_nR k)
  let owned1 : Rows 12 := pgU' ∪ ownedRest
  have hdisP'_R : pgU'.Disjoint restStkRows := (rows_disj_union_right.mp hdisP'_FP).1
  have hdisP'_E : pgU'.Disjoint evRows := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP'_FP).2).1
  have hdisP'_Rest : pgU'.Disjoint ownedRest :=
    (rows_disj_union_right.mp (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP'_FP).2).2).1
  have hdisP'_F : pgU'.Disjoint frame :=
    (rows_disj_union_right.mp (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP'_FP).2).2).2
  have hdisO1_R : restStkRows.Disjoint owned1 :=
    rows_disj_union_right.mpr ⟨rows_disj_symm hdisP'_R, fun x h1 h2 => hdisR_O x h1 (hrestSubOwn x h2)⟩
  have hdisO1_E : evRows.Disjoint owned1 :=
    rows_disj_union_right.mpr ⟨rows_disj_symm hdisP'_E, fun x h1 h2 => hdisE_O x h1 (hrestSubOwn x h2)⟩
  have hdisO1_F : owned1.Disjoint frame :=
    rows_disj_union_left.mpr ⟨hdisP'_F, fun x h1 h2 => hdisOF x (hrestSubOwn x h1) h2⟩
  have hs2HeapEq : s2.heap = restStkRows ∪ (evRows ∪ (owned1 ∪ frame)) := by
    rw [hs2h, ht2h]
    apply Finmap.ext_lookup; intro x
    by_cases hpg : x ∈ pgU'
    · have hnr : x ∉ restStkRows := fun m => hdisP'_R x hpg m
      have hne : x ∉ evRows := fun m => hdisP'_E x hpg m
      rw [Finmap.lookup_union_left hpg, Finmap.lookup_union_right hnr, Finmap.lookup_union_right hne,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hpg)), Finmap.lookup_union_left hpg]
    · rw [Finmap.lookup_union_right hpg]
      by_cases hr : x ∈ restStkRows
      · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
      · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
        by_cases he : x ∈ evRows
        · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
        · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he]
          by_cases hro : x ∈ ownedRest
          · rw [Finmap.lookup_union_left hro, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hro)),
              Finmap.lookup_union_right hpg]
          · have hno : x ∉ owned1 := fun m => (Finmap.mem_union.mp m).elim hpg hro
            rw [Finmap.lookup_union_right hro, Finmap.lookup_union_right hno]
  let q := (RecordKeys.Page.close focus.path (.tip (RecordKeys.entry h a))).ret
  obtain ⟨rUrow, hrURd, hrU0, hrU3, hrU4, hrU5, hrU6, hrU7, hrU8, hrU9, hrU11⟩ := hnU.hdr
  obtain ⟨hrestA_u, hrestLo_u, hrestHi_u⟩ := hrestNode3 u huLive
  have hrURdO1 : owned1.lookup (addr u) = some rUrow := by
    have hnot : addr u ∉ pgU' := fun m => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ Finmap.mem_keys.mpr m)
    rw [Finmap.lookup_union_right hnot, hrestA_u, hrURd]
  obtain ⟨pgRootRow, loA, hiA, hpgRootRd, hpgR4, hpgR5, _, _, hkoLoQ, hkoHiQ⟩ := hpg'At.tree.extrema
  have hpgRootO1 : owned1.lookup (pgSlot u).root = some pgRootRow :=
    (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hpgRootRd)).trans hpgRootRd
  have hO1InS2 : ∀ x r, owned1.lookup x = some r → s2.heap.lookup x = some r := fun x r rd => by
    have hm1 := Finmap.mem_of_lookup_eq_some rd
    rw [hs2HeapEq, Finmap.lookup_union_right (fun m => hdisO1_R x m hm1),
      Finmap.lookup_union_right (fun m => hdisO1_E x m hm1), Finmap.lookup_union_left hm1, rd]
  let s3 := ((((s2.put (nR S 0) (.ptr (pgSlot u).root)).put (nR S 1) (.ptr loA)).put
    (nR S 2) (.ptr hiA)).put (nR S 3) (.ptr (loExt u))).put (nR S 4) (.ptr (hiExt u))
  have hev3 : (ops [.read (nR S 15) 0 (nR S 0),
           .read (nR S 0) 4 (nR S 1),
           .read (nR S 0) 5 (nR S 2),
           .read (nR S 15) 5 (nR S 3),
           .read (nR S 15) 6 (nR S 4)] : Script (NavRegs S) 12).exec s2 = some s3 := by
    simp [ops, Script.exec, Atom.exec, Store.put, (hs2_nR 15).trans r15, hO1InS2 _ _ hrURdO1,
      hrU0, hO1InS2 _ _ hpgRootO1, hpgR4, hpgR5, hrU5, hrU6, nR_eq_iff, s3]
  have step3 := ((ops _).sound (nR S 17) hev3).1
  let frameExt := restStkRows ∪ (evRows ∪ frame)
  have hdisO1_FE : owned1.Disjoint frameExt :=
    rows_disj_union_right.mpr ⟨rows_disj_symm hdisO1_R, rows_disj_union_right.mpr ⟨rows_disj_symm hdisO1_E, hdisO1_F⟩⟩
  have hs3HeapO1 : s3.heap = owned1 ∪ frameExt := by
    change s2.heap = _; rw [hs2HeapEq]
    apply Finmap.ext_lookup; intro x
    by_cases h1 : x ∈ owned1
    · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_right (fun m => hdisO1_R x m h1),
        Finmap.lookup_union_right (fun m => hdisO1_E x m h1), Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases hr : x ∈ restStkRows
      · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
      · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
        by_cases he : x ∈ evRows
        · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
        · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he, Finmap.lookup_union_right h1]
  have hloA_O1 : KeyOwned12 tickets owned1 loA q.low :=
    hkoLoQ.mono (Finmap.lookup_union_left (by obtain ⟨_, rd, _⟩ := hkoLoQ; exact Finmap.mem_of_lookup_eq_some rd))
  have hhiA_O1 : KeyOwned12 tickets owned1 hiA q.high :=
    hkoHiQ.mono (Finmap.lookup_union_left (by obtain ⟨_, rd, _⟩ := hkoHiQ; exact Finmap.mem_of_lookup_eq_some rd))
  have hloU_O1 : KeyOwned12 tickets owned1 (loExt u) st.dir.low := by
    have hnot : loExt u ∉ pgU' := fun m => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ Finmap.mem_keys.mpr m)
    exact hnU.loKey.mono ((Finmap.lookup_union_right hnot).trans hrestLo_u)
  have hhiU_O1 : KeyOwned12 tickets owned1 (hiExt u) st.dir.high := by
    have hnot : hiExt u ∉ pgU' := fun m => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ Finmap.mem_keys.mpr m)
    exact hnU.hiKey.mono ((Finmap.lookup_union_right hnot).trans hrestHi_u)
  have hloANeLoU : loA ≠ loExt u := fun eq => by
    obtain ⟨_, rd, _⟩ := hkoLoQ
    exact Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  have hhiANeHiU : hiA ≠ hiExt u := fun eq => by
    obtain ⟨_, rd, _⟩ := hkoHiQ
    exact Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  have hhiANeLoU : hiA ≠ loExt u := fun eq => by
    obtain ⟨_, rd, _⟩ := hkoHiQ
    exact Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  obtain ⟨s4, rowLoNew, step4, hs4h, hdisO2_FE, hO2Keys, hloU_O2, _, hs4Keep, _⟩ :=
    copyKeyFields_inplace_runs S 1 3 (by decide) (by decide) s3 hs3HeapO1 hdisO1_FE
      (by simp [s3, Store.put, nR_eq_iff]) (by simp [s3, Store.put, nR_eq_iff]) hloA_O1 hloU_O1 hloANeLoU
  let owned2 := owned1.insert (loExt u) rowLoNew
  obtain ⟨s5, rowHiNew, step5, hs5h, hdisO3_FE, hO3Keys, hhiU_O3, _, hs5Keep, _⟩ :=
    copyKeyFields_inplace_runs S 2 4 (by decide) (by decide) s4 hs4h hdisO2_FE
      ((hs4Keep 2 (by decide)).trans (by simp [s3, Store.put, nR_eq_iff]))
      ((hs4Keep 4 (by decide)).trans (by simp [s3, Store.put]))
      (hhiA_O1.mono (Finmap.lookup_insert_of_ne _ hhiANeLoU))
      (hhiU_O1.mono (Finmap.lookup_insert_of_ne _ hnU.loNeHi.symm))
      hhiANeHiU
  let owned' := owned2.insert (hiExt u) rowHiNew
  have hs5_15 : s5.reg (nR S 15) = .ptr (addr u) :=
    (hs5Keep 15 (by decide)).trans ((hs4Keep 15 (by decide)).trans
      (by simp [s3, Store.put, nR_eq_iff, (hs2_nR 15).trans r15]))
  let t := (s5.put (nR S 12) (.ptr (addr u))).put (nR S 13) .nil
  have hev6 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
        .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).exec s5 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs5_15, t]
  have step6 := ((ops _).sound (nR S 17) hev6).1
  have hfull := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2
    (Routine.seq_runs (nR S 17) step3
    (Routine.seq_runs (nR S 17) step4
    (Routine.seq_runs (nR S 17) step5 step6))))
  let newSlot : PageSlot := ⟨pgU', (pgSlot u).root, (pgSlot u).arenaW, (pgSlot u).arenaList⟩
  have hpgOldSub : pgU.keys ⊆ owned.keys := fun x hx =>
    Finmap.mem_of_lookup_eq_some (hpgSubU x _ (Finmap.mem_iff.mp (Finmap.mem_keys.mp hx)).choose_spec)
  have hO1Keys : owned1.keys = pgU'.keys ∪ (owned.keys \ pgU.keys) := by
    simp only [owned1, Finmap.keys_union, ownedRest, dropKeys_keys]
  have hO'Keys : owned'.keys = newSlot.rows.keys ∪ (owned.keys \ pgU.keys) :=
    hO3Keys.trans (hO2Keys.trans hO1Keys)
  have hO'KeysEq : owned'.keys = owned.keys := by
    rw [hO'Keys]; simp only [newSlot, hpg'Keys]
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩); exact hpgOldSub h; exact h
    · intro h; by_cases hp : x ∈ pgU.keys; exact .inl hp; exact .inr ⟨h, hp⟩
  have hout' : ∀ x ∈ owned.keys \ pgU.keys, x ≠ addr u → x ≠ loExt u → x ≠ hiExt u →
      owned'.lookup x = owned.lookup x := fun x hx _ hneLo hneHi => by
    have hnotPg : x ∉ pgU.keys := (Finset.mem_sdiff.mp hx).2
    have hnotPg' : x ∉ pgU' := fun m => hnotPg (hpg'Keys ▸ Finmap.mem_keys.mpr m)
    simp only [owned', owned2, owned1]
    rw [Finmap.lookup_insert_of_ne _ hneHi, Finmap.lookup_insert_of_ne _ hneLo,
      Finmap.lookup_union_right hnotPg', dropKeys_lookup, ite_eq_right hnotPg]
  have hkeepR : ∀ rRow, owned.lookup (addr u) = some rRow →
      ∃ rRow', owned'.lookup (addr u) = some rRow' ∧ rRow' 1 = rRow 1 ∧ rRow' 2 = rRow 2 ∧ rRow' 10 = rRow 10 := by
    intro rRow rd
    refine ⟨rRow, ?_, rfl, rfl, rfl⟩
    have hnotPg : addr u ∉ pgU.keys := fun m => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) m
    have hnotPg' : addr u ∉ pgU' := fun m => hnotPg (hpg'Keys ▸ Finmap.mem_keys.mpr m)
    simp only [owned', owned2, owned1]
    rw [Finmap.lookup_insert_of_ne _ hnU.hiNeAddr.symm, Finmap.lookup_insert_of_ne _ hnU.loNeAddr.symm,
      Finmap.lookup_union_right hnotPg', dropKeys_lookup, ite_eq_right hnotPg, rd]
  have hclosed' : ∀ j row, owned'.lookup j = some row → j ∉ fleetKeys resSet slot →
      ∀ f : Fin 6, ∀ a0, row (Fin.castAdd 6 f) = .ptr a0 →
        a0 ∈ owned'.keys \ fleetKeys resSet slot ∨ (∃ s0 ∈ resSet, a0 = (slot s0).header) := by
    intro j row rd hjNF f a0 hf
    have htkInNF : tickets.keys ⊆ owned'.keys \ fleetKeys resSet slot := by
      rw [hO'KeysEq, hm.inv.ownedPartition]; exact Finset.subset_union_left
    by_cases hjHi : j = hiExt u
    · subst j
      exact .inl (htkInNF (hhiU_O3.ptrs row rd (Fin.castAdd 4 f) a0 (by exact hf)))
    · by_cases hjLo : j = loExt u
      · subst j
        have hloU_O3 : KeyOwned12 tickets owned' (loExt u) q.low :=
          hloU_O2.mono (Finmap.lookup_insert_of_ne _ hnU.loNeHi)
        exact .inl (htkInNF (hloU_O3.ptrs row rd (Fin.castAdd 4 f) a0 (by exact hf)))
      · by_cases hjPg : j ∈ pgU'
        · have rdPg : pgU'.lookup j = some row := by
            simp only [owned', owned2, owned1] at rd
            rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo, Finmap.lookup_union_left hjPg] at rd
          have hpgDisFl : Disjoint pgU'.keys (fleetKeys resSet slot) := by
            rw [hpg'Keys]
            exact hm.inv.structDisjFleet.mono_left (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huLive, Finset.mem_union_right _ hx⟩)))
          have hchIn : ∀ e0 ∈ pageItems q, addr (nodeId h e0.data) ∈ owned.keys \ fleetKeys resSet slot := by
            intro e0 he0
            have hperm := (pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))).mem_iff.mp he0
            have hvLive : nodeId h e0.data ∈ liveNodes := by
              rw [← List.mem_toFinset, hm.liveEq, Finset.mem_union]
              rcases List.mem_append.mp hperm with hSib | hA
              · left; obtain ⟨fr, hfr, heFr⟩ := List.mem_flatMap.mp hSib
                exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_flatMap.mpr ⟨fr, hfr, List.mem_flatMap.mpr ⟨e0, heFr, nodeId_mem_treeNodes h e0.data⟩⟩)))
              · right; simp only [pageItems, List.mem_singleton] at hA; subst hA
                rw [entry_data_eq]; exact List.mem_toFinset.mpr (nodeId_mem_treeNodes h a)
            rw [hm.inv.ownedPartition]
            exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨nodeId h e0.data, List.mem_toFinset.mpr hvLive, by simp [nodeOwnKeys]⟩)))
          have hcl := pageAt12_closed6 hpg'At (hO'KeysEq ▸ htkInNF) hchIn hpgDisFl j row rdPg f a0 hf
          left; rwa [Finmap.keys_union, hpg'Keys, Finset.union_eq_right.mpr hpgOldSub, ← hO'KeysEq] at hcl
        · have rdOld : owned.lookup j = some row := by
            have hnotPg : j ∉ pgU.keys := fun m => hjPg (Finmap.mem_keys.mp (hpg'Keys.symm ▸ m))
            simp only [owned', owned2, owned1] at rd
            rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo,
              Finmap.lookup_union_right hjPg, dropKeys_lookup, ite_eq_right hnotPg] at rd
          rw [hO'KeysEq]
          exact hm.inv.bkt.closedNonFleet6 j row rdOld hjNF f a0 hf
  obtain ⟨hst', hnfEq⟩ := hm.inv.replace_node huLive newSlot hpgOldSub
    (by rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (hpg'Keys ▸ hx1))
    hO'Keys hout' hkeepR hclosed'
  have hnf' : nonFleet owned' resSet slot = nonFleet owned resSet slot := by
    have : newSlot.rows.keys.card = (pgSlot u).rows.keys.card := by simp [newSlot, hpg'Keys, pgU]
    omega
  let st1 : RecordKeys.Store (RecordKeys.Tree h) := ⟨st.arity, q⟩
  let pgSlot' := Function.update pgSlot u newSlot
  let extents' := RecordKeys.publish extents ws1
  have hb'Eq : b' = ⟨.one (u, st1), evs, fresh⟩ := rfl
  have hpubEq : extents' = Function.update extents u (RecordKeys.self (h + 1) (u, st1)) := rfl
  have hownUnchangedOutside : ∀ v ∈ liveNodes, v ≠ u →
      owned'.lookup (addr v) = owned.lookup (addr v) ∧
      owned'.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned'.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned'.lookup i = owned.lookup i := fun v hv hvu => by
    have hdisOwn := hm.inv.nodeOwnDisj v hv u huLive hvu
    have hmemO : ∀ a0 ∈ nodeOwnKeys addr loExt hiExt pgSlot v, a0 ∈ owned.keys \ pgU.keys := fun a0 ha0 =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hm.inv.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha0⟩))))).1,
        fun hpg => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_right _ hpg)⟩
    have hne3 : ∀ a0 ∈ nodeOwnKeys addr loExt hiExt pgSlot v, a0 ≠ addr u ∧ a0 ≠ loExt u ∧ a0 ≠ hiExt u := fun a0 ha0 =>
      ⟨fun e => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_left _ (e ▸ by simp)),
       fun e => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_left _ (e ▸ by simp)),
       fun e => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_left _ (e ▸ by simp))⟩
    refine ⟨hout' _ (hmemO _ (by simp [nodeOwnKeys])) (hne3 _ (by simp [nodeOwnKeys])).1
        (hne3 _ (by simp [nodeOwnKeys])).2.1 (hne3 _ (by simp [nodeOwnKeys])).2.2,
      hout' _ (hmemO _ (by simp [nodeOwnKeys])) (hne3 _ (by simp [nodeOwnKeys])).1
        (hne3 _ (by simp [nodeOwnKeys])).2.1 (hne3 _ (by simp [nodeOwnKeys])).2.2,
      hout' _ (hmemO _ (by simp [nodeOwnKeys])) (hne3 _ (by simp [nodeOwnKeys])).1
        (hne3 _ (by simp [nodeOwnKeys])).2.1 (hne3 _ (by simp [nodeOwnKeys])).2.2,
      fun i hi => hout' i (hmemO i (Finset.mem_union_right _ hi)) (hne3 i (Finset.mem_union_right _ hi)).1
        (hne3 i (Finset.mem_union_right _ hi)).2.1 (hne3 i (Finset.mem_union_right _ hi)).2.2⟩
  have houtNd := List.nodup_cons.mp hm.outsideNd
  have huNotSibsUp : u ∉ focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++ up.outsideNodes :=
    houtNd.1
  have hndSibsUp := List.nodup_append.mp houtNd.2
  have hneU_up : ∀ v ∈ up.outsideNodes, v ≠ u := fun v hv eq => huNotSibsUp (List.mem_append_right _ (eq ▸ hv))
  have hneU_sib : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ∀ v ∈ treeNodes h ch.data, v ≠ u := fun f hf ch hch v hv eq =>
    huNotSibsUp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, eq ▸ hv⟩⟩))
  have hneU_a : ∀ v ∈ treeNodes h a, v ≠ u := fun v hv eq =>
    Finset.disjoint_left.mp hm.liveDisj (List.mem_toFinset.mpr huOut) (List.mem_toFinset.mpr (eq ▸ hv))
  have hlive_up : ∀ v ∈ up.outsideNodes, v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hv))))
  have hlive_sib : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ∀ v ∈ treeNodes h ch.data, v ∈ liveNodes := fun f hf ch hch v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, hv⟩⟩)))))
  have hlive_a : ∀ v ∈ treeNodes h a, v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hv))
  have hnodeU' : NodeAt12 c addr loExt hiExt tickets owned' u (.ptr (pgSlot' u).root) (pgSlot' u).arenaW
      st1.arity st1.dir.low st1.dir.high := by
    simp only [pgSlot', Function.update_self, newSlot, st1]
    obtain ⟨r', rd', _, _, _⟩ := hkeepR rUrow hrURd
    have hr'Eq : r' = rUrow := by
      have hnotPg : addr u ∉ pgU.keys := fun m => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) m
      have hnotPg' : addr u ∉ pgU' := fun m => hnotPg (hpg'Keys ▸ Finmap.mem_keys.mpr m)
      simp only [owned', owned2, owned1] at rd'
      rw [Finmap.lookup_insert_of_ne _ hnU.hiNeAddr.symm, Finmap.lookup_insert_of_ne _ hnU.loNeAddr.symm,
        Finmap.lookup_union_right hnotPg', dropKeys_lookup, ite_eq_right hnotPg, hrURd] at rd'
      exact (Option.some.inj rd').symm
    subst r'
    exact ⟨⟨rUrow, rd', hrU0, hrU3, hrU4, hrU5, hrU6, hrU7, hrU8, hrU9, hrU11⟩,
      hloU_O2.mono (Finmap.lookup_insert_of_ne _ hnU.loNeHi), hhiU_O3,
      hnU.loNeHi, hnU.loNeAddr, hnU.hiNeAddr⟩
  have har1 : st1.arity = (pageItems q).length := by
    obtain ⟨pre, post, h1, h2⟩ := pageItems_close focus.path (.tip focus.entry) (.tip (RecordKeys.entry h a))
    rw [hclose] at h1
    have hl1 := congrArg List.length h1
    have hl2 := congrArg List.length h2
    simp only [pageItems, List.length_append, List.length_cons, List.length_nil] at hl1 hl2
    dsimp only [st1, q]; omega
  have hpgSubU' : ∀ i row, (pgSlot' u).rows.lookup i = some row → owned'.lookup i = some row := by
    intro i row rd
    simp only [pgSlot', Function.update_self, newSlot] at rd
    have hiIn : i ∈ pgU' := Finmap.mem_of_lookup_eq_some rd
    have hneHi : i ≠ hiExt u := fun eq => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ eq ▸ Finmap.mem_keys.mpr hiIn)
    have hneLo : i ≠ loExt u := fun eq => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ eq ▸ Finmap.mem_keys.mpr hiIn)
    simp only [owned', owned2, owned1]
    rw [Finmap.lookup_insert_of_ne _ hneHi, Finmap.lookup_insert_of_ne _ hneLo, Finmap.lookup_union_left hiIn, rd]
  have hfsLnk := pageLinked_close_frames focus.path (.tip focus.entry) (hclose.symm ▸ hlnkU)
  have hfsVal := pageValidKeys_close_frames focus.path (.tip focus.entry) (hclose.symm ▸ hvalU)
  have htreeU' : TreeAt12 c addr loExt hiExt pgSlot' tickets owned' extents' (h + 1) (u, st1) := by
    refine ⟨hnodeU', har1, by rw [hpubEq, Function.update_self],
      by simp only [pgSlot', Function.update_self, newSlot, st1]; exact hpg'At, hpgSubU', fun ch hch => ?_⟩
    have hperm := (pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))).mem_iff.mp hch
    rcases List.mem_append.mp hperm with hSib | hA
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib
      obtain ⟨h1, h2, _, _, htCh⟩ := hsibsU f hf ch hchF
      exact ⟨h1, h2, treeAt12_congr_full htCh (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v hv => Function.update_of_ne (hneU_sib f hf ch hchF v hv) ..)
        (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_sib f hf ch hchF v hv) ..)
        (fun v hv => hownUnchangedOutside v (hlive_sib f hf ch hchF v hv) (hneU_sib f hf ch hchF v hv))⟩
    · simp only [pageItems, List.mem_singleton] at hA; subst hA
      refine ⟨by cases h <;> rfl, by cases h <;> rfl, ?_⟩
      rw [entry_data_eq]
      exact treeAt12_congr_full htA (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v hv => Function.update_of_ne (hneU_a v hv) ..)
        (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_a v hv) ..)
        (fun v hv => hownUnchangedOutside v (hlive_a v hv) (hneU_a v hv))
  have hlnkU' : treePageLinked (h + 1) (u, st1) := by
    refine ⟨pageLinked_close focus.path (.tip (RecordKeys.entry h a)) trivial
      (fun f hf => by cases f with | left r => exact hfsLnk _ hf | right l => exact hfsLnk _ hf), fun ch hch => ?_⟩
    have hperm := (pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))).mem_iff.mp hch
    rcases List.mem_append.mp hperm with hSib | hA
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib
      exact (hsibsU f hf ch hchF).2.2.1
    · simp only [pageItems, List.mem_singleton] at hA; subst hA; rw [entry_data_eq]; exact hlnkA
  have hvalU' : treeValidKeys tag (h + 1) (u, st1) := by
    refine ⟨pageValidKeys_close focus.path (.tip (RecordKeys.entry h a)) (treeValidKeys_entry hvalA)
      (fun f hf => by cases f with | left r => exact hfsVal _ hf | right l => exact hfsVal _ hf), fun ch hch => ?_⟩
    have hperm := (pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))).mem_iff.mp hch
    rcases List.mem_append.mp hperm with hSib | hA
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib
      exact (hsibsU f hf ch hchF).2.2.2.1
    · simp only [pageItems, List.mem_singleton] at hA; subst hA; rw [entry_data_eq]; exact hvalA
  have hancUp' : AscentNodesOk c addr loExt hiExt pgSlot' tag tickets owned' extents' up :=
    hancUp.mono (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun v hv => Function.update_of_ne (hneU_up v hv) ..)
      (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_up v hv) ..)
      (fun v hv => hownUnchangedOutside v (hlive_up v hv) (hneU_up v hv))
  have hqPerm : (treeNodes (h + 1) (u, st1)).Perm
      (u :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++ treeNodes h a)) := by
    have hp := pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))
    have hf := hp.flatMap (f := fun c => treeNodes h c.data) (g := fun c => treeNodes h c.data) (fun _ _ => List.Perm.refl _)
    simp only [pageItems, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_assoc, entry_data_eq] at hf
    exact List.Perm.cons u hf
  have hgrowthNd' : (growthNodes (h + 1) b'.result).Nodup := by
    rw [hb'Eq]; dsimp only [growthNodes]; rw [hqPerm.nodup_iff]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨hndSibsUp.1, hm.growthNd, fun x hx1 y hy2 eq => ?_⟩⟩
    · rcases List.mem_append.mp hm with h1 | h2
      · exact huNotSibsUp (List.mem_append_left _ h1)
      · exact hneU_a u h2 rfl
    · exact Finset.disjoint_left.mp hm.liveDisj
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hx1)))
        (List.mem_toFinset.mpr (eq ▸ hy2))
  have hliveEq' : liveNodes.toFinset = up.outsideNodes.toFinset ∪ (growthNodes (h + 1) b'.result).toFinset := by
    rw [hm.liveEq, hb'Eq]; dsimp only [growthNodes]
    ext v; simp only [Finset.mem_union, List.mem_toFinset, hqPerm.mem_iff, AscentPath.outsideNodes,
      List.mem_cons, List.mem_append]
    constructor
    · rintro (((rfl | hS) | hU) | hA)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl hS))
      · exact .inl hU
      · exact .inr (.inr (.inr hA))
    · rintro (hU | rfl | hS | hA)
      · exact .inl (.inr hU)
      · exact .inl (.inl (.inl rfl))
      · exact .inl (.inl (.inr hS))
      · exact .inr hA
  have hliveDisj' : Disjoint up.outsideNodes.toFinset (growthNodes (h + 1) b'.result).toFinset := by
    rw [hb'Eq, Finset.disjoint_left]; intro v hv1 hv2
    dsimp only [growthNodes] at hv2
    have hvU := List.mem_toFinset.mp hv1
    have hvG := hqPerm.mem_iff.mp (List.mem_toFinset.mp hv2)
    rcases List.mem_cons.mp hvG with rfl | hSA
    · exact hneU_up v hvU rfl
    · rcases List.mem_append.mp hSA with hS | hA
      · exact hndSibsUp.2.2 v hS v hvU rfl
      · exact Finset.disjoint_left.mp hm.liveDisj
          (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hvU)))
          (List.mem_toFinset.mpr hA)
  have hmid' : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      up b' extents' :=
    ⟨hst', by rw [hb'Eq]; exact ⟨hlnkU', hvalU', htreeU'⟩, hancUp', hm.liveNd, hliveEq', hliveDisj',
      hgrowthNd', hndSibsUp.2.1, hm.liveFresh, hm.rootParLt⟩
  have hs1Sz : s1.size = s.size := rfl
  have hsub1Sz : (Store.mk (s1.reg ∘ embPage S) s1.heap).size = s.size := rfl
  have hs2Sz : s2.size ≤ s.size := step2.output_size
  have hs3Sz : s3.size = s2.size := rfl
  have hs4Sz : s4.size = s3.size := by
    show s4.heap.keys.card = s3.heap.keys.card
    rw [hs4h, hs3HeapO1, rows_union_card hdisO2_FE, rows_union_card hdisO1_FE, hO2Keys]
  have hs5Sz : s5.size = s4.size := by
    show s5.heap.keys.card = s4.heap.keys.card
    rw [hs5h, hs4h, rows_union_card hdisO3_FE, rows_union_card hdisO2_FE, hO3Keys]
  have hcost1 : (ops [.assignment (.copy (nR S 0) (embPage S (pReg 0))),
           .assignment (.copy (nR S 1) (embPage S (pReg 2))),
           .assignment (.copy (nR S 12) (embPage S (pReg 3))),
           .read (nR S 12) 5 (embPage S (pReg 4)),
           .read (nR S 12) 6 (embPage S (pReg 5)),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).cost ≤ 12 := by simp [ops, Script.cost]
  have hcost3 : (ops [.read (nR S 15) 0 (nR S 0),
           .read (nR S 0) 4 (nR S 1),
           .read (nR S 0) 5 (nR S 2),
           .read (nR S 15) 5 (nR S 3),
           .read (nR S 15) 6 (nR S 4)] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  have hcost6 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
           .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
  have hdisR_O' : restStkRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp hdisO3_FE).1
  have hdisE_O' : evRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO3_FE).2).1
  have hdisO'_F : owned'.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO3_FE).2).2
  have htHeap : t.heap = restStkRows ∪ (evRows ∪ (owned' ∪ frame)) := by
    change s5.heap = _; rw [hs5h]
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
  have hiso' : PagesIsolated addr pgSlot' owned' resSet slot liveNodes := by
    intro v hv j row rd hjNF hjNotPg hjNeAddr f a0 hf
    have hpgKeysEqV : (pgSlot' v).rows.keys = (pgSlot v).rows.keys := by
      by_cases hvu : v = u
      · subst hvu; simp [pgSlot', newSlot, hpg'Keys, pgU]
      · simp [pgSlot', Function.update_of_ne hvu]
    rw [hpgKeysEqV] at hjNotPg ⊢
    have hpgVDisTk : Disjoint (pgSlot v).rows.keys tickets.keys :=
      (hm.inv.ticketsDisjStruct.mono_right (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, Finset.mem_union_right _ hx⟩)))).symm
    by_cases hjHi : j = hiExt u
    · subst j; exact fun hm0 => Finset.disjoint_left.mp hpgVDisTk hm0 (hhiU_O3.ptrs row rd (Fin.castAdd 4 f) a0 hf)
    · by_cases hjLo : j = loExt u
      · subst j
        have hloU_O3 : KeyOwned12 tickets owned' (loExt u) q.low :=
          hloU_O2.mono (Finmap.lookup_insert_of_ne _ hnU.loNeHi)
        exact fun hm0 => Finset.disjoint_left.mp hpgVDisTk hm0 (hloU_O3.ptrs row rd (Fin.castAdd 4 f) a0 hf)
      · by_cases hjPg : j ∈ pgU'
        · have hvu : v ≠ u := fun eq => hjNotPg (eq ▸ hpg'Keys ▸ Finmap.mem_keys.mpr hjPg)
          have rdPg : pgU'.lookup j = some row := by
            simp only [owned', owned2, owned1] at rd
            rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo, Finmap.lookup_union_left hjPg] at rd
          have hf10 : row (Fin.castAdd 2 (Fin.castAdd 4 f)) = .ptr a0 := by
            have : Fin.castAdd 2 (Fin.castAdd 4 f) = Fin.castAdd 6 f := Fin.ext rfl
            rwa [this]
          rcases hpg'At.tree.closed09 j (hpg'At.keys ▸ Finmap.mem_keys.mpr hjPg) row rdPg (Fin.castAdd 4 f) a0 hf10 with hInP | hInTk | ⟨e0, he0, rfl⟩
          · rw [← hpg'At.keys, hpg'Keys] at hInP
            exact fun hm0 => Finset.disjoint_left.mp (hm.inv.nodeOwnDisj u huLive v hv hvu.symm)
              (Finset.mem_union_right _ hInP) (Finset.mem_union_right _ hm0)
          · exact fun hm0 => Finset.disjoint_left.mp hpgVDisTk hm0 hInTk
          · have hvLive : nodeId h e0.data ∈ liveNodes := by
              have hperm := (pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))).mem_iff.mp he0
              rw [← List.mem_toFinset, hm.liveEq, Finset.mem_union]
              rcases List.mem_append.mp hperm with hSib | hA
              · left; obtain ⟨fr, hfr, heFr⟩ := List.mem_flatMap.mp hSib
                exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_flatMap.mpr ⟨fr, hfr, List.mem_flatMap.mpr ⟨e0, heFr, nodeId_mem_treeNodes h e0.data⟩⟩)))
              · right; simp only [pageItems, List.mem_singleton] at hA; subst hA
                rw [entry_data_eq]; exact List.mem_toFinset.mpr (nodeId_mem_treeNodes h a)
            by_cases heq : nodeId h e0.data = v
            · rw [heq]; exact fun hm0 => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr v hv) (by simp) hm0
            · exact fun hm0 => Finset.disjoint_left.mp (hm.inv.nodeOwnDisj _ hvLive v hv heq)
                (by simp [nodeOwnKeys]) (Finset.mem_union_right _ hm0)
        · have rdOld : owned.lookup j = some row := by
            have hnotPg : j ∉ pgU.keys := fun m => hjPg (Finmap.mem_keys.mp (hpg'Keys.symm ▸ m))
            simp only [owned', owned2, owned1] at rd
            rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo,
              Finmap.lookup_union_right hjPg, dropKeys_lookup, ite_eq_right hnotPg] at rd
          exact hiso v hv j row rdOld hjNF hjNotPg hjNeAddr f a0 hf
  refine ⟨t, pgSlot', owned', _,
    hfull.mono le_rfl (by simp only [max_le_iff]; rw [hsub1Sz]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩),
    by omega, htHeap, hdisR_O', hdisE_O', hdisO'_F, hmid',
    fun v hv => Function.update_of_ne (hneU_up v hv) ..,
    fun v hv hvu => ⟨(hownUnchangedOutside v hv hvu).2.1, (hownUnchangedOutside v hv hvu).2.2.1⟩, hiso', hnf',
    by simp [t, Store.put, nR_eq_iff], by simp [t, Store.put], fun k hk => ?_⟩
  have h12 : k ≠ 12 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h13 : k ≠ 13 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h17 : k ≠ 17 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h04 : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [t, Store.put, nR_eq_iff, h12, h13, hs5Keep k h17, hs4Keep k h17, s3, h04.1, h04.2.1, h04.2.2.1, h04.2.2.2.1, h04.2.2.2.2, hs2_nR k]

end DCH.Unified.Bootstrap.PolyNavPutStep
