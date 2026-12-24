module

public import DCH.Unified.Merger.SymbolicCreate
import all DCH.Unified.Merger.SymbolicCreate
import Mathlib.Tactic

/-! Refinement of the three pass proofs in SymbolicCreate. The persistent
payload heap is tracked separately from the tape cells throughout all
three passes. This permits the caller to release even the original tapes
without invalidating any saved guard or newly installed chord. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Merger.MergerBands.Renew
open PointerMachine DCH.Merger PerturbCmp SymbolicCreate
open DCH.Merger.Physical.BridgeCode
open scoped Classical

private theorem stage1
    (base : HeapFrame.Rows 10)
    (frame : HeapFrame.Rows 10)
    (inc : HeapSub base frame)
    (G : List SymCutGuard) (gAddrs : List ℕ)
    (markers : List TaggedPoint) (mAddrs : List ℕ)
    (s : Store CreateRegs 10)
    (hHeap : s.heap = frame)
    (hG : s.reg cInGuards = Arena.front gAddrs .nil ∧ GuardCells base frame G gAddrs)
    (hM : s.reg cInMarkers = Arena.front mAddrs .nil ∧ PtCells base frame markers mAddrs) :
    let linked := symGuardScan G markers
    ∃ t savedRows savedAddrs,
      createPass1.Runs s t
        ((G.length + markers.length + 1) * guardScanUnitClock + 4 * markers.length + 17)
        (s.size + G.length + markers.length) ∧
      t.heap = savedRows ∪ frame ∧
      savedRows.Disjoint frame ∧
      GuardCells base savedRows linked.1 savedAddrs ∧
      savedRows.keys = savedAddrs.toFinset ∧ savedAddrs.Nodup ∧
      savedRows.keys.card = linked.1.length ∧ savedRows.keys.card ≤ G.length ∧
      t.reg cOutSaved = Arena.front savedAddrs .nil ∧
      t.reg cInGuards = s.reg cInGuards ∧
      t.reg cInMarkers = s.reg cInMarkers ∧
      t.reg cInVertices = s.reg cInVertices ∧
      t.reg cInGaps = s.reg cInGaps := by
  let linked := symGuardScan G markers
  let s1 := (s.put (cSub gCurG) (Arena.front gAddrs .nil)).put (cSub gCurP) (Arena.front mAddrs .nil)
  have hSetup1Exec : (scSeq [scCopy cInGuards (cSub gCurG), scCopy cInMarkers (cSub gCurP)]).exec s =
      some s1 := by
    have hM1 : (s.put (cSub gCurG) (Arena.front gAddrs .nil)).reg cInMarkers = Arena.front mAddrs .nil := by
      rw [show (s.put (cSub gCurG) _).reg cInMarkers = s.reg cInMarkers from
        Function.update_of_ne (cSub_ne_cReg gCurG 1).symm ..]
      exact hM.1
    simp [scSeq, Script.exec, scCopy_exec, hG.1, hM1, s1]
  have hSetup1 := (scSeq [scCopy cInGuards (cSub gCurG), scCopy cInMarkers (cSub gCurP)]).sound cGuard hSetup1Exec
  have hSetup1Cost : (scSeq [scCopy cInGuards (cSub gCurG), scCopy cInMarkers (cSub gCurP)]).cost = 4 := rfl
  have hs1Extra : ∀ j : Fin 10, s1.reg (cReg j) = s.reg (cReg j) := by
    intro j
    change Function.update (Function.update s.reg (cSub gCurG) _) (cSub gCurP) _ (cReg j) = s.reg (cReg j)
    rw [Function.update_of_ne (cSub_ne_cReg gCurP j).symm, Function.update_of_ne (cSub_ne_cReg gCurG j).symm]
  have hs1CurG : s1.base.reg gCurG = Arena.front gAddrs .nil := by
    change Function.update (Function.update s.reg (cSub gCurG) _) (cSub gCurP) _ (cSub gCurG) = _
    have hne : cSub gCurG ≠ cSub gCurP := fun h => gReg_ne (by decide : (0 : Fin 16) ≠ 1) (Fin.castAdd_inj.mp h)
    rw [Function.update_of_ne hne, Function.update_self]
  have hs1CurP : s1.base.reg gCurP = Arena.front mAddrs .nil := by
    change Function.update _ (cSub gCurP) _ (cSub gCurP) = _
    exact Function.update_self ..
  obtain ⟨u2, savedRows, free1Rows, savedAddrs, free1Addrs, hPass1Base,
    hHeap1, hDisjSF1, hDisjSFr, hDisjF1Fr,
    hSavedCells, hSavedKeys, hSavedNd, hSavedCard, hSavedLe,
    hFree1Cells, hFree1Keys, hFree1Nd, hFree1Card, hFree1Le,
    hu2Hit, hu2Free, _, _⟩ :=
    guardScanRoutine_runs base frame G gAddrs markers mAddrs s1.base
      hHeap inc hG.2 hM.2 hs1CurG hs1CurP
  have hPass1 := Routine.bank_runs guardScanRoutine s1.extra hPass1Base
  rw [Store.extend_base] at hPass1
  let s2 := u2.extend s1.extra
  have hs2Extra : ∀ j : Fin 10, s2.reg (cReg j) = s.reg (cReg j) := by
    intro j
    have : s2.reg (cReg j) = s1.reg (cReg j) := by simp [s2, Store.extend, Store.extra]
    exact this.trans (hs1Extra j)
  let s3 := (s2.put cOutSaved (Arena.front savedAddrs .nil)).put cFree1 (Arena.front free1Addrs .nil)
  have hSave1Exec : (scSeq [scCopy (cSub gHitHead) cOutSaved, scCopy (cSub gFreeHead) cFree1]).exec s2 =
      some s3 := by
    have hH2 : s2.reg (cSub gHitHead) = Arena.front savedAddrs .nil := by
      simpa [s2, Store.extend] using hu2Hit
    have hF2 : (s2.put cOutSaved (Arena.front savedAddrs .nil)).reg (cSub gFreeHead) =
        Arena.front free1Addrs .nil := by
      rw [show (s2.put cOutSaved _).reg (cSub gFreeHead) = s2.reg (cSub gFreeHead) from
        Function.update_of_ne (cSub_ne_cReg gFreeHead 4) ..]
      simpa [s2, Store.extend] using hu2Free
    simp [scSeq, Script.exec, scCopy_exec, hH2, hF2, s3]
  have hSave1 := (scSeq [scCopy (cSub gHitHead) cOutSaved, scCopy (cSub gFreeHead) cFree1]).sound cGuard hSave1Exec
  have hSave1Cost : (scSeq [scCopy (cSub gHitHead) cOutSaved, scCopy (cSub gFreeHead) cFree1]).cost = 4 := rfl
  have hs3Heap : s3.heap = savedRows ∪ free1Rows ∪ frame := hHeap1
  have hs3Size : s3.size = s.size + savedRows.keys.card + free1Rows.keys.card := by
    rw [Store.size, hs3Heap, heap_union_card (heapDisj_union_left hDisjSFr hDisjF1Fr),
      heap_union_card hDisjSF1, Store.size, hHeap]
    omega
  have hFree1Sub : HeapSub free1Rows s3.heap := by
    rw [hs3Heap]
    exact (heapSub_union_right hDisjSF1).trans (heapSub_union_left _ _)
  obtain ⟨s4, hSweep1, hs4HeapRaw, hs4Keep⟩ :=
    sweepListRoutine_runs 2 cFree1 s3 free1Addrs hFree1Nd (hFree1Cells.spine hFree1Sub)
      (by simp [s3, Store.put])
  have hs4Heap : s4.heap = savedRows ∪ frame := by
    have hReorg : s3.heap = free1Rows ∪ (savedRows ∪ frame) := by
      rw [hs3Heap, heap_union_comm hDisjSF1, heap_union_assoc]
    rw [hs4HeapRaw, hReorg]
    exact clearedRows_union_left hFree1Keys (heapDisj_union_right (heapDisj_symm hDisjSF1) hDisjF1Fr)
  have hRun := Routine.seq_runs cGuard hSetup1.1
    (Routine.seq_runs cGuard hPass1 (Routine.seq_runs cGuard hSave1.1 hSweep1))
  have hFree1AddrsLen : free1Addrs.length ≤ markers.length := by
    rw [hFree1Cells.length_eq]; exact symGuardScan_free_length_le G markers
  have hs1BaseSize : s1.base.size = s.size := rfl
  have hs2Size : s2.size = s.size + savedRows.keys.card + free1Rows.keys.card := hs3Size
  have hPres : ∀ j : Fin 4, s4.reg (cReg ⟨j.val, by omega⟩) = s.reg (cReg ⟨j.val, by omega⟩) := by
    intro j
    rw [hs4Keep ⟨j.val, by omega⟩]
    change Function.update (Function.update s2.reg cOutSaved _) cFree1 _ _ = _
    rw [Function.update_of_ne (cReg_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)),
      Function.update_of_ne (cReg_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega))]
    exact hs2Extra ⟨j.val, by omega⟩
  refine ⟨s4, savedRows, savedAddrs, ?_, hs4Heap, hDisjSFr, hSavedCells,
    hSavedKeys, hSavedNd, hSavedCard, hSavedLe,
    by rw [hs4Keep 4]; simp [s3, Store.put],
    hPres 0, hPres 1, hPres 2, hPres 3⟩
  refine hRun.mono ?_ ?_
  · rw [hSetup1Cost, hSave1Cost]; omega
  · simp only [hs1BaseSize, hs2Size, hs3Size]; omega

private theorem stage2
    (base : HeapFrame.Rows 10)
    (frame savedRows : HeapFrame.Rows 10)
    (inc : HeapSub base frame)
    (saved : List SymCutGuard) (savedAddrs : List ℕ)
    (vertices : List TaggedPoint) (vAddrs : List ℕ)
    (s : Store CreateRegs 10)
    (hHeap : s.heap = savedRows ∪ frame)
    (hDisjSFr : savedRows.Disjoint frame)
    (hSaved : GuardCells base savedRows saved savedAddrs)
    (hV : PtCells base frame vertices vAddrs)
    (hrSaved : s.reg cOutSaved = Arena.front savedAddrs .nil)
    (hrV : s.reg cInVertices = Arena.front vAddrs .nil) :
    let uncovered := symGuardScan saved vertices
    ∃ t uncovRows uncovAddrs,
      createPass2.Runs s t
        ((saved.length + vertices.length + 1) * guardScanUnitClock + 4 * saved.length + 17)
        (s.size + saved.length + vertices.length) ∧
      t.heap = uncovRows ∪ (savedRows ∪ frame) ∧
      uncovRows.Disjoint (savedRows ∪ frame) ∧
      PtCells base uncovRows uncovered.2 uncovAddrs ∧
      uncovRows.keys = uncovAddrs.toFinset ∧ uncovAddrs.Nodup ∧
      uncovRows.keys.card = uncovered.2.length ∧ uncovRows.keys.card ≤ vertices.length ∧
      t.reg cUncov = Arena.front uncovAddrs .nil ∧
      t.reg cOutSaved = s.reg cOutSaved ∧
      t.reg cInGuards = s.reg cInGuards ∧
      t.reg cInMarkers = s.reg cInMarkers ∧
      t.reg cInVertices = s.reg cInVertices ∧
      t.reg cInGaps = s.reg cInGaps := by
  let uncovered := symGuardScan saved vertices
  let frame2 := savedRows ∪ frame
  let s5 := (s.put (cSub gCurG) (Arena.front savedAddrs .nil)).put (cSub gCurP) (Arena.front vAddrs .nil)
  have hSetup2Exec : (scSeq [scCopy cOutSaved (cSub gCurG), scCopy cInVertices (cSub gCurP)]).exec s =
      some s5 := by
    have hV4 : (s.put (cSub gCurG) (Arena.front savedAddrs .nil)).reg cInVertices = Arena.front vAddrs .nil := by
      rw [show (s.put (cSub gCurG) _).reg cInVertices = s.reg cInVertices from
        Function.update_of_ne (cSub_ne_cReg gCurG 2).symm ..]
      exact hrV
    simp [scSeq, Script.exec, scCopy_exec, hrSaved, hV4, s5]
  have hSetup2 := (scSeq [scCopy cOutSaved (cSub gCurG), scCopy cInVertices (cSub gCurP)]).sound cGuard hSetup2Exec
  have hSetup2Cost : (scSeq [scCopy cOutSaved (cSub gCurG), scCopy cInVertices (cSub gCurP)]).cost = 4 := rfl
  have hs5Extra : ∀ j : Fin 10, s5.reg (cReg j) = s.reg (cReg j) := by
    intro j
    change Function.update (Function.update s.reg (cSub gCurG) _) (cSub gCurP) _ (cReg j) = s.reg (cReg j)
    rw [Function.update_of_ne (cSub_ne_cReg gCurP j).symm, Function.update_of_ne (cSub_ne_cReg gCurG j).symm]
  have hs5CurG : s5.base.reg gCurG = Arena.front savedAddrs .nil := by
    change Function.update (Function.update s.reg (cSub gCurG) _) (cSub gCurP) _ (cSub gCurG) = _
    have hne : cSub gCurG ≠ cSub gCurP := fun h => gReg_ne (by decide : (0 : Fin 16) ≠ 1) (Fin.castAdd_inj.mp h)
    rw [Function.update_of_ne hne, Function.update_self]
  have hs5CurP : s5.base.reg gCurP = Arena.front vAddrs .nil := by
    change Function.update _ (cSub gCurP) _ (cSub gCurP) = _
    exact Function.update_self ..
  have hpBase2 : HeapSub frame frame2 := heapSub_union_right hDisjSFr
  have hSaved2 : GuardCells base frame2 saved savedAddrs :=
    hSaved.mono (HeapSub.refl base) (heapSub_union_left savedRows frame)
  have hVert2 : PtCells base frame2 vertices vAddrs :=
    hV.mono (HeapSub.refl base) hpBase2
  obtain ⟨u6, hit2Rows, uncovRows, hit2Addrs, uncovAddrs, hPass2Base,
    hHeap2, hDisjH2U, hDisjH2F2, hDisjUF2,
    hHit2Cells, hHit2Keys, hHit2Nd, hHit2Card, hHit2Le,
    hUncovCells, hUncovKeys, hUncovNd, hUncovCard, hUncovLe,
    hu6Hit, hu6Free, _, _⟩ :=
    guardScanRoutine_runs base frame2 saved savedAddrs vertices vAddrs s5.base
      hHeap (inc.trans hpBase2) hSaved2 hVert2 hs5CurG hs5CurP
  have hPass2 := Routine.bank_runs guardScanRoutine s5.extra hPass2Base
  rw [Store.extend_base] at hPass2
  let s6 := u6.extend s5.extra
  have hs6Extra : ∀ j : Fin 10, s6.reg (cReg j) = s.reg (cReg j) := by
    intro j
    have : s6.reg (cReg j) = s5.reg (cReg j) := by simp [s6, Store.extend, Store.extra]
    exact this.trans (hs5Extra j)
  let s7 := (s6.put cHit2 (Arena.front hit2Addrs .nil)).put cUncov (Arena.front uncovAddrs .nil)
  have hSave2Exec : (scSeq [scCopy (cSub gHitHead) cHit2, scCopy (cSub gFreeHead) cUncov]).exec s6 =
      some s7 := by
    have hH6 : s6.reg (cSub gHitHead) = Arena.front hit2Addrs .nil := by
      simpa [s6, Store.extend] using hu6Hit
    have hF6 : (s6.put cHit2 (Arena.front hit2Addrs .nil)).reg (cSub gFreeHead) =
        Arena.front uncovAddrs .nil := by
      rw [show (s6.put cHit2 _).reg (cSub gFreeHead) = s6.reg (cSub gFreeHead) from
        Function.update_of_ne (cSub_ne_cReg gFreeHead 7) ..]
      simpa [s6, Store.extend] using hu6Free
    simp [scSeq, Script.exec, scCopy_exec, hH6, hF6, s7]
  have hSave2 := (scSeq [scCopy (cSub gHitHead) cHit2, scCopy (cSub gFreeHead) cUncov]).sound cGuard hSave2Exec
  have hSave2Cost : (scSeq [scCopy (cSub gHitHead) cHit2, scCopy (cSub gFreeHead) cUncov]).cost = 4 := rfl
  have hs7Heap : s7.heap = hit2Rows ∪ uncovRows ∪ frame2 := hHeap2
  have hs7Size : s7.size = s.size + hit2Rows.keys.card + uncovRows.keys.card := by
    rw [Store.size, hs7Heap, heap_union_card (heapDisj_union_left hDisjH2F2 hDisjUF2),
      heap_union_card hDisjH2U, Store.size, hHeap]
    dsimp only [frame2]
    omega
  have hHit2Sub : HeapSub hit2Rows s7.heap := by
    rw [hs7Heap]
    exact (heapSub_union_left _ _).trans (heapSub_union_left _ _)
  obtain ⟨s8, hSweep2, hs8HeapRaw, hs8Keep⟩ :=
    sweepListRoutine_runs 3 cHit2 s7 hit2Addrs hHit2Nd (hHit2Cells.spine hHit2Sub)
      (by simp [s7, Store.put])
  have hs8Heap : s8.heap = uncovRows ∪ frame2 := by
    have hReorg : s7.heap = hit2Rows ∪ (uncovRows ∪ frame2) := by
      rw [hs7Heap, heap_union_assoc]
    rw [hs8HeapRaw, hReorg]
    exact clearedRows_union_left hHit2Keys (heapDisj_union_right hDisjH2U hDisjH2F2)
  have hRun := Routine.seq_runs cGuard hSetup2.1
    (Routine.seq_runs cGuard hPass2 (Routine.seq_runs cGuard hSave2.1 hSweep2))
  have hHit2AddrsLen : hit2Addrs.length ≤ saved.length := by
    rw [hHit2Cells.length_eq]; exact symGuardScan_hit_length_le saved vertices
  have hs5BaseSize : s5.base.size = s.size := rfl
  have hs6Size : s6.size = s.size + hit2Rows.keys.card + uncovRows.keys.card := hs7Size
  have hPres : ∀ j : Fin 5, s8.reg (cReg ⟨j.val, by omega⟩) = s.reg (cReg ⟨j.val, by omega⟩) := by
    intro j
    rw [hs8Keep ⟨j.val, by omega⟩]
    change Function.update (Function.update s6.reg cHit2 _) cUncov _ _ = _
    rw [Function.update_of_ne (cReg_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega)),
      Function.update_of_ne (cReg_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega))]
    exact hs6Extra ⟨j.val, by omega⟩
  refine ⟨s8, uncovRows, uncovAddrs, ?_, hs8Heap, hDisjUF2, hUncovCells,
    hUncovKeys, hUncovNd, hUncovCard, hUncovLe,
    by rw [hs8Keep 8]; simp [s7, Store.put],
    hPres 4, hPres 0, hPres 1, hPres 2, hPres 3⟩
  refine hRun.mono ?_ ?_
  · rw [hSetup2Cost, hSave2Cost]; omega
  · simp only [hs5BaseSize, hs6Size, hs7Size]; omega

private theorem stage3
    (base : HeapFrame.Rows 10)
    (frame savedRows uncovRows : HeapFrame.Rows 10)
    (inc : HeapSub base frame)
    (gaps : List SymGap) (gapAddrs : List ℕ)
    (uncov : List TaggedPoint) (uncovAddrs : List ℕ)
    (s : Store CreateRegs 10)
    (hHeap : s.heap = uncovRows ∪ (savedRows ∪ frame))
    (hDisjSFr : savedRows.Disjoint frame)
    (hDisjUF2 : uncovRows.Disjoint (savedRows ∪ frame))
    (hGaps : GapCells base frame gaps gapAddrs)
    (hUncov : PtCells base uncovRows uncov uncovAddrs)
    (hUncovKeys : uncovRows.keys = uncovAddrs.toFinset)
    (hUncovNd : uncovAddrs.Nodup)
    (hrGaps : s.reg cInGaps = Arena.front gapAddrs .nil)
    (hrUncov : s.reg cUncov = Arena.front uncovAddrs .nil) :
    let fresh := symGapScan gaps uncov
    ∃ t freshRows freshAddrs,
      createPass3.Runs s t
        ((gaps.length + uncov.length + 1) * gapScanUnitClock + 4 * uncov.length + 14)
        (s.size + gaps.length) ∧
      t.heap = savedRows ∪ freshRows ∪ frame ∧
      savedRows.Disjoint freshRows ∧ freshRows.Disjoint frame ∧
      ShortcutCells base freshRows fresh freshAddrs ∧
      freshRows.keys = freshAddrs.toFinset ∧ freshAddrs.Nodup ∧
      freshRows.keys.card = fresh.length ∧ freshRows.keys.card ≤ gaps.length ∧
      t.reg cOutFresh = Arena.front freshAddrs .nil ∧
      t.reg cOutSaved = s.reg cOutSaved ∧
      t.reg cInGuards = s.reg cInGuards ∧
      t.reg cInMarkers = s.reg cInMarkers ∧
      t.reg cInVertices = s.reg cInVertices ∧
      t.reg cInGaps = s.reg cInGaps := by
  let fresh := symGapScan gaps uncov
  let frame2 := savedRows ∪ frame
  let frame3 := uncovRows ∪ frame2
  let s9 := (s.put (cSub pCurGap) (Arena.front gapAddrs .nil)).put (cSub pCurV) (Arena.front uncovAddrs .nil)
  have hSetup3Exec : (scSeq [scCopy cInGaps (cSub pCurGap), scCopy cUncov (cSub pCurV)]).exec s =
      some s9 := by
    have hU8 : (s.put (cSub pCurGap) (Arena.front gapAddrs .nil)).reg cUncov = Arena.front uncovAddrs .nil := by
      rw [show (s.put (cSub pCurGap) _).reg cUncov = s.reg cUncov from
        Function.update_of_ne (cSub_ne_cReg pCurGap 8).symm ..]
      exact hrUncov
    simp [scSeq, Script.exec, scCopy_exec, hrGaps, hU8, s9]
  have hSetup3 := (scSeq [scCopy cInGaps (cSub pCurGap), scCopy cUncov (cSub pCurV)]).sound cGuard hSetup3Exec
  have hSetup3Cost : (scSeq [scCopy cInGaps (cSub pCurGap), scCopy cUncov (cSub pCurV)]).cost = 4 := rfl
  have hs9Extra : ∀ j : Fin 10, s9.reg (cReg j) = s.reg (cReg j) := by
    intro j
    change Function.update (Function.update s.reg (cSub pCurGap) _) (cSub pCurV) _ (cReg j) = s.reg (cReg j)
    rw [Function.update_of_ne (cSub_ne_cReg pCurV j).symm, Function.update_of_ne (cSub_ne_cReg pCurGap j).symm]
  have hs9CurGap : s9.base.reg pCurGap = Arena.front gapAddrs .nil := by
    change Function.update (Function.update s.reg (cSub pCurGap) _) (cSub pCurV) _ (cSub pCurGap) = _
    have hne : cSub pCurGap ≠ cSub pCurV := fun h => pReg_ne (by decide : (0 : Fin 16) ≠ 1) (Fin.castAdd_inj.mp h)
    rw [Function.update_of_ne hne, Function.update_self]
  have hs9CurV : s9.base.reg pCurV = Arena.front uncovAddrs .nil := by
    change Function.update _ (cSub pCurV) _ (cSub pCurV) = _
    exact Function.update_self ..
  have hpBase3 : HeapSub frame frame3 := (heapSub_union_right hDisjSFr).trans (heapSub_union_right hDisjUF2)
  have hGaps3 : GapCells base frame3 gaps gapAddrs :=
    hGaps.mono (HeapSub.refl base) hpBase3
  have hUncov3 : PtCells base frame3 uncov uncovAddrs :=
    hUncov.mono (HeapSub.refl base) (heapSub_union_left uncovRows frame2)
  obtain ⟨u10, freshRows, freshAddrs, hPass3Base,
    hHeap3, hDisjFrF3, hFreshCells, hFreshKeys, hFreshNd, hFreshCard, hFreshLe, hu10Out, _⟩ :=
    gapScanRoutine_runs base frame3 gaps gapAddrs uncov uncovAddrs s9.base
      hHeap (inc.trans hpBase3) hGaps3 hUncov3 hs9CurGap hs9CurV
  have hPass3 := Routine.bank_runs gapScanRoutine s9.extra hPass3Base
  rw [Store.extend_base] at hPass3
  let s10 := u10.extend s9.extra
  have hs10Extra : ∀ j : Fin 10, s10.reg (cReg j) = s.reg (cReg j) := by
    intro j
    have : s10.reg (cReg j) = s9.reg (cReg j) := by simp [s10, Store.extend, Store.extra]
    exact this.trans (hs9Extra j)
  let s11 := s10.put cOutFresh (Arena.front freshAddrs .nil)
  have hSave3Exec : (scCopy (cSub pOutHead) cOutFresh).exec s10 = some s11 := by
    have hO10 : s10.reg (cSub pOutHead) = Arena.front freshAddrs .nil := by
      simpa [s10, Store.extend] using hu10Out
    simp [scCopy_exec, hO10, s11]
  have hSave3 := (scCopy (cSub pOutHead) cOutFresh).sound cGuard hSave3Exec
  have hSave3Cost : (scCopy (cSub pOutHead) cOutFresh).cost = 1 := rfl
  have hs11Heap : s11.heap = freshRows ∪ (uncovRows ∪ frame2) := hHeap3
  have hDisjFrU : freshRows.Disjoint uncovRows := fun i hf hu =>
    hDisjFrF3 i hf (Finmap.mem_union.mpr (.inl hu))
  have hDisjFrS : freshRows.Disjoint savedRows := fun i hf hs_ =>
    hDisjFrF3 i hf (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl hs_))))
  have hDisjFrFrame : freshRows.Disjoint frame := fun i hf hfr =>
    hDisjFrF3 i hf (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr hfr))))
  have hs11Size : s11.size = s.size + freshRows.keys.card := by
    rw [Store.size, hs11Heap, heap_union_card hDisjFrF3, Store.size, hHeap]
    dsimp only [frame3, frame2]
    omega
  have hUncovSub11 : HeapSub uncovRows s11.heap := by
    rw [hs11Heap]
    exact (heapSub_union_left uncovRows frame2).trans (heapSub_union_right hDisjFrF3)
  have hs11Uncov : s11.reg cUncov = Arena.front uncovAddrs .nil := by
    have : s11.reg cUncov = s10.reg cUncov := by simp [s11, Store.put]
    rw [this, hs10Extra 8]
    exact hrUncov
  obtain ⟨t, hSweep3, htHeapRaw, htKeep⟩ :=
    sweepListRoutine_runs 2 cUncov s11 uncovAddrs hUncovNd (hUncov.spine hUncovSub11) hs11Uncov
  have htHeap : t.heap = savedRows ∪ freshRows ∪ frame := by
    have hReorg : s11.heap = uncovRows ∪ (freshRows ∪ frame2) := by
      rw [hs11Heap, ← heap_union_assoc, heap_union_comm hDisjFrU, heap_union_assoc]
    rw [htHeapRaw, hReorg,
      clearedRows_union_left hUncovKeys (heapDisj_union_right (heapDisj_symm hDisjFrU) hDisjUF2)]
    rw [← heap_union_assoc, heap_union_comm hDisjFrS]
  have hRun := Routine.seq_runs cGuard hSetup3.1
    (Routine.seq_runs cGuard hPass3 (Routine.seq_runs cGuard hSave3.1 hSweep3))
  have hUncovAddrsLen : uncovAddrs.length = uncov.length := hUncov.length_eq
  have hs9BaseSize : s9.base.size = s.size := rfl
  have hs10Size : s10.size = s.size + freshRows.keys.card := hs11Size
  have hPres : ∀ j : Fin 5, t.reg (cReg ⟨j.val, by omega⟩) = s.reg (cReg ⟨j.val, by omega⟩) := by
    intro j
    rw [htKeep ⟨j.val, by omega⟩]
    change Function.update s10.reg cOutFresh _ _ = _
    rw [Function.update_of_ne (cReg_ne (fun h => by have := congrArg Fin.val h; dsimp at this; omega))]
    exact hs10Extra ⟨j.val, by omega⟩
  refine ⟨t, freshRows, freshAddrs, ?_, htHeap, heapDisj_symm hDisjFrS, hDisjFrFrame,
    hFreshCells, hFreshKeys, hFreshNd, hFreshCard, hFreshLe,
    by rw [htKeep 5]; simp [s11, Store.put],
    hPres 4, hPres 0, hPres 1, hPres 2, hPres 3⟩
  refine hRun.mono ?_ ?_
  · rw [hSetup3Cost, hSave3Cost, hUncovAddrsLen]; omega
  · simp only [hs9BaseSize, hs10Size, hs11Size]; omega

theorem stages
    (base : HeapFrame.Rows 10)
    (frame : HeapFrame.Rows 10)
    (inc : HeapSub base frame)
    (G : List SymCutGuard) (gAddrs : List ℕ)
    (markers : List TaggedPoint) (mAddrs : List ℕ)
    (vertices : List TaggedPoint) (vAddrs : List ℕ)
    (gaps : List SymGap) (gapAddrs : List ℕ)
    (s : Store CreateRegs 10)
    (hHeap : s.heap = frame)
    (hG : s.reg cInGuards = Arena.front gAddrs .nil ∧ GuardCells base frame G gAddrs)
    (hM : s.reg cInMarkers = Arena.front mAddrs .nil ∧ PtCells base frame markers mAddrs)
    (hV : s.reg cInVertices = Arena.front vAddrs .nil ∧ PtCells base frame vertices vAddrs)
    (hGaps : s.reg cInGaps = Arena.front gapAddrs .nil ∧ GapCells base frame gaps gapAddrs) :
    let sym := symCreate G markers vertices gaps
    ∃ t savedRows freshRows savedAddrs freshAddrs,
      createShortcutsRoutine.Runs s t
        ((G.length + markers.length + vertices.length + gaps.length + 1) *
          createShortcutsUnitClock)
        (s.size + 2 * G.length + markers.length + vertices.length + gaps.length) ∧
      t.heap = savedRows ∪ freshRows ∪ frame ∧
      savedRows.Disjoint freshRows ∧ savedRows.Disjoint frame ∧ freshRows.Disjoint frame ∧
      savedRows.keys = savedAddrs.toFinset ∧ savedAddrs.Nodup ∧
      savedRows.keys.card = sym.1.length ∧ savedRows.keys.card ≤ G.length ∧
      freshRows.keys = freshAddrs.toFinset ∧ freshAddrs.Nodup ∧
      freshRows.keys.card = sym.2.length ∧ freshRows.keys.card ≤ gaps.length ∧
      t.reg cOutSaved = Arena.front savedAddrs .nil ∧ GuardCells base savedRows sym.1 savedAddrs ∧
      t.reg cOutFresh = Arena.front freshAddrs .nil ∧ ShortcutCells base freshRows sym.2 freshAddrs ∧
      t.reg cInGuards = s.reg cInGuards ∧
      t.reg cInMarkers = s.reg cInMarkers ∧
      t.reg cInVertices = s.reg cInVertices ∧
      t.reg cInGaps = s.reg cInGaps := by
  let linked := symGuardScan G markers
  let uncovered := symGuardScan linked.1 vertices
  let fresh := symGapScan gaps uncovered.2
  obtain ⟨s4, savedRows, savedAddrs, hP1, hs4Heap, hDisjSFr, hSavedCells,
    hSavedKeys, hSavedNd, hSavedCard, hSavedLe, hs4Saved,
    hs4InG, hs4InM, hs4InV, hs4InGaps⟩ :=
    stage1 base frame inc G gAddrs markers mAddrs s hHeap hG hM
  obtain ⟨s8, uncovRows, uncovAddrs, hP2, hs8Heap, hDisjUF2, hUncovCells,
    hUncovKeys, hUncovNd, hUncovCard, hUncovLe, hs8Uncov, hs8Saved,
    hs8InG, hs8InM, hs8InV, hs8InGaps⟩ :=
    stage2 base frame savedRows inc linked.1 savedAddrs vertices vAddrs s4
      hs4Heap hDisjSFr hSavedCells hV.2 hs4Saved (hs4InV.trans hV.1)
  obtain ⟨t, freshRows, freshAddrs, hP3, htHeap, hDisjSF, hDisjFFr, hFreshCells,
    hFreshKeys, hFreshNd, hFreshCard, hFreshLe, htFresh, htSaved,
    htInG, htInM, htInV, htInGaps⟩ :=
    stage3 base frame savedRows uncovRows inc gaps gapAddrs uncovered.2 uncovAddrs s8
      hs8Heap hDisjSFr hDisjUF2 hGaps.2 hUncovCells hUncovKeys hUncovNd
      (hs8InGaps.trans (hs4InGaps.trans hGaps.1)) hs8Uncov
  have hWhole := Routine.seq_runs cGuard hP1 (Routine.seq_runs cGuard hP2 hP3)
  have hs4Size : s4.size = s.size + savedRows.keys.card := by
    rw [Store.size, hs4Heap, heap_union_card hDisjSFr, Store.size, hHeap]; omega
  have hs8Size : s8.size = s.size + savedRows.keys.card + uncovRows.keys.card := by
    rw [Store.size, hs8Heap, heap_union_card hDisjUF2, heap_union_card hDisjSFr, Store.size, hHeap]
    omega
  have hSavedLenLe : linked.1.length ≤ G.length := symGuardScan_hit_length_le G markers
  have hUncovLenLe : uncovered.2.length ≤ vertices.length := symGuardScan_free_length_le linked.1 vertices
  refine ⟨t, savedRows, freshRows, savedAddrs, freshAddrs, ?_,
    htHeap, hDisjSF, hDisjSFr, hDisjFFr,
    hSavedKeys, hSavedNd, hSavedCard, hSavedLe,
    hFreshKeys, hFreshNd, hFreshCard, hFreshLe,
    htSaved.trans (hs8Saved.trans hs4Saved),hSavedCells,htFresh,hFreshCells,
    htInG.trans (hs8InG.trans hs4InG),
    htInM.trans (hs8InM.trans hs4InM),
    htInV.trans (hs8InV.trans hs4InV),
    htInGaps.trans (hs8InGaps.trans hs4InGaps)⟩
  refine hWhole.mono ?_ ?_
  · let N := G.length + markers.length + vertices.length + gaps.length + 1
    have h1 : (G.length + markers.length + 1) * guardScanUnitClock ≤ N * guardScanUnitClock :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (linked.1.length + vertices.length + 1) * guardScanUnitClock ≤ N * guardScanUnitClock :=
      Nat.mul_le_mul_right _ (by omega)
    have h3 : (gaps.length + uncovered.2.length + 1) * gapScanUnitClock ≤ N * gapScanUnitClock :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : 4 * markers.length + 4 * linked.1.length + 4 * uncovered.2.length + 50 ≤ N * 100 := by
      omega
    have hTot : N * guardScanUnitClock + N * guardScanUnitClock + N * gapScanUnitClock + N * 100 =
        N * createShortcutsUnitClock := by
      unfold createShortcutsUnitClock
      ring
    change _ ≤ N * createShortcutsUnitClock
    omega
  · rw [hs4Size, hs8Size]
    omega

end DCH.Unified.Merger.MergerBands.Renew
