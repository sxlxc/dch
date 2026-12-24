module

public import DCH.Unified.Bootstrap.Functor.BucketsFrame
public import DCH.Unified.Bootstrap.PolyNavAlloc
import all DCH.Unified.Bootstrap.PolyNavAlloc
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNavAlloc
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageRepair
open DCH.Unified.Bootstrap.PolyNav
open DCH.Unified.Bootstrap.PolyNavSplit
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem safe_allocDirNode_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt point tickets owned frame resSet slot db}
    {u aLoSrc aHiSrc arity : ℕ} {dirW pgArW nodeArW : Word} {lo hi : RecordKeys.Key}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hb : SafeBuckets S c e addr point owned resSet slot db)
    (htkSub : ∀ j row, tickets.lookup j = some row → owned.lookup j = some row)
    (htkDisFl : Disjoint tickets.keys (fleetKeys resSet slot))
    (huFresh : Incidence.Ref.head u ∉ c.nodes.live)
    (huEmpty : db.heaps u = SecondaryStore.empty hp.toVerticalHeap)
    (hloSrc : KeyOwned12 tickets s.heap aLoSrc lo)
    (hhiSrc : KeyOwned12 tickets s.heap aHiSrc hi)
    (hdirW : ∀ a, dirW = .ptr a → a ∈ owned.keys \ fleetKeys resSet slot)
    (hpgArW : ∀ a, pgArW = .ptr a → a ∈ owned.keys \ fleetKeys resSet slot)
    (r0 : s.reg (nR S 0) = .ptr aLoSrc)
    (r1 : s.reg (nR S 1) = .ptr aHiSrc)
    (r2 : s.reg (nR S 2) = dirW)
    (r3 : s.reg (nR S 3) = pgArW)
    (r4 : s.reg (nR S 4) = .scalar (arity : ℝ))
    (r5 : s.reg (nR S 5) = nodeArW) :
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory)
      (r loE hiE aHdr : ℕ) (ownedR regRows owned' : Rows 12) (work : ℕ),
      (allocDirNode S).Runs s t work (s.size + S.spaceC + 9) ∧
      work ≤ S.rate + 185 ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      r ∉ owned.keys ∧ loE ∉ owned.keys ∧ hiE ∉ owned.keys ∧
      r ≠ loE ∧ r ≠ hiE ∧ loE ≠ hiE ∧
      ownedR.keys = {aHdr} ∧ ownedR.Disjoint owned ∧
      aHdr ≠ r ∧ aHdr ≠ loE ∧ aHdr ≠ hiE ∧
      regRows.Disjoint owned ∧ regRows.Disjoint ownedR ∧
      r ∉ regRows.keys ∧ loE ∉ regRows.keys ∧ hiE ∉ regRows.keys ∧
      c'.nodes.live = insert (.head u) c.nodes.live ∧
      (∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c' k ref = Registry.Native.loc c k ref) ∧
      regRows.keys = ({c'.nodes.address (.head u), c'.link .actual (.head u),
        c'.link .canonical (.head u), c'.link .settled (.head u)} : Finset ℕ) ∧
      owned'.keys = insert r (insert loE (insert hiE (ownedR.keys ∪ (regRows.keys ∪ owned.keys)))) ∧
      (∀ j ∈ owned.keys, owned'.lookup j = owned.lookup j) ∧
      NodeAt12 c' (Function.update addr u r) (Function.update loExt u loE) (Function.update hiExt u hiE)
        tickets owned' u dirW pgArW arity lo hi ∧
      (∃ rRow, owned'.lookup r = some rRow ∧ rRow 10 = nodeArW) ∧
      SafeBuckets S c' (Registry.Native.moreExtra e (.head u)) (Function.update addr u r) point
        owned' (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) db ∧
      nonFleet owned' (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) =
        nonFleet owned resSet slot + 7 ∧
      fleetCap (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) =
        fleetCap resSet slot + S.spaceC ∧
      fleetCredit (insert r resSet) (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) =
        fleetCredit resSet slot ∧
      t.reg (nR S 5) = .ptr r ∧ t.reg (nR S 6) = .ptr r ∧
      t.reg (nR S 7) = .ptr loE ∧ t.reg (nR S 8) = .ptr hiE ∧
      (∀ k : Fin 20, (k.val ≤ 4 ∨ 9 ≤ k.val) → k ≠ 17 → t.reg (nR S k) = s.reg (nR S k)) ∧
      (∀ j ∈ regRows.keys, ∀ row, owned'.lookup j = some row →
        ∀ fk : Fin 6, ∀ a, row (Fin.castAdd 6 fk) = .ptr a → a ∈ regRows.keys ∪ {r}) := by
  let r := s.heap.keys.sup Nat.succ
  have hrFresh : r ∉ s.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  let s1 : Store (NavRegs S) 12 := ⟨Function.update s.reg (nR S 6) (.ptr r), s.heap.insert r (fun _ => .nil)⟩
  have step1 : (Barrier.allocReg (nR S 6)).Runs s s1 1 (s.size + 1) := Barrier.allocReg_runs s (nR S 6)
  have hs1Keys : s1.heap.keys = insert r s.heap.keys := rows_keys_insert s.heap r _
  let loE := s1.heap.keys.sup Nat.succ
  have hloEFresh : loE ∉ s1.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  have hloENeR : loE ≠ r := fun eq => hloEFresh (by rw [eq, hs1Keys]; exact Finset.mem_insert_self r _)
  let s2a : Store (NavRegs S) 12 := ⟨Function.update s1.reg (nR S 7) (.ptr loE), s1.heap.insert loE (fun _ => .nil)⟩
  have step2a : (Barrier.allocReg (nR S 7)).Runs s1 s2a 1 (s1.size + 1) := Barrier.allocReg_runs s1 (nR S 7)
  have haLoSrcIn : aLoSrc ∈ s.heap.keys := by obtain ⟨_, rd, _⟩ := hloSrc; exact Finmap.mem_of_lookup_eq_some rd
  have haLoSrcNeR : aLoSrc ≠ r := fun eq => hrFresh (eq ▸ haLoSrcIn)
  have haLoSrcNeLoE : aLoSrc ≠ loE := fun eq => hloEFresh (hs1Keys ▸ Finset.mem_insert_of_mem (eq ▸ haLoSrcIn))
  have hloSrc2a : KeyOwned12 tickets s2a.heap aLoSrc lo :=
    hloSrc.mono ((Finmap.lookup_insert_of_ne _ haLoSrcNeLoE).trans (Finmap.lookup_insert_of_ne _ haLoSrcNeR))
  obtain ⟨rowLoE, hev2b, hkeyLo2b, _, hloEKeep⟩ := copyKeyFields_owned_exec S (nR S 0) (nR S 7) (nR S 17)
    (nR_ne (by decide : (0 : Fin 20) ≠ 17)) (nR_ne (by decide : (7 : Fin 20) ≠ 17)) s2a
    ((Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 7)) ..).trans
      ((Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 6)) ..).trans r0))
    (Function.update_self ..) hloSrc2a (Finmap.lookup_insert ..)
    rfl rfl rfl rfl rfl rfl haLoSrcNeLoE
  let s2b : Store (NavRegs S) 12 := ⟨Function.update s2a.reg (nR S 17) (rowLoE 5), s2a.heap.insert loE rowLoE⟩
  have step2b := ((copyKeyFields S (nR S 0) (nR S 7) (nR S 17)).sound (nR S 17) hev2b).1
  have hs2bKeys : s2b.heap.keys = insert loE (insert r s.heap.keys) := by
    change (s2a.heap.insert loE rowLoE).keys = _
    rw [rows_keys_insert]; change insert loE (s1.heap.insert loE _).keys = _
    rw [rows_keys_insert, Finset.insert_idem, hs1Keys]
  let hiE := s2b.heap.keys.sup Nat.succ
  have hhiEFresh : hiE ∉ s2b.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  have hhiENeLoE : hiE ≠ loE := fun eq => hhiEFresh (by rw [eq, hs2bKeys]; exact Finset.mem_insert_self loE _)
  have hhiENeR : hiE ≠ r := fun eq => hhiEFresh (by rw [eq, hs2bKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self r _))
  let s3a : Store (NavRegs S) 12 := ⟨Function.update s2b.reg (nR S 8) (.ptr hiE), s2b.heap.insert hiE (fun _ => .nil)⟩
  have step3a : (Barrier.allocReg (nR S 8)).Runs s2b s3a 1 (s2b.size + 1) := Barrier.allocReg_runs s2b (nR S 8)
  have haHiSrcIn : aHiSrc ∈ s.heap.keys := by obtain ⟨_, rd, _⟩ := hhiSrc; exact Finmap.mem_of_lookup_eq_some rd
  have haHiSrcNeR : aHiSrc ≠ r := fun eq => hrFresh (eq ▸ haHiSrcIn)
  have haHiSrcNeLoE : aHiSrc ≠ loE := fun eq => hloEFresh (hs1Keys ▸ Finset.mem_insert_of_mem (eq ▸ haHiSrcIn))
  have haHiSrcNeHiE : aHiSrc ≠ hiE := fun eq => hhiEFresh (hs2bKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (eq ▸ haHiSrcIn)))
  have hhiSrc3a : KeyOwned12 tickets s3a.heap aHiSrc hi :=
    hhiSrc.mono ((Finmap.lookup_insert_of_ne _ haHiSrcNeHiE).trans
      ((Finmap.lookup_insert_of_ne _ haHiSrcNeLoE).trans
        ((Finmap.lookup_insert_of_ne _ haHiSrcNeLoE).trans (Finmap.lookup_insert_of_ne _ haHiSrcNeR))))
  obtain ⟨rowHiE, hev3b, hkeyHi3b, _, hhiEKeep⟩ := copyKeyFields_owned_exec S (nR S 1) (nR S 8) (nR S 17)
    (nR_ne (by decide : (1 : Fin 20) ≠ 17)) (nR_ne (by decide : (8 : Fin 20) ≠ 17)) s3a
    ((Function.update_of_ne (nR_ne (by decide : (1 : Fin 20) ≠ 8)) ..).trans
      ((Function.update_of_ne (nR_ne (by decide : (1 : Fin 20) ≠ 17)) ..).trans
        ((Function.update_of_ne (nR_ne (by decide : (1 : Fin 20) ≠ 7)) ..).trans
          ((Function.update_of_ne (nR_ne (by decide : (1 : Fin 20) ≠ 6)) ..).trans r1))))
    (Function.update_self ..) hhiSrc3a (Finmap.lookup_insert ..)
    rfl rfl rfl rfl rfl rfl haHiSrcNeHiE
  let s3b : Store (NavRegs S) 12 := ⟨Function.update s3a.reg (nR S 17) (rowHiE 5), s3a.heap.insert hiE rowHiE⟩
  have step3b := ((copyKeyFields S (nR S 1) (nR S 8) (nR S 17)).sound (nR S 17) hev3b).1
  have hs3bHeap : s3b.heap = ((s.heap.insert r (fun _ => .nil)).insert loE rowLoE).insert hiE rowHiE := by
    apply Finmap.ext_lookup; intro x
    change (((s2a.heap.insert loE rowLoE).insert hiE (fun _ => .nil)).insert hiE rowHiE).lookup x = _
    by_cases hxH : x = hiE
    · subst hxH; simp
    · rw [Finmap.lookup_insert_of_ne _ hxH, Finmap.lookup_insert_of_ne _ hxH, Finmap.lookup_insert_of_ne _ hxH]
      by_cases hxL : x = loE
      · subst hxL; simp
      · rw [Finmap.lookup_insert_of_ne _ hxL, Finmap.lookup_insert_of_ne _ hxL]
        exact (Finmap.lookup_insert_of_ne _ hxL).symm
  have hrNotOwn : r ∉ owned.keys := fun hm => hrFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
  have hrNotFrame : r ∉ frame.keys := fun hm => hrFresh (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ hm)
  have hloENotS : loE ∉ s.heap.keys := fun hm => hloEFresh (hs1Keys ▸ Finset.mem_insert_of_mem hm)
  have hloENotOwn : loE ∉ owned.keys := fun hm => hloENotS (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
  have hloENotFrame : loE ∉ frame.keys := fun hm => hloENotS (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ hm)
  have hhiENotS : hiE ∉ s.heap.keys := fun hm => hhiEFresh (hs2bKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
  have hhiENotOwn : hiE ∉ owned.keys := fun hm => hhiENotS (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
  have hhiENotFrame : hiE ∉ frame.keys := fun hm => hhiENotS (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ hm)
  have hs3b_nR : ∀ k : Fin 20, k ≠ 6 → k ≠ 7 → k ≠ 8 → k ≠ 17 → s3b.reg (nR S k) = s.reg (nR S k) := by
    intro k h6 h7 h8 h17
    change Function.update (Function.update (Function.update (Function.update (Function.update s.reg
      (nR S 6) (.ptr r)) (nR S 7) (.ptr loE)) (nR S 17) (rowLoE 5)) (nR S 8) (.ptr hiE))
      (nR S 17) (rowHiE 5) (nR S k) = _
    rw [Function.update_of_ne (nR_ne h17), Function.update_of_ne (nR_ne h8),
      Function.update_of_ne (nR_ne h17), Function.update_of_ne (nR_ne h7),
      Function.update_of_ne (nR_ne h6)]
  have hs3b_2 : s3b.reg (nR S 2) = dirW := (hs3b_nR 2 (by decide) (by decide) (by decide) (by decide)).trans r2
  have hs3b_3 : s3b.reg (nR S 3) = pgArW := (hs3b_nR 3 (by decide) (by decide) (by decide) (by decide)).trans r3
  have hs3b_4 : s3b.reg (nR S 4) = .scalar (arity : ℝ) := (hs3b_nR 4 (by decide) (by decide) (by decide) (by decide)).trans r4
  have hs3b_5 : s3b.reg (nR S 5) = nodeArW := (hs3b_nR 5 (by decide) (by decide) (by decide) (by decide)).trans r5
  have hs3b_6 : s3b.reg (nR S 6) = .ptr r := by
    simp [s3b, s3a, s2b, s2a, s1, nR_ne (by decide : (6 : Fin 20) ≠ 17),
      nR_ne (by decide : (6 : Fin 20) ≠ 8), nR_ne (by decide : (6 : Fin 20) ≠ 7)]
  have hs3b_7 : s3b.reg (nR S 7) = .ptr loE := by
    simp [s3b, s3a, s2b, s2a, nR_ne (by decide : (7 : Fin 20) ≠ 17), nR_ne (by decide : (7 : Fin 20) ≠ 8)]
  have hs3b_8 : s3b.reg (nR S 8) = .ptr hiE := by
    simp [s3b, s3a, nR_ne (by decide : (8 : Fin 20) ≠ 17)]
  let rRowInit : Fin 12 → Word :=
    Function.update (Function.update (Function.update (Function.update (Function.update
      (Function.update (fun _ : Fin 12 => Word.nil) 0 dirW) 4 pgArW) 5 (.ptr loE)) 6 (.ptr hiE))
      7 (.scalar (arity : ℝ))) 10 nodeArW
  have hr3bRd : s3b.heap.lookup r = some (fun _ => .nil) := by
    rw [hs3bHeap, Finmap.lookup_insert_of_ne _ hhiENeR.symm, Finmap.lookup_insert_of_ne _ hloENeR.symm,
      Finmap.lookup_insert]
  let s4 : Store (NavRegs S) 12 :=
    ⟨Function.update s3b.reg (embSec S ⟨0, by have := S.hregs; omega⟩) (.ptr r), s3b.heap.insert r rRowInit⟩
  have hev4 : (allocDirInit S).exec s3b = some s4 := by
    simp only [allocDirInit, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs3b_2, hs3b_3, hs3b_4, hs3b_5, hs3b_6, hs3b_7, hs3b_8, hr3bRd, Finmap.lookup_insert,
      Option.bind_some, Pure.pure, Bind.bind]
    congr 1
    refine PointerMachine.Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
    apply Finmap.ext_lookup; intro x
    by_cases hx : x = r
    · subst hx; simp [rRowInit]
    · simp [Finmap.lookup_insert_of_ne _ hx]
  have step4 := ((allocDirInit S).sound (nR S 17) hev4).1
  have hs4_nR : ∀ k : Fin 20, s4.reg (nR S k) = s3b.reg (nR S k) := fun k =>
    Function.update_of_ne (nR_ne_embSec S k _) ..
  have hs4_rRd : s4.heap.lookup r = some rRowInit := Finmap.lookup_insert ..
  obtain ⟨t5Sub, aHdr, ownedR, wCre, run5Sub, ht5SubH, hownRDisS4, hatR, ⟨aRow0, haRow0Rd, ha3, ha5, ha10, ha11⟩, _, hwCre⟩ :=
    S.create_runs ⟨s4.reg ∘ embSec S, s4.heap⟩ s4.heap r rRowInit rfl hs4_rRd (by simp [s4])
  obtain ⟨s5, step5, hs5h, _, hs5Out⟩ := regMap_emb_runs S.create (embSec S) s4 run5Sub
  have hs5_nR : ∀ k : Fin 20, s5.reg (nR S k) = s3b.reg (nR S k) := fun k =>
    (hs5Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embSec S k j hj.symm)).trans (hs4_nR k)
  have hownRKeys : ownedR.keys = {aHdr} := S.empty_keys hatR
  have haHdrInR : aHdr ∈ ownedR.keys := hownRKeys ▸ Finset.mem_singleton_self aHdr
  have hownRNotS4 : ∀ x ∈ ownedR.keys, x ∉ s4.heap.keys := fun x hx hm =>
    hownRDisS4 x (Finmap.mem_keys.mp hx) (Finmap.mem_keys.mp hm)
  have hs4Keys : s4.heap.keys = insert hiE (insert loE (insert r s.heap.keys)) := by
    change (s3b.heap.insert r rRowInit).keys = _
    rw [rows_keys_insert, hs3bHeap, rows_keys_insert, rows_keys_insert, rows_keys_insert]
    ext x; simp only [Finset.mem_insert]
    constructor
    · rintro (rfl | rfl | rfl | rfl | h)
      · exact .inr (.inr (.inl rfl))
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr h))
    · rintro (rfl | rfl | rfl | h)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inr h)))
  have hownRDisOwn : ownedR.Disjoint owned := fun x h1 h2 =>
    hownRNotS4 x (Finmap.mem_keys.mpr h1) (hs4Keys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr h2)))))
  have hownRDisFrame : ownedR.Disjoint frame := fun x h1 h2 =>
    hownRNotS4 x (Finmap.mem_keys.mpr h1) (hs4Keys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (by rw [hheap, Finmap.keys_union]; exact Finset.mem_union_right _ (Finmap.mem_keys.mpr h2)))))
  have haHdrNeR : aHdr ≠ r := fun eq => hownRNotS4 aHdr haHdrInR (by rw [eq, hs4Keys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self r _)))
  have haHdrNeLoE : aHdr ≠ loE := fun eq => hownRNotS4 aHdr haHdrInR (by rw [eq, hs4Keys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self loE _))
  have haHdrNeHiE : aHdr ≠ hiE := fun eq => hownRNotS4 aHdr haHdrInR (by rw [eq, hs4Keys]; exact Finset.mem_insert_self hiE _)
  let s6 := ((s5.put (embRegN S 0) (.ptr r)).put (embRegN S 1) .nil).put (embRegN S 2) .nil
  have hne_0_1 : embRegN S 0 ≠ embRegN S 1 := (embRegN S).injective.ne (by decide)
  have hne_0_2 : embRegN S 0 ≠ embRegN S 2 := (embRegN S).injective.ne (by decide)
  have hne_1_2 : embRegN S 1 ≠ embRegN S 2 := (embRegN S).injective.ne (by decide)
  have hev6 : (allocDirPrepReg S).exec s5 = some s6 := by
    simp only [allocDirPrepReg, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs5_nR 6, hs3b_6, Option.bind_some]
    rfl
  have step6 := ((allocDirPrepReg S).sound (nR S 17) hev6).1
  have hs6_emb0 : s6.reg (embRegN S 0) = .ptr r := by simp [s6, Store.put, hne_0_2, hne_0_1]
  have hs6_emb1 : s6.reg (embRegN S 1) = .nil := by simp [s6, Store.put, hne_1_2]
  have hs6_emb2 : s6.reg (embRegN S 2) = .nil := by simp [s6, Store.put]
  have hs6_nR : ∀ k : Fin 20, s6.reg (nR S k) = s3b.reg (nR S k) := fun k => by
    simp [s6, Store.put, nR_ne_embRegN S k 2, nR_ne_embRegN S k 1, nR_ne_embRegN S k 0, hs5_nR k]
  let rRowSec : Fin 12 → Word := Function.update (Function.update rRowInit 1 (.ptr aHdr)) 2 (.ptr aHdr)
  let ownedBase3 : Rows 12 := ((owned.insert r rRowSec).insert loE rowLoE).insert hiE rowHiE
  let ownedPre : Rows 12 := ownedR ∪ ownedBase3
  have hbase3DisF : ownedBase3.Disjoint frame := by
    intro x h1 h2
    have h1k : x ∈ ownedBase3.keys := Finmap.mem_keys.mpr h1
    simp only [ownedBase3, rows_keys_insert, Finset.mem_insert] at h1k
    rcases h1k with rfl | rfl | rfl | hm
    · exact hhiENotFrame (Finmap.mem_keys.mpr h2)
    · exact hloENotFrame (Finmap.mem_keys.mpr h2)
    · exact hrNotFrame (Finmap.mem_keys.mpr h2)
    · exact hdisOF x (Finmap.mem_keys.mp hm) h2
  have hownPreDisF : ownedPre.Disjoint frame := fun x h1 h2 =>
    (Finmap.mem_union.mp h1).elim (fun h => hownRDisFrame x h h2) (fun h => hbase3DisF x h h2)
  have hownRDisBase3 : ownedR.Disjoint ownedBase3 := by
    intro x h1 h2
    have h1k : x ∈ ownedR.keys := Finmap.mem_keys.mpr h1
    have h2k : x ∈ ownedBase3.keys := Finmap.mem_keys.mpr h2
    rw [hownRKeys, Finset.mem_singleton] at h1k; subst x
    simp only [ownedBase3, rows_keys_insert, Finset.mem_insert] at h2k
    rcases h2k with h | h | h | hm
    · exact haHdrNeHiE h
    · exact haHdrNeLoE h
    · exact haHdrNeR h
    · exact hownRDisOwn aHdr (Finmap.mem_keys.mp haHdrInR) (Finmap.mem_keys.mp hm)
  have hs6HeapEq : s6.heap = ownedPre ∪ frame := by
    change s5.heap = _
    rw [hs5h, ht5SubH]
    apply Finmap.ext_lookup; intro x
    by_cases hxR : x ∈ ownedR
    · rw [Finmap.lookup_union_left hxR, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hxR)),
        Finmap.lookup_union_left hxR]
    · rw [Finmap.lookup_union_right hxR]
      by_cases hxF : x ∈ frame
      · have hneR : x ≠ r := fun eq => hrNotFrame (eq ▸ Finmap.mem_keys.mpr hxF)
        have hneLo : x ≠ loE := fun eq => hloENotFrame (eq ▸ Finmap.mem_keys.mpr hxF)
        have hneHi : x ≠ hiE := fun eq => hhiENotFrame (eq ▸ Finmap.mem_keys.mpr hxF)
        have hnotPre : x ∉ ownedPre := fun hm => hownPreDisF x hm hxF
        have hnotOwn : x ∉ owned := fun hm => hdisOF x hm hxF
        rw [Finmap.lookup_union_right hnotPre, Finmap.lookup_insert_of_ne _ hneR]
        change (s3b.heap.insert r rRowInit).lookup x = _
        rw [Finmap.lookup_insert_of_ne _ hneR, hs3bHeap, Finmap.lookup_insert_of_ne _ hneHi,
          Finmap.lookup_insert_of_ne _ hneLo, Finmap.lookup_insert_of_ne _ hneR, hheap,
          Finmap.lookup_union_right hnotOwn]
      · have hxBase : x ∈ ownedPre ↔ x ∈ ownedBase3 := by
          simp [ownedPre, Finmap.mem_union, hxR]
        by_cases hxB : x ∈ ownedBase3
        · rw [Finmap.lookup_union_left (hxBase.mpr hxB), Finmap.lookup_union_right hxR]
          by_cases hxr : x = r
          · subst hxr
            rw [Finmap.lookup_insert, Finmap.lookup_insert_of_ne _ hhiENeR.symm,
              Finmap.lookup_insert_of_ne _ hloENeR.symm, Finmap.lookup_insert]
          · rw [Finmap.lookup_insert_of_ne _ hxr]
            change (s3b.heap.insert r rRowInit).lookup x = _
            rw [Finmap.lookup_insert_of_ne _ hxr, hs3bHeap]
            by_cases hxH : x = hiE
            · subst hxH; simp [ownedBase3]
            · rw [Finmap.lookup_insert_of_ne _ hxH, Finmap.lookup_insert_of_ne _ hxH]
              by_cases hxL : x = loE
              · subst hxL; simp
              · rw [Finmap.lookup_insert_of_ne _ hxL, Finmap.lookup_insert_of_ne _ hxL,
                  Finmap.lookup_insert_of_ne _ hxr, Finmap.lookup_insert_of_ne _ hxr, hheap]
                by_cases hxO : x ∈ owned
                · rw [Finmap.lookup_union_left hxO]
                · rw [Finmap.lookup_union_right hxO, Finmap.lookup_eq_none.mpr hxF, Finmap.lookup_eq_none.mpr hxO]
        · have hnotPre : x ∉ ownedPre := fun hm => hxB (hxBase.mp hm)
          rw [Finmap.lookup_union_right hnotPre, Finmap.lookup_eq_none.mpr hxF]
          have hneR : x ≠ r := fun eq => hxB (by subst eq; simp [ownedBase3])
          have hneLo : x ≠ loE := fun eq => hxB (by subst eq; simp [ownedBase3])
          have hneHi : x ≠ hiE := fun eq => hxB (by subst eq; simp [ownedBase3])
          have hnotOwn : x ∉ owned := fun hm => hxB (by simp [ownedBase3, hm])
          rw [Finmap.lookup_insert_of_ne _ hneR]
          change (s3b.heap.insert r rRowInit).lookup x = none
          rw [Finmap.lookup_insert_of_ne _ hneR, hs3bHeap, Finmap.lookup_insert_of_ne _ hneHi,
            Finmap.lookup_insert_of_ne _ hneLo, Finmap.lookup_insert_of_ne _ hneR, hheap,
            Finmap.lookup_union_right hnotOwn, Finmap.lookup_eq_none.mpr hxF]
  have hownPreKeys : ownedPre.keys = insert hiE (insert loE (insert r (ownedR.keys ∪ owned.keys))) := by
    simp only [ownedPre, ownedBase3, Finmap.keys_union, rows_keys_insert]
    ext x; simp only [Finset.mem_union, Finset.mem_insert]
    constructor
    · rintro (hR | rfl | rfl | rfl | hO)
      · exact .inr (.inr (.inr (.inl hR)))
      · exact .inl rfl
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inr hO)))
    · rintro (rfl | rfl | rfl | hR | hO)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inl hR
      · exact .inr (.inr (.inr (.inr hO)))
  have hownPre6 : ∀ j row, ownedPre.lookup j = some row →
      ∀ fk : Fin 6, ∀ a, row (Fin.castAdd 6 fk) = .ptr a → a ∈ ownedPre.keys := by
    intro j row rd fk a hf
    by_cases hjR : j ∈ ownedR
    · rw [Finmap.lookup_union_left hjR] at rd
      have hcl := S.closed_ptrs hatR j row rd (Fin.castAdd 4 fk)
      have hnot35 : j = aHdr → Fin.castAdd 4 fk ≠ 3 ∧ Fin.castAdd 4 fk ≠ 5 := by
        intro eq; subst eq
        have hreq : row = aRow0 := Option.some.inj (rd.symm.trans haRow0Rd)
        subst hreq
        constructor
        · intro h3
          have h3' : Fin.castAdd 6 fk = (3 : Fin 12) := Fin.ext (by have := congrArg Fin.val h3; simpa using this)
          rw [h3', ha3] at hf; cases hf
        · intro h5
          have h5' : Fin.castAdd 6 fk = (5 : Fin 12) := Fin.ext (by have := congrArg Fin.val h5; simpa using this)
          rw [h5', ha5] at hf; cases hf
      have hcast : Fin.castAdd 2 (Fin.castAdd 4 fk) = Fin.castAdd 6 fk := Fin.ext rfl
      have haInR := (hcl hnot35 a (hcast.symm ▸ hf)).1
      rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ haInR)))
    · rw [Finmap.lookup_union_right hjR] at rd
      by_cases hjHi : j = hiE
      · subst j
        have heq : row = rowHiE := Option.some.inj (rd.symm.trans (Finmap.lookup_insert ..))
        subst row
        have htkA := hkeyHi3b.ptrs rowHiE (Finmap.lookup_insert ..) (Fin.castAdd 4 fk) a (by exact hf)
        have haO : a ∈ owned.keys := by
          obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp htkA)
          exact Finmap.mem_of_lookup_eq_some (htkSub a r0 rd0)
        rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ haO)))
      · rw [Finmap.lookup_insert_of_ne _ hjHi] at rd
        by_cases hjLo : j = loE
        · subst j
          have heq : row = rowLoE := Option.some.inj (rd.symm.trans (Finmap.lookup_insert ..))
          subst row
          have htkA := hkeyLo2b.ptrs rowLoE (Finmap.lookup_insert ..) (Fin.castAdd 4 fk) a (by exact hf)
          have haO : a ∈ owned.keys := by
            obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp htkA)
            exact Finmap.mem_of_lookup_eq_some (htkSub a r0 rd0)
          rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ haO)))
        · rw [Finmap.lookup_insert_of_ne _ hjLo] at rd
          by_cases hjr : j = r
          · subst j
            have heq : row = rRowSec := Option.some.inj (rd.symm.trans (Finmap.lookup_insert ..))
            subst row
            fin_cases fk <;> simp [rRowSec, rRowInit] at hf
            · have haO := (Finset.mem_sdiff.mp (hdirW a hf)).1
              rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ haO)))
            · subst hf; rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ haHdrInR)))
            · subst hf; rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ haHdrInR)))
            · have haO := (Finset.mem_sdiff.mp (hpgArW a hf)).1
              rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ haO)))
            · subst hf; rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_self loE _)
          · rw [Finmap.lookup_insert_of_ne _ hjr] at rd
            have haO := hb.closed6 j row rd fk a hf
            rw [hownPreKeys]; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ haO)))
  have hrInPre : r ∈ ownedPre.keys := hownPreKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self r _))
  obtain ⟨t7Sub, regRows, d, f, run7Sub, ht7SubH, hregDisPre, hregDisF, hbuilt, hregKeys, hregExt, ht7Sub3, _⟩ :=
    regAlloc12_runs (.head u) r ⟨s6.reg ∘ embRegN S, s6.heap⟩ hs6HeapEq hownPreDisF
      hownPre6 hrInPre hs6_emb0
      (fun a eq => by change s6.reg (embRegN S 1) = .ptr a at eq; rw [hs6_emb1] at eq; cases eq)
      (fun a eq => by change s6.reg (embRegN S 2) = .ptr a at eq; rw [hs6_emb2] at eq; cases eq)
  obtain ⟨s7, step7, hs7h, hs7Emb, hs7Out⟩ := regMap_emb_runs (regAlloc12 true) (embRegN S) s6 run7Sub
  have hs7_nR : ∀ k : Fin 20, s7.reg (nR S k) = s3b.reg (nR S k) := fun k =>
    (hs7Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embRegN S k j hj.symm)).trans (hs6_nR k)
  have hs7_emb3 : s7.reg (embRegN S 3) = .ptr d := (hs7Emb 3).trans ht7Sub3
  have hrNotReg : r ∉ regRows := fun hm => hregDisPre r hm (Finmap.mem_keys.mp hrInPre)
  have hloENotReg : loE ∉ regRows.keys := fun hm =>
    hregDisPre loE (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (hownPreKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self loE _)))
  have hhiENotReg : hiE ∉ regRows.keys := fun hm =>
    hregDisPre hiE (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (hownPreKeys ▸ Finset.mem_insert_self hiE _))
  have hrPreRd : ownedPre.lookup r = some rRowSec := by
    have hrNotOwnR : r ∉ ownedR := fun hm => haHdrNeR (Finset.mem_singleton.mp (hownRKeys ▸ Finmap.mem_keys.mpr hm)).symm
    rw [Finmap.lookup_union_right hrNotOwnR, Finmap.lookup_insert_of_ne _ hhiENeR.symm,
      Finmap.lookup_insert_of_ne _ hloENeR.symm, Finmap.lookup_insert]
  have hr7Rd : s7.heap.lookup r = some rRowSec := by
    rw [hs7h, ht7SubH, Finmap.lookup_union_right hrNotReg,
      Finmap.lookup_union_left (Finmap.mem_keys.mp hrInPre), hrPreRd]
  let rRowFinal : Fin 12 → Word := Function.update rRowSec 8 (.ptr d)
  let t : Store (NavRegs S) 12 := ⟨Function.update s7.reg (nR S 5) (.ptr r), s7.heap.insert r rRowFinal⟩
  have hev8 : (allocDirFinish S).exec s7 = some t := by
    simp only [allocDirFinish, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs7_nR 6, hs3b_6, hs7_emb3, hr7Rd, Option.bind_some, Pure.pure, Bind.bind]
    rfl
  have step8 := ((allocDirFinish S).sound (nR S 17) hev8).1
  have hfull := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2a
    (Routine.seq_runs (nR S 17) step2b
    (Routine.seq_runs (nR S 17) step3a
    (Routine.seq_runs (nR S 17) step3b
    (Routine.seq_runs (nR S 17) step4
    (Routine.seq_runs (nR S 17) step5
    (Routine.seq_runs (nR S 17) step6
    (Routine.seq_runs (nR S 17) step7 step8))))))))
  have hs1Sz : s1.size = s.size + 1 := by
    change s1.heap.keys.card = s.heap.keys.card + 1; rw [hs1Keys, Finset.card_insert_of_notMem hrFresh]
  have hs2aSz : s2a.size = s.size + 2 := by
    change (s1.heap.insert loE _).keys.card = _
    rw [rows_keys_insert, Finset.card_insert_of_notMem hloEFresh]; exact congrArg (· + 1) hs1Sz
  have hs2bSz : s2b.size = s.size + 2 := by
    change s2b.heap.keys.card = s.heap.keys.card + 2
    rw [hs2bKeys, Finset.card_insert_of_notMem (by rw [← hs1Keys]; exact hloEFresh),
      Finset.card_insert_of_notMem hrFresh]
  have hs3aSz : s3a.size = s.size + 3 := by
    change (s2b.heap.insert hiE _).keys.card = _
    rw [rows_keys_insert, Finset.card_insert_of_notMem hhiEFresh]; exact congrArg (· + 1) hs2bSz
  have hs3bSz : s3b.size = s.size + 3 := by
    have h3bK : s3b.heap.keys = insert hiE s2b.heap.keys := by
      rw [hs3bHeap, rows_keys_insert, rows_keys_insert, rows_keys_insert, hs2bKeys]
    change s3b.heap.keys.card = _
    rw [h3bK, Finset.card_insert_of_notMem hhiEFresh]; exact congrArg (· + 1) hs2bSz
  have hs4Sz : s4.size = s.size + 3 := by
    change s4.heap.keys.card = _
    rw [hs4Keys, ← hs2bKeys, Finset.card_insert_of_notMem hhiEFresh]; exact congrArg (· + 1) hs2bSz
  have hs5Sz : s5.size = s.size + 4 := by
    change s5.heap.keys.card = _
    rw [hs5h, ht5SubH, rows_union_card (by
      intro x h1 h2
      have h2k : x ∈ s4.heap.keys := by
        have hm := Finmap.mem_keys.mpr h2
        rw [rows_keys_insert] at hm
        rcases Finset.mem_insert.mp hm with rfl | h
        · exact Finmap.mem_of_lookup_eq_some hs4_rRd
        · exact h
      exact hownRDisS4 x h1 (Finmap.mem_keys.mp h2k)), hownRKeys, Finset.card_singleton]
    have hcardIns : (s4.heap.insert r rRowSec).keys.card = s4.heap.keys.card := by
      rw [rows_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_of_lookup_eq_some hs4_rRd)]
    rw [hcardIns]; change 1 + s4.size = _; omega
  have hs6Sz : s6.size = s.size + 4 := hs5Sz
  have hs7Sz : s7.size = s.size + 8 := by
    have hdisRF : regRows.Disjoint (ownedPre ∪ frame) := fun x h1 h2 =>
      (Finmap.mem_union.mp h2).elim (hregDisPre x h1) (hregDisF x h1)
    change s7.heap.keys.card = _
    rw [hs7h, ht7SubH, rows_union_card hdisRF, ← hs6HeapEq, hregKeys,
      List.toFinset_card_of_nodup hbuilt.distinct]
    simp only [Registry.Native.addresses, Registry.Native.lanes, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil]
    change 4 + s6.size = _; omega
  let owned' : Rows 12 := (regRows ∪ ownedPre).insert r rRowFinal
  have hown'DisF : owned'.Disjoint frame := by
    intro x h1 h2
    have h1k := Finmap.mem_keys.mpr h1
    rw [rows_keys_insert, Finset.mem_insert] at h1k
    rcases h1k with rfl | hm
    · exact hrNotFrame (Finmap.mem_keys.mpr h2)
    · exact (Finmap.mem_union.mp (Finmap.mem_keys.mp hm)).elim (fun h => hregDisF x h h2) (fun h => hownPreDisF x h h2)
  have htHeapEq : t.heap = owned' ∪ frame := by
    change s7.heap.insert r rRowFinal = _
    rw [hs7h, ht7SubH, ← Finmap.union_assoc, insert_union_left]
  have hregDisOwn : regRows.Disjoint owned := fun x h1 h2 =>
    hregDisPre x h1 (Finmap.mem_keys.mp (hownPreKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finmap.mem_keys.mpr h2))))))
  have hregDisOwnR : regRows.Disjoint ownedR := fun x h1 h2 =>
    hregDisPre x h1 (Finmap.mem_keys.mp (hownPreKeys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finmap.mem_keys.mpr h2))))))
  have hown'Keys : owned'.keys = insert r (insert loE (insert hiE (ownedR.keys ∪ (regRows.keys ∪ owned.keys)))) := by
    simp only [owned', rows_keys_insert, Finmap.keys_union, hownPreKeys]
    ext x; simp only [Finset.mem_insert, Finset.mem_union]
    constructor
    · rintro (rfl | hReg | rfl | rfl | rfl | hOR | hO)
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inr (.inl hReg))))
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inl rfl)
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inl hOR)))
      · exact .inr (.inr (.inr (.inr (.inr hO))))
    · rintro (rfl | rfl | rfl | hOR | hReg | hO)
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inl rfl)))
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inr (.inr (.inl hOR)))))
      · exact .inr (.inl hReg)
      · exact .inr (.inr (.inr (.inr (.inr (.inr hO)))))
  have hown'LookupOld : ∀ j ∈ owned.keys, owned'.lookup j = owned.lookup j := by
    intro j hj
    have hneR : j ≠ r := fun eq => hrNotOwn (eq ▸ hj)
    have hneLo : j ≠ loE := fun eq => hloENotOwn (eq ▸ hj)
    have hneHi : j ≠ hiE := fun eq => hhiENotOwn (eq ▸ hj)
    have hnotReg : j ∉ regRows := fun hm => hregDisOwn j hm (Finmap.mem_keys.mp hj)
    have hnotOwnR : j ∉ ownedR := fun hm => hownRDisOwn j hm (Finmap.mem_keys.mp hj)
    simp only [owned', ownedPre, ownedBase3]
    rw [Finmap.lookup_insert_of_ne _ hneR, Finmap.lookup_union_right hnotReg,
      Finmap.lookup_union_right hnotOwnR, Finmap.lookup_insert_of_ne _ hneHi,
      Finmap.lookup_insert_of_ne _ hneLo, Finmap.lookup_insert_of_ne _ hneR]
  have hregPre : Registry.Native.At c e (Barrier.projectN 6 ownedPre) db.links := by
    refine hb.reg.mono (fun k ref href => ?_)
    have hmemO := hb.regIn k ref href
    have hneR : Registry.Native.loc c k ref ≠ r := fun eq => hrNotOwn (eq ▸ hmemO)
    have hneLo : Registry.Native.loc c k ref ≠ loE := fun eq => hloENotOwn (eq ▸ hmemO)
    have hneHi : Registry.Native.loc c k ref ≠ hiE := fun eq => hhiENotOwn (eq ▸ hmemO)
    have hnotOwnR : Registry.Native.loc c k ref ∉ ownedR := fun hm => hownRDisOwn _ hm (Finmap.mem_keys.mp hmemO)
    rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
    simp only [ownedPre, ownedBase3]
    rw [Finmap.lookup_union_right hnotOwnR, Finmap.lookup_insert_of_ne _ hneHi,
      Finmap.lookup_insert_of_ne _ hneLo, Finmap.lookup_insert_of_ne _ hneR]
  let c' := Registry.Native.extendedDirectory c (.head u) (Registry.Native.index d f)
    (hbuilt.fresh_for hregPre) hbuilt.injective
  have hc'Live : c'.nodes.live = insert (.head u) c.nodes.live := rfl
  have hc'Loc : ∀ k ref, Registry.Native.loc c' k ref =
      if ref = .head u then Registry.Native.index d f k else Registry.Native.loc c k ref := by
    intro k ref; cases k <;> exact Function.update_apply ..
  have hc'Stable : ∀ k ref, ref ∈ c.nodes.live →
      Registry.Native.loc c' k ref = Registry.Native.loc c k ref := fun k ref href => by
    rw [hc'Loc, ite_eq_right (fun eq => huFresh (by rw [← eq]; exact href))]
  have hc'HeadD : c'.nodes.address (.head u) = d := (hc'Loc none (.head u)).trans (by simp [Registry.Native.index])
  have hregCellsEq : regRows.keys =
      ({c'.nodes.address (.head u), c'.link .actual (.head u),
        c'.link .canonical (.head u), c'.link .settled (.head u)} : Finset ℕ) := by
    rw [hregKeys, hc'HeadD,
      show c'.link .actual (.head u) = f .actual from (hc'Loc (some .actual) (.head u)).trans (by simp [Registry.Native.index]),
      show c'.link .canonical (.head u) = f .canonical from (hc'Loc (some .canonical) (.head u)).trans (by simp [Registry.Native.index]),
      show c'.link .settled (.head u) = f .settled from (hc'Loc (some .settled) (.head u)).trans (by simp [Registry.Native.index])]
    ext x; simp only [Registry.Native.addresses, Registry.Native.lanes, List.map_cons, List.map_nil,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  obtain ⟨hregEnrol, hclosedEnrol⟩ := hbuilt.enrol hregPre hb.regClosed huFresh
  have hreg' : Registry.Native.At c' (Registry.Native.moreExtra e (.head u)) (Barrier.projectN 6 owned') db.links := by
    refine hregEnrol.mono (fun k ref href => ?_)
    rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
    have hneR : Registry.Native.loc c' k ref ≠ r := by
      rw [hc'Live, Finset.mem_insert] at href
      rcases href with rfl | hold
      · rw [hc'Loc]; simp only [ite_true]
        intro eq; exact hrNotReg (Finmap.mem_keys.mp (hregKeys ▸ eq ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)))
      · rw [hc'Stable k ref hold]; exact fun eq => hrNotOwn (eq ▸ hb.regIn k ref hold)
    rw [Finmap.lookup_insert_of_ne _ hneR]
  let slot' := Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩
  have hrNotRes : r ∉ resSet := fun hm => by
    obtain ⟨_, _, ⟨rRow, rRd, _⟩, _⟩ := S.header_mem (hb.fleet.slots r hm)
    exact hrNotOwn (Finmap.mem_of_lookup_eq_some rRd)
  have hrNotFl : r ∉ fleetKeys resSet slot := fun hm => hrNotOwn (hb.fleet.keys_sub hm)
  have hatR' : S.At owned' r aHdr S.emptyState ownedR := by
    refine S.at_congr hatR ⟨rRowFinal, Finmap.lookup_insert ..,
      by simp [rRowFinal, rRowSec], by simp [rRowFinal, rRowSec]⟩
      (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
  have hown'LookupOwnR : ∀ j ∈ ownedR.keys, owned'.lookup j = ownedR.lookup j := by
    intro j hj
    have hneR : j ≠ r := fun eq => haHdrNeR ((Finset.mem_singleton.mp (hownRKeys ▸ hj)).symm.trans eq)
    have hnotReg : j ∉ regRows := fun hm => hregDisOwnR j hm (Finmap.mem_keys.mp hj)
    simp only [owned', ownedPre]
    rw [Finmap.lookup_insert_of_ne _ hneR, Finmap.lookup_union_right hnotReg,
      Finmap.lookup_union_left (Finmap.mem_keys.mp hj)]
  have hfleet' : FleetRep S owned' (insert r resSet) slot' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s0 hs0
      rcases Finset.mem_insert.mp hs0 with rfl | hsOld
      · simpa [slot'] using hatR'
      · have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hsOld)
        simp only [slot', Function.update_of_ne hne]
        obtain ⟨_, _, ⟨sRow, sRd, s1p, s2p⟩, _⟩ := S.header_mem (hb.fleet.slots s0 hsOld)
        exact S.at_congr (hb.fleet.slots s0 hsOld)
          ⟨sRow, (hown'LookupOld s0 (Finmap.mem_of_lookup_eq_some sRd)).trans sRd, s1p, s2p⟩
          (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
    · intro s0 hs0 j row rd
      rcases Finset.mem_insert.mp hs0 with rfl | hsOld
      · simp only [slot', Function.update_self] at rd
        exact (hown'LookupOwnR j (Finmap.mem_of_lookup_eq_some rd)).trans rd
      · have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hsOld)
        simp only [slot', Function.update_of_ne hne] at rd
        have hhi := hb.fleet.sub s0 hsOld j row rd
        exact (hown'LookupOld j (Finmap.mem_of_lookup_eq_some hhi)).trans hhi
    · intro q1 hq1 q2 hq2 hne
      rcases Finset.mem_insert.mp hq1 with rfl | h1 <;> rcases Finset.mem_insert.mp hq2 with rfl | h2
      · exact (hne rfl).elim
      · have hne2 : q2 ≠ r := hne.symm
        simp only [slot', Function.update_self, Function.update_of_ne hne2]
        intro j hj1 hj2
        obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hj2
        exact hownRDisOwn j hj1 (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some (hb.fleet.sub q2 h2 j row rd)))
      · simp only [slot', Function.update_self, Function.update_of_ne hne]
        intro j hj1 hj2
        obtain ⟨row, rd⟩ := Finmap.mem_iff.mp hj1
        exact hownRDisOwn j hj2 (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some (hb.fleet.sub q1 h1 j row rd)))
      · have hne1 : q1 ≠ r := fun eq => hrNotRes (eq ▸ h1)
        have hne2 : q2 ≠ r := fun eq => hrNotRes (eq ▸ h2)
        simp only [slot', Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hb.fleet.disj q1 h1 q2 h2 hne
    · intro q1 hq1 q2 hq2
      rcases Finset.mem_insert.mp hq1 with rfl | h1
      · simp only [slot', Function.update_self]
        rcases Finset.mem_insert.mp hq2 with rfl | h2
        · intro hm; exact haHdrNeR (Finset.mem_singleton.mp (hownRKeys ▸ hm)).symm
        · intro hm
          obtain ⟨_, _, ⟨sRow, sRd, _⟩, _⟩ := S.header_mem (hb.fleet.slots q2 h2)
          exact hownRDisOwn q2 (Finmap.mem_keys.mp hm) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some sRd))
      · have hne1 : q1 ≠ r := fun eq => hrNotRes (eq ▸ h1)
        simp only [slot', Function.update_of_ne hne1]
        rcases Finset.mem_insert.mp hq2 with rfl | h2
        · intro hm; exact hrNotFl (Finset.mem_biUnion.mpr ⟨q1, h1, hm⟩)
        · exact hb.fleet.noDir q1 h1 q2 h2
    · intro q0 hq0 aRow rd
      rcases Finset.mem_insert.mp hq0 with rfl | h0
      · have rd' : ownedR.lookup aHdr = some aRow := by
          dsimp only [slot'] at rd; rw [Function.update_self] at rd; exact rd
        have heq : aRow = aRow0 := Option.some.inj (rd'.symm.trans haRow0Rd)
        subst heq; exact ⟨ha3, ha5, ha10, ha11⟩
      · have hne : q0 ≠ r := fun eq => hrNotRes (eq ▸ h0)
        have rd' : (slot q0).owned.lookup (slot q0).header = some aRow := by
          dsimp only [slot'] at rd; rw [Function.update_of_ne hne] at rd; exact rd
        exact hb.fleet.blankOuter q0 h0 aRow rd'
  have hflKeys' : fleetKeys (insert r resSet) slot' = ownedR.keys ∪ fleetKeys resSet slot := by
    unfold fleetKeys
    rw [Finset.biUnion_insert]; simp only [slot', Function.update_self]
    congr 1; refine Finset.biUnion_congr rfl fun s0 hs0 => ?_
    have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hs0)
    simp [Function.update_of_ne hne]
  have hregIn' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∈ owned'.keys := fun k ref href => by
    have := hreg'.loc_live k href; rwa [Barrier.projectN_keys] at this
  have hdisjRegFl' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∉ fleetKeys (insert r resSet) slot' := by
    intro k ref href hm
    rw [hflKeys', Finset.mem_union] at hm
    rw [hc'Live, Finset.mem_insert] at href
    rcases href with rfl | hold
    · rw [hc'Loc] at hm; simp only [ite_true] at hm
      have hmemR := hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)
      rcases hm with h1 | h2
      · exact hregDisOwnR _ (Finmap.mem_keys.mp hmemR) (Finmap.mem_keys.mp h1)
      · exact hregDisOwn _ (Finmap.mem_keys.mp hmemR) (Finmap.mem_keys.mp (hb.fleet.keys_sub h2))
    · rw [hc'Stable k ref hold] at hm
      rcases hm with h1 | h2
      · exact hownRDisOwn _ (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (hb.regIn k ref hold))
      · exact hb.disjRegFleet k ref hold h2
  have hdisjRegRes' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∉ insert r resSet := by
    intro k ref href hm
    rw [hc'Live, Finset.mem_insert] at href
    rcases href with rfl | hold
    · rw [hc'Loc] at hm; simp only [ite_true] at hm
      have hmemR := hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hrNotReg (Finmap.mem_keys.mp (h1 ▸ hmemR))
      · obtain ⟨_, _, ⟨sRow, sRd, _⟩, _⟩ := S.header_mem (hb.fleet.slots _ h2)
        exact hregDisOwn _ (Finmap.mem_keys.mp hmemR) (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some sRd))
    · rw [hc'Stable k ref hold] at hm
      rcases Finset.mem_insert.mp hm with h1 | h2
      · exact hrNotOwn (h1 ▸ hb.regIn k ref hold)
      · exact hb.disjRegRes k ref hold h2
  have hown'LookupReg : ∀ j ∈ regRows.keys, owned'.lookup j = regRows.lookup j := fun j hj => by
    have hneR : j ≠ r := fun eq => hrNotReg (Finmap.mem_keys.mp (eq ▸ hj))
    simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hneR, Finmap.lookup_union_left (Finmap.mem_keys.mp hj)]
  have hregCl6 : ∀ j ∈ regRows.keys, ∀ row, owned'.lookup j = some row →
      ∀ fk : Fin 6, ∀ a, row (Fin.castAdd 6 fk) = .ptr a → a ∈ regRows.keys ∪ {r} := by
    intro j hjReg row rd fk a hf
    rw [hown'LookupReg j hjReg] at rd
    have hjAddrs := List.mem_toFinset.mp (hregKeys ▸ hjReg)
    by_cases hjD : j = d
    · subst j
      obtain ⟨r6, rd6, h3p, h4p, h5p, hslots⟩ := hbuilt.header
      have hprojD : Barrier.projectRow 6 row = r6 := by
        have : (Barrier.projectN 6 (regRows ∪ ownedPre)).lookup d = some (Barrier.projectRow 6 row) := by
          rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hjReg), rd]; rfl
        exact Option.some.inj (this.symm.trans rd6)
      have hrf : r6 fk = .ptr a := by
        have := congrFun hprojD fk; simp only [Barrier.projectRow] at this; exact this.symm.trans hf
      fin_cases fk
      · have hslot : r6 0 = .ptr (f .actual) := hslots .actual (f .actual) (by simp [Registry.Native.lanes])
        change r6 0 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
        exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .actual)))
      · have hslot : r6 1 = .ptr (f .canonical) := hslots .canonical (f .canonical) (by simp [Registry.Native.lanes])
        change r6 1 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
        exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .canonical)))
      · have hslot : r6 2 = .ptr (f .settled) := hslots .settled (f .settled) (by simp [Registry.Native.lanes])
        change r6 2 = .ptr a at hrf; rw [hslot] at hrf; cases hrf
        exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f (some .settled)))
      · change r6 3 = .ptr a at hrf; rw [h3p] at hrf; cases hrf; exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
      · change r6 4 = .ptr a at hrf; change r6 4 = s6.reg (embRegN S 1) at h4p; rw [h4p, hs6_emb1] at hrf; cases hrf
      · change r6 5 = .ptr a at hrf; change r6 5 = s6.reg (embRegN S 2) at h5p; rw [h5p, hs6_emb2] at hrf; cases hrf
    · have hmemLane : ∃ k : Registry.Native.Lane, j = f k := by
        simp only [Registry.Native.addresses, Registry.Native.lanes, List.mem_cons,
          List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hjAddrs
        rcases hjAddrs with rfl | rfl | rfl | rfl
        · exact (hjD rfl).elim
        · exact ⟨.settled, rfl⟩
        · exact ⟨.canonical, rfl⟩
        · exact ⟨.actual, rfl⟩
      obtain ⟨k, rfl⟩ := hmemLane
      have hlk6 := hbuilt.links k (f k) (by cases k <;> simp [Registry.Native.lanes])
      have hproj : Barrier.projectRow 6 row = Registry.Native.blankLink (f k) d (Registry.Native.tagValue (.head u)) := by
        have : (Barrier.projectN 6 (regRows ∪ ownedPre)).lookup (f k) = some (Barrier.projectRow 6 row) := by
          rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hjReg), rd]; rfl
        exact Option.some.inj (this.symm.trans hlk6)
      have hrf := (congrFun hproj fk).symm.trans hf
      fin_cases fk <;> simp [Registry.Native.blankLink, Registry.Native.tagValue] at hrf
      · subst hrf; exact Finset.mem_union_left _ hjReg
      · subst hrf; exact Finset.mem_union_left _ hjReg
      · subst hrf; exact Finset.mem_union_left _ (hregKeys ▸ List.mem_toFinset.mpr List.mem_cons_self)
  have blanks : RegistryBlanks c' owned' := by
    intro k ref live row rd idx allow
    rcases Finset.mem_insert.mp live with rfl | old
    · rw [hc'Loc, ite_eq_left rfl] at rd
      rw [hown'LookupReg _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k))] at rd
      exact hregExt _ _ rd _
    · rw [hc'Stable k ref old, hown'LookupOld _ (hb.regIn k ref old)] at rd
      exact hb.blanks k ref old _ rd idx allow
  have hbkt' : SafeBuckets S c' (Registry.Native.moreExtra e (.head u)) (Function.update addr u r) point
      owned' (insert r resSet) slot' db := by
    refine ⟨⟨hreg', hclosedEnrol, hregIn', hfleet', ?_, ?_, ?_, ?_, hdisjRegFl', hdisjRegRes', ?_⟩, blanks⟩
    · intro v hv
      rw [hc'Live, Finset.mem_insert] at hv
      rcases hv with heq | hold
      · cases heq
        simp only [Function.update_self]
        have hdInReg : d ∈ regRows.keys := hregKeys ▸ List.mem_toFinset.mpr List.mem_cons_self
        obtain ⟨dRow, hdRd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hdInReg)
        obtain ⟨r6, rd6, h3p, _, _, _⟩ := hbuilt.header
        have hprojD : Barrier.projectRow 6 dRow = r6 := by
          have : (Barrier.projectN 6 (regRows ∪ ownedPre)).lookup d = some (Barrier.projectRow 6 dRow) := by
            rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRd]; rfl
          exact Option.some.inj (this.symm.trans rd6)
        have hd3 : dRow 3 = .ptr r := by
          have := congrFun hprojD 3; simpa [Barrier.projectRow] using this.trans h3p
        refine ⟨Finset.mem_insert_self r _, ⟨dRow, by rw [hc'HeadD]; exact (hown'LookupReg d hdInReg).trans hdRd, hd3⟩, ?_, ?_, ?_⟩
        · simp only [slot', Function.update_self, S.empty_spec.1, huEmpty, SecondaryStore.empty]
        · simp only [slot', Function.update_self, S.empty_spec.2.1, huEmpty,
            BucketMemory.contents, SecondaryStore.empty, Columns.Dictionary.contents]; rfl
        · simp only [slot', Function.update_self, S.empty_spec.2.2.1, huEmpty, SecondaryStore.empty]
      · have hne : v ≠ u := fun eq => huFresh (eq ▸ hold)
        simp only [Function.update_of_ne hne]
        obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, hmod, hpts, hhist⟩ := hb.pages v hold
        have hloc := hc'Stable none (.head v) hold
        change c'.nodes.address (.head v) = c.nodes.address (.head v) at hloc
        have hneR : addr v ≠ r := fun eq => hrNotRes (eq ▸ hrIn)
        refine ⟨Finset.mem_insert_of_mem hrIn,
          ⟨hRow, by rw [hloc, hown'LookupOld _ (Finmap.mem_of_lookup_eq_some hRd), hRd], h3⟩,
          by simpa [slot', hneR] using hmod, by simpa [slot', hneR] using hpts,
          by simpa [slot', hneR] using hhist⟩
    · intro v1 v2 hv1 hv2 eq
      rw [hc'Live, Finset.mem_insert] at hv1 hv2
      rcases hv1 with h1 | h1 <;> rcases hv2 with h2 | h2
      · cases h1; cases h2; rfl
      · cases h1
        have hne2 : v2 ≠ u := fun e => huFresh (e ▸ h2)
        simp only [Function.update_self, Function.update_of_ne hne2] at eq
        exact (hrNotRes (eq ▸ (hb.pages v2 h2).1)).elim
      · cases h2
        have hne1 : v1 ≠ u := fun e => huFresh (e ▸ h1)
        simp only [Function.update_self, Function.update_of_ne hne1] at eq
        exact (hrNotRes (eq.symm ▸ (hb.pages v1 h1).1)).elim
      · have hne1 : v1 ≠ u := fun e => huFresh (e ▸ h1)
        have hne2 : v2 ≠ u := fun e => huFresh (e ▸ h2)
        simp only [Function.update_of_ne hne1, Function.update_of_ne hne2] at eq
        exact hb.pageInj v1 v2 h1 h2 eq
    · intro j hj
      have hjOld : Incidence.Ref.line j ∈ c.nodes.live := (Finset.mem_insert.mp hj).resolve_left (by simp)
      obtain ⟨lRow, lRd, l4, l5⟩ := hb.lines j hjOld
      have hloc := hc'Stable none (.line j) hjOld
      change c'.nodes.address (.line j) = c.nodes.address (.line j) at hloc
      exact ⟨lRow, by rw [hloc, hown'LookupOld _ (Finmap.mem_of_lookup_eq_some lRd), lRd], l4, l5⟩
    · intro j1 j2 hj1 hj2 eq
      exact hb.pointInj j1 j2 ((Finset.mem_insert.mp hj1).resolve_left (by simp))
        ((Finset.mem_insert.mp hj2).resolve_left (by simp)) eq
    · intro j row rd hjNF fk a hf
      have hsub : owned.keys \ fleetKeys resSet slot ⊆ owned'.keys \ fleetKeys (insert r resSet) slot' := by
        intro x hx; rw [Finset.mem_sdiff] at hx ⊢
        refine ⟨hown'Keys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_union_right _ hx.1)))), ?_⟩
        rw [hflKeys', Finset.mem_union]; rintro (h1 | h2)
        · exact hownRDisOwn x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp hx.1)
        · exact hx.2 h2
      have hnotOwnR : j ∉ ownedR.keys := fun hm => hjNF (hflKeys' ▸ Finset.mem_union_left _ hm)
      by_cases hjr : j = r
      · subst hjr
        have heq : row = rRowFinal := Option.some.inj (rd.symm.trans (Finmap.lookup_insert ..))
        subst heq
        fin_cases fk <;> simp [rRowFinal, rRowSec, rRowInit] at hf
        · exact .inl (hsub (hdirW a hf))
        · exact .inr ⟨r, Finset.mem_insert_self r _, by simp [slot', hf]⟩
        · exact .inr ⟨r, Finset.mem_insert_self r _, by simp [slot', hf]⟩
        · exact .inl (hsub (hpgArW a hf))
        · subst hf; left
          rw [Finset.mem_sdiff, hown'Keys, hflKeys', Finset.mem_union]
          exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self loE _), fun h =>
            h.elim (fun h1 => haHdrNeLoE (Finset.mem_singleton.mp (hownRKeys ▸ h1)).symm)
              (fun h2 => hloENotOwn (hb.fleet.keys_sub h2))⟩
      · by_cases hjReg : j ∈ regRows.keys
        · have haIn := hregCl6 j hjReg row rd fk a hf
          left; rw [Finset.mem_sdiff, hown'Keys, hflKeys', Finset.mem_union]
          rcases Finset.mem_union.mp haIn with haR | haSelf
          · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_union_left _ haR)))),
              fun h => h.elim (fun h1 => hregDisOwnR a (Finmap.mem_keys.mp haR) (Finmap.mem_keys.mp h1))
                (fun h2 => hregDisOwn a (Finmap.mem_keys.mp haR) (Finmap.mem_keys.mp (hb.fleet.keys_sub h2)))⟩
          · rw [Finset.mem_singleton.mp haSelf]
            exact ⟨Finset.mem_insert_self r _, fun h =>
              h.elim (fun h1 => haHdrNeR (Finset.mem_singleton.mp (hownRKeys ▸ h1)).symm) hrNotFl⟩
        · by_cases hjHi : j = hiE
          · subst j
            have hlk : owned'.lookup hiE = some rowHiE := by
              simp only [owned', ownedPre, ownedBase3]
              rw [Finmap.lookup_insert_of_ne _ hhiENeR, Finmap.lookup_union_right (fun hm => hhiENotReg (Finmap.mem_keys.mpr hm)),
                Finmap.lookup_union_right (fun hm => hnotOwnR (Finmap.mem_keys.mpr hm)), Finmap.lookup_insert]
            have heq : row = rowHiE := Option.some.inj (rd.symm.trans hlk)
            subst row
            have htkA := hkeyHi3b.ptrs rowHiE (Finmap.lookup_insert ..) (Fin.castAdd 4 fk) a (by exact hf)
            have haO : a ∈ owned.keys := by
              obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp htkA)
              exact Finmap.mem_of_lookup_eq_some (htkSub a r0 rd0)
            exact .inl (hsub (Finset.mem_sdiff.mpr ⟨haO, Finset.disjoint_left.mp htkDisFl htkA⟩))
          · by_cases hjLo : j = loE
            · subst j
              have hlk : owned'.lookup loE = some rowLoE := by
                simp only [owned', ownedPre, ownedBase3]
                rw [Finmap.lookup_insert_of_ne _ hloENeR, Finmap.lookup_union_right (fun hm => hloENotReg (Finmap.mem_keys.mpr hm)),
                  Finmap.lookup_union_right (fun hm => hnotOwnR (Finmap.mem_keys.mpr hm)),
                  Finmap.lookup_insert_of_ne _ hhiENeLoE.symm, Finmap.lookup_insert]
              have heq : row = rowLoE := Option.some.inj (rd.symm.trans hlk)
              subst row
              have htkA := hkeyLo2b.ptrs rowLoE (Finmap.lookup_insert ..) (Fin.castAdd 4 fk) a (by exact hf)
              have haO : a ∈ owned.keys := by
                obtain ⟨r0, rd0⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp htkA)
                exact Finmap.mem_of_lookup_eq_some (htkSub a r0 rd0)
              exact .inl (hsub (Finset.mem_sdiff.mpr ⟨haO, Finset.disjoint_left.mp htkDisFl htkA⟩))
            · have hjO : j ∈ owned.keys := by
                have hm : j ∈ owned'.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
                rw [hown'Keys] at hm; simp [hjr, hjLo, hjHi, hnotOwnR, hjReg] at hm; exact hm
              rw [hown'LookupOld j hjO] at rd
              have hjNFOld : j ∉ fleetKeys resSet slot := fun hm => hjNF (hflKeys' ▸ Finset.mem_union_right _ hm)
              rcases hb.closedNonFleet6 j row rd hjNFOld fk a hf with h1 | h2
              · exact .inl (hsub h1)
              · obtain ⟨s0, hs0, rfl⟩ := h2
                have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hs0)
                exact .inr ⟨s0, Finset.mem_insert_of_mem hs0, by simp [slot', hne]⟩
  have hloELk : owned'.lookup loE = some rowLoE := by
    simp only [owned', ownedPre, ownedBase3]
    rw [Finmap.lookup_insert_of_ne _ hloENeR,
      Finmap.lookup_union_right (fun hm => hloENotReg (Finmap.mem_keys.mpr hm)),
      Finmap.lookup_union_right (fun hm => haHdrNeLoE (Finset.mem_singleton.mp (hownRKeys ▸ Finmap.mem_keys.mpr hm)).symm),
      Finmap.lookup_insert_of_ne _ hhiENeLoE.symm, Finmap.lookup_insert]
  have hhiELk : owned'.lookup hiE = some rowHiE := by
    simp only [owned', ownedPre, ownedBase3]
    rw [Finmap.lookup_insert_of_ne _ hhiENeR,
      Finmap.lookup_union_right (fun hm => hhiENotReg (Finmap.mem_keys.mpr hm)),
      Finmap.lookup_union_right (fun hm => haHdrNeHiE (Finset.mem_singleton.mp (hownRKeys ▸ Finmap.mem_keys.mpr hm)).symm),
      Finmap.lookup_insert]
  have hnodeU : NodeAt12 c' (Function.update addr u r) (Function.update loExt u loE) (Function.update hiExt u hiE)
      tickets owned' u dirW pgArW arity lo hi := by
    have hInsLo : (s2a.heap.insert loE rowLoE).lookup loE = some rowLoE := Finmap.lookup_insert ..
    have hInsHi : (s3a.heap.insert hiE rowHiE).lookup hiE = some rowHiE := Finmap.lookup_insert ..
    refine ⟨⟨rRowFinal, by rw [Function.update_self]; exact Finmap.lookup_insert ..,
      by simp [rRowFinal, rRowSec, rRowInit], by simp [rRowFinal, rRowSec, rRowInit],
      by simp [rRowFinal, rRowSec, rRowInit], by simp [rRowFinal, rRowSec, rRowInit],
      by simp [rRowFinal, rRowSec, rRowInit], by simp [rRowFinal, rRowSec, rRowInit],
      by simp [rRowFinal, hc'HeadD], by simp [rRowFinal, rRowSec, rRowInit],
      by simp [rRowFinal, rRowSec, rRowInit]⟩,
      by rw [Function.update_self]; exact hkeyLo2b.mono (hloELk.trans hInsLo.symm),
      by rw [Function.update_self]; exact hkeyHi3b.mono (hhiELk.trans hInsHi.symm),
      by simp [hhiENeLoE.symm], by simp [hloENeR], by simp [hhiENeR]⟩
  have hnf' : nonFleet owned' (insert r resSet) slot' = nonFleet owned resSet slot + 7 := by
    unfold nonFleet
    have heq : owned'.keys \ fleetKeys (insert r resSet) slot' =
        insert r (insert loE (insert hiE (regRows.keys ∪ (owned.keys \ fleetKeys resSet slot)))) := by
      rw [hown'Keys, hflKeys']
      ext x; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
      constructor
      · rintro ⟨rfl | rfl | rfl | hOR | hReg | hO, hnf⟩
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact (hnf (.inl hOR)).elim
        · exact .inr (.inr (.inr (.inl hReg)))
        · exact .inr (.inr (.inr (.inr ⟨hO, fun h => hnf (.inr h)⟩)))
      · rintro (rfl | rfl | rfl | hReg | ⟨hO, hnf⟩)
        · exact ⟨.inl rfl, fun h => h.elim (fun h1 => haHdrNeR (Finset.mem_singleton.mp (hownRKeys ▸ h1)).symm) hrNotFl⟩
        · exact ⟨.inr (.inl rfl), fun h => h.elim (fun h1 => haHdrNeLoE (Finset.mem_singleton.mp (hownRKeys ▸ h1)).symm) (fun h2 => hloENotOwn (hb.fleet.keys_sub h2))⟩
        · exact ⟨.inr (.inr (.inl rfl)), fun h => h.elim (fun h1 => haHdrNeHiE (Finset.mem_singleton.mp (hownRKeys ▸ h1)).symm) (fun h2 => hhiENotOwn (hb.fleet.keys_sub h2))⟩
        · exact ⟨.inr (.inr (.inr (.inr (.inl hReg)))), fun h => h.elim (fun h1 => hregDisOwnR x (Finmap.mem_keys.mp hReg) (Finmap.mem_keys.mp h1)) (fun h2 => hregDisOwn x (Finmap.mem_keys.mp hReg) (Finmap.mem_keys.mp (hb.fleet.keys_sub h2)))⟩
        · exact ⟨.inr (.inr (.inr (.inr (.inr hO)))), fun h => h.elim (fun h1 => hownRDisOwn x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp hO)) hnf⟩
    rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_union_of_disjoint, hregKeys, List.toFinset_card_of_nodup hbuilt.distinct]
    · simp [Registry.Native.addresses, Registry.Native.lanes]; omega
    · rw [Finset.disjoint_left]; intro x h1 h2
      exact hregDisOwn x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (Finset.mem_sdiff.mp h2).1)
    · intro hm; rcases Finset.mem_union.mp hm with h1 | h2
      · exact hhiENotReg h1
      · exact hhiENotOwn (Finset.mem_sdiff.mp h2).1
    · intro hm; rcases Finset.mem_insert.mp hm with h1 | hm2
      · exact hhiENeLoE h1.symm
      · rcases Finset.mem_union.mp hm2 with h2 | h3
        · exact hloENotReg h2
        · exact hloENotOwn (Finset.mem_sdiff.mp h3).1
    · intro hm; rcases Finset.mem_insert.mp hm with h1 | hm2
      · exact hloENeR h1.symm
      · rcases Finset.mem_insert.mp hm2 with h2 | hm3
        · exact hhiENeR h2.symm
        · rcases Finset.mem_union.mp hm3 with h3 | h4
          · exact hrNotReg (Finmap.mem_keys.mp h3)
          · exact hrNotOwn (Finset.mem_sdiff.mp h4).1
  have hcap' : fleetCap (insert r resSet) slot' = fleetCap resSet slot + S.spaceC := by
    unfold fleetCap
    rw [Finset.sum_insert hrNotRes]
    simp only [slot', Function.update_self, S.empty_spec.2.2.1, Nat.add_zero, Nat.mul_one]
    have hsame : ∑ s0 ∈ resSet, S.spaceC * (1 + S.history (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩ s0).state) =
        ∑ s0 ∈ resSet, S.spaceC * (1 + S.history (slot s0).state) :=
      Finset.sum_congr rfl fun s0 hs0 => by
        have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hs0)
        rw [Function.update_of_ne hne]
    rw [hsame]; omega
  have hcred' : fleetCredit (insert r resSet) slot' = fleetCredit resSet slot := by
    unfold fleetCredit
    rw [Finset.sum_insert hrNotRes]
    simp only [slot', Function.update_self, S.empty_spec.2.2.2, Nat.zero_add]
    exact Finset.sum_congr rfl fun s0 hs0 => by
      have hne : s0 ≠ r := fun eq => hrNotRes (eq ▸ hs0)
      rw [Function.update_of_ne hne]
  have hcostCopyLo : (copyKeyFields S (nR S 0) (nR S 7) (nR S 17)).cost ≤ 22 := by simp [copyKeyFields, ops, Script.cost]
  have hcostCopyHi : (copyKeyFields S (nR S 1) (nR S 8) (nR S 17)).cost ≤ 22 := by simp [copyKeyFields, ops, Script.cost]
  have hcostInit : (allocDirInit S).cost ≤ 16 := by simp [allocDirInit, ops, Script.cost]
  have hcostPrepR : (allocDirPrepReg S).cost ≤ 6 := by simp [allocDirPrepReg, ops, Script.cost]
  have hcostFin : (allocDirFinish S).cost ≤ 4 := by simp [allocDirFinish, ops, Script.cost]
  have hs4SzEq : s4.heap.keys.card = s.size + 3 := hs4Sz
  have hs6SubSz : (Store.mk (s6.reg ∘ embRegN S) s6.heap).size = s.size + 4 := hs6Sz
  have hpeakDir : max (s.size + 1) (max (s1.size + 1) (max s2a.size (max (s2b.size + 1)
      (max s3a.size (max s3b.size (max (S.spaceC + s4.heap.keys.card) (max s5.size
      (max ((Store.mk (s6.reg ∘ embRegN S) s6.heap).size + 5) s7.size)))))))) ≤ s.size + S.spaceC + 9 := by
    simp only [max_le_iff]
    exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨t, c', r, loE, hiE, aHdr, ownedR, regRows, owned', _,
    hfull.mono le_rfl hpeakDir,
    by omega, htHeapEq, hown'DisF, hrNotOwn, hloENotOwn, hhiENotOwn,
    hloENeR.symm, hhiENeR.symm, hhiENeLoE.symm,
    hownRKeys, hownRDisOwn, haHdrNeR, haHdrNeLoE, haHdrNeHiE,
    hregDisOwn, hregDisOwnR, fun hm => hrNotReg (Finmap.mem_keys.mp hm), hloENotReg, hhiENotReg,
    hc'Live, hc'Stable, hregCellsEq, hown'Keys, hown'LookupOld, hnodeU,
    ⟨rRowFinal, Finmap.lookup_insert .., by simp [rRowFinal, rRowSec, rRowInit]⟩,
    hbkt', hnf', hcap', hcred',
    Function.update_self ..,
    (Function.update_of_ne (nR_ne (by decide : (6 : Fin 20) ≠ 5)) ..).trans ((hs7_nR 6).trans hs3b_6),
    (Function.update_of_ne (nR_ne (by decide : (7 : Fin 20) ≠ 5)) ..).trans ((hs7_nR 7).trans hs3b_7),
    (Function.update_of_ne (nR_ne (by decide : (8 : Fin 20) ≠ 5)) ..).trans ((hs7_nR 8).trans hs3b_8),
    (fun k hk hk17 => by
      have hk5 : k ≠ 5 := fun eq => by subst eq; omega
      have hk6 : k ≠ 6 := fun eq => by subst eq; omega
      have hk7 : k ≠ 7 := fun eq => by subst eq; omega
      have hk8 : k ≠ 8 := fun eq => by subst eq; omega
      exact (Function.update_of_ne (nR_ne hk5) ..).trans ((hs7_nR k).trans (hs3b_nR k hk6 hk7 hk8 hk17))),
    hregCl6⟩

end DCH.Unified.Bootstrap.PolyNavAlloc
