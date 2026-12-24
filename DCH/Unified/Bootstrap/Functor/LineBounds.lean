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


theorem safe_allocLineRec_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot rootW nodeArW lineArW nodeOrder lineOrder m}
    {i : ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : SafeNav S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hiFresh : i ∉ lineSet)
    (hbnd0 : m.bounds i = (.zero, .zero))
    (hptFresh : ∀ j ∈ lineSet, point j ≠ point i)
    (hptTk : PointAt12 tickets (tkAddr i) (RecordKeys.Row.ofPoint tag (point i)))
    (r0 : s.reg (nR S 0) = .ptr (tkAddr i))
    (r1 : s.reg (nR S 1) = lineArW) :
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory)
      (aLo aHi : ℕ) (tickets' owned' : Rows 12) (tkRow0 : Fin 12 → Word),
      (allocLineRec S).Runs s t 150 (s.size + 6) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      tickets.lookup (tkAddr i) = some tkRow0 ∧
      tickets' = tickets.insert (tkAddr i) (Function.update tkRow0 6 (.ptr (c'.nodes.address (.line i)))) ∧
      c'.nodes.live = insert (.line i) c.nodes.live ∧
      (∀ k ref, ref ∈ c.nodes.live → Registry.Native.loc c' k ref = Registry.Native.loc c k ref) ∧
      SafeNav S c' (Registry.Native.moreExtra e (.line i)) addr loExt hiExt
        (Function.update loBnd i aLo) (Function.update hiBnd i aHi) tkAddr pgSlot point tag
        tickets' owned' resSet (insert i lineSet) slot
        rootW nodeArW (.ptr (c'.nodes.address (.line i))) nodeOrder (i :: lineOrder) m ∧
      nonFleet owned' resSet slot = nonFleet owned resSet slot + 6 ∧
      (∀ j ∈ owned.keys, j ≠ tkAddr i → owned'.lookup j = owned.lookup j) ∧
      t.reg (nR S 0) = .ptr (tkAddr i) ∧
      t.reg (nR S 1) = .ptr (c'.nodes.address (.line i)) ∧
      t.reg (nR S 2) = .ptr (c'.nodes.address (.line i)) ∧
      (∀ k : Fin 20, 5 ≤ k.val → k ≠ 17 → t.reg (nR S k) = s.reg (nR S k)) ∧
      (∀ j ∉ owned.keys, ∀ row, owned'.lookup j = some row →
        ∀ fk : Fin 6, ∀ a, row (Fin.castAdd 6 fk) = .ptr a → a ∉ owned.keys ∨ a = tkAddr i) := by
  obtain ⟨tkRow0, htkRd, htk0, htk1, htk3⟩ := hptTk
  have htkInTk : tkAddr i ∈ tickets.keys := Finmap.mem_of_lookup_eq_some htkRd
  have htkOwnRd : owned.lookup (tkAddr i) = some tkRow0 := hn.ticketsSub (tkAddr i) tkRow0 htkRd
  have htkInOwn : tkAddr i ∈ owned.keys := Finmap.mem_of_lookup_eq_some htkOwnRd
  have htkHeapRd : s.heap.lookup (tkAddr i) = some tkRow0 := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_keys.mp htkInOwn), htkOwnRd]
  let s1 := ((s.put (embRegN S 0) (.ptr (tkAddr i))).put
    (embRegN S 1) (.scalar (point i).1)).put (embRegN S 2) (.scalar (point i).2)
  have hne_0_1 : embRegN S 0 ≠ embRegN S 1 := (embRegN S).injective.ne (by decide)
  have hne_0_2 : embRegN S 0 ≠ embRegN S 2 := (embRegN S).injective.ne (by decide)
  have hne_1_2 : embRegN S 1 ≠ embRegN S 2 := (embRegN S).injective.ne (by decide)
  have hev1 : (allocLinePrep S).exec s = some s1 := by
    simp only [allocLinePrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      r0, htkHeapRd, htk0, htk1, RecordKeys.Row.ofPoint,
      Function.update_of_ne (nR_ne_embRegN S 0 0), Function.update_of_ne (nR_ne_embRegN S 0 1),
      Option.bind_some, Pure.pure, Bind.bind]
    rfl
  have step1 := ((allocLinePrep S).sound (nR S 17) hev1).1
  have hs1_emb0 : s1.reg (embRegN S 0) = .ptr (tkAddr i) := by
    simp [s1, Store.put, hne_0_2, hne_0_1]
  have hs1_emb1 : s1.reg (embRegN S 1) = .scalar (point i).1 := by
    simp [s1, Store.put, hne_1_2]
  have hs1_emb2 : s1.reg (embRegN S 2) = .scalar (point i).2 := by
    simp [s1, Store.put]
  have hs1_nR : ∀ k : Fin 20, s1.reg (nR S k) = s.reg (nR S k) := fun k => by
    simp [s1, Store.put, nR_ne_embRegN S k 2, nR_ne_embRegN S k 1, nR_ne_embRegN S k 0]
  have hiNotLive : Incidence.Ref.line i ∉ c.nodes.live := fun h => hiFresh ((hn.liveLines i).mp h)
  obtain ⟨t2Sub, regRows, d, f, run2Sub, ht2SubH, hregDisO, hregDisF, hbuilt, hregKeys, hregExt, ht2Sub3, _⟩ :=
    regAlloc12_runs (.line i) (tkAddr i) ⟨s1.reg ∘ embRegN S, s1.heap⟩ hheap hdisOF
      hn.bkt.closed6 htkInOwn hs1_emb0
      (fun a eq => by change s1.reg (embRegN S 1) = .ptr a at eq; rw [hs1_emb1] at eq; cases eq)
      (fun a eq => by change s1.reg (embRegN S 2) = .ptr a at eq; rw [hs1_emb2] at eq; cases eq)
  obtain ⟨s2, step2, hs2h, hs2Emb, hs2Out⟩ := regMap_emb_runs (regAlloc12 false) (embRegN S) s1 run2Sub
  have hs2_nR : ∀ k : Fin 20, s2.reg (nR S k) = s.reg (nR S k) := fun k =>
    (hs2Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embRegN S k j hj.symm)).trans (hs1_nR k)
  have hs2_emb3 : s2.reg (embRegN S 3) = .ptr d := (hs2Emb 3).trans ht2Sub3
  let s3 := s2.put (nR S 2) (.ptr d)
  have hev3 : (assign (.copy (embRegN S 3) (nR S 2)) : Script (NavRegs S) 12).exec s2 = some s3 := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, hs2_emb3, s3]
  have step3 := ((assign (.copy (embRegN S 3) (nR S 2)) : Script (NavRegs S) 12).sound (nR S 17) hev3).1
  let aLo := s3.heap.keys.sup Nat.succ
  have haLoFresh : aLo ∉ s3.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  let s4a : Store (NavRegs S) 12 := ⟨Function.update s3.reg (nR S 3) (.ptr aLo), s3.heap.insert aLo (fun _ => .nil)⟩
  have step4a : (Barrier.allocReg (nR S 3)).Runs s3 s4a 1 (s3.size + 1) := Barrier.allocReg_runs s3 (nR S 3)
  obtain ⟨rowLo, hev4b, hkeyLo4b, hlo10, hloKeep⟩ := writeZeroKey_exec S (nR S 3) (nR S 17)
    (nR_ne (by decide : (3 : Fin 20) ≠ 17)) s4a (tickets := tickets)
    (Function.update_self ..) (Finmap.lookup_insert ..) rfl rfl rfl rfl rfl rfl
  let s4b : Store (NavRegs S) 12 := ⟨Function.update s4a.reg (nR S 17) (.scalar 1), s4a.heap.insert aLo rowLo⟩
  have step4b := ((writeZeroKey S (nR S 3) (nR S 17)).sound (nR S 17) hev4b).1
  let aHi := s4b.heap.keys.sup Nat.succ
  have haHiFresh : aHi ∉ s4b.heap.keys := fun hm => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) hm)
  have haHiNeLo : aHi ≠ aLo := fun eq => haHiFresh (eq ▸ Finmap.mem_of_lookup_eq_some (Finmap.lookup_insert ..))
  let s5a : Store (NavRegs S) 12 := ⟨Function.update s4b.reg (nR S 4) (.ptr aHi), s4b.heap.insert aHi (fun _ => .nil)⟩
  have step5a : (Barrier.allocReg (nR S 4)).Runs s4b s5a 1 (s4b.size + 1) := Barrier.allocReg_runs s4b (nR S 4)
  obtain ⟨rowHi, hev5b, hkeyHi5b, hhi10, hhiKeep⟩ := writeZeroKey_exec S (nR S 4) (nR S 17)
    (nR_ne (by decide : (4 : Fin 20) ≠ 17)) s5a (tickets := tickets)
    (Function.update_self ..) (Finmap.lookup_insert ..) rfl rfl rfl rfl rfl rfl
  let s5b : Store (NavRegs S) 12 := ⟨Function.update s5a.reg (nR S 17) (.scalar 1), s5a.heap.insert aHi rowHi⟩
  have step5b := ((writeZeroKey S (nR S 4) (nR S 17)).sound (nR S 17) hev5b).1
  have hs3h : s3.heap = regRows ∪ (owned ∪ frame) := hs2h.trans ht2SubH
  have haLoNotReg : aLo ∉ regRows.keys := fun hm =>
    haLoFresh (by rw [hs3h, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
  have haLoNotOwn : aLo ∉ owned.keys := fun hm =>
    haLoFresh (by rw [hs3h, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_left _ hm))
  have haLoNotFrame : aLo ∉ frame.keys := fun hm =>
    haLoFresh (by rw [hs3h, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_right _ hm))
  have hs4bKeys : s4b.heap.keys = insert aLo s3.heap.keys := by
    change (s4a.heap.insert aLo rowLo).keys = _
    rw [rows_keys_insert]; change insert aLo (s3.heap.insert aLo _).keys = _
    rw [rows_keys_insert, Finset.insert_idem]
  have haHiNotS3 : aHi ∉ s3.heap.keys := fun hm => haHiFresh (hs4bKeys ▸ Finset.mem_insert_of_mem hm)
  have haHiNotReg : aHi ∉ regRows.keys := fun hm =>
    haHiNotS3 (by rw [hs3h, Finmap.keys_union]; exact Finset.mem_union_left _ hm)
  have haHiNotOwn : aHi ∉ owned.keys := fun hm =>
    haHiNotS3 (by rw [hs3h, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_left _ hm))
  have haHiNotFrame : aHi ∉ frame.keys := fun hm =>
    haHiNotS3 (by rw [hs3h, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_right _ hm))
  have hdInReg : d ∈ regRows.keys := by
    rw [hregKeys]; exact List.mem_toFinset.mpr (List.mem_cons_self)
  have hdNotOwn : d ∉ owned.keys := fun hm => hregDisO d (Finmap.mem_keys.mp hdInReg) (Finmap.mem_keys.mp hm)
  have hdNeTk : d ≠ tkAddr i := fun eq => hdNotOwn (eq ▸ htkInOwn)
  have hdNeLo : d ≠ aLo := fun eq => haLoNotReg (eq ▸ hdInReg)
  have hdNeHi : d ≠ aHi := fun eq => haHiNotReg (eq ▸ hdInReg)
  have htkNeLo : tkAddr i ≠ aLo := fun eq => haLoNotOwn (eq ▸ htkInOwn)
  have htkNeHi : tkAddr i ≠ aHi := fun eq => haHiNotOwn (eq ▸ htkInOwn)
  have hs5bHeap : s5b.heap = (s3.heap.insert aLo rowLo).insert aHi rowHi := by
    apply Finmap.ext_lookup; intro x
    change (((s4a.heap.insert aLo rowLo).insert aHi (fun _ => .nil)).insert aHi rowHi).lookup x = _
    by_cases hxHi : x = aHi
    · subst hxHi; simp
    · rw [Finmap.lookup_insert_of_ne _ hxHi, Finmap.lookup_insert_of_ne _ hxHi, Finmap.lookup_insert_of_ne _ hxHi]
      by_cases hxLo : x = aLo
      · subst hxLo; simp
      · rw [Finmap.lookup_insert_of_ne _ hxLo, Finmap.lookup_insert_of_ne _ hxLo]
        exact (Finmap.lookup_insert_of_ne _ hxLo).symm
  obtain ⟨dRow0, hdRow0Rd⟩ := Finmap.mem_iff.mp (Finmap.mem_keys.mp hdInReg)
  have hd5bRd : s5b.heap.lookup d = some dRow0 := by
    rw [hs5bHeap, Finmap.lookup_insert_of_ne _ hdNeHi, Finmap.lookup_insert_of_ne _ hdNeLo,
      hs3h, Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRow0Rd]
  have htk5bRd : s5b.heap.lookup (tkAddr i) = some tkRow0 := by
    have hnotReg : tkAddr i ∉ regRows := fun hm => hregDisO _ hm (Finmap.mem_keys.mp htkInOwn)
    rw [hs5bHeap, Finmap.lookup_insert_of_ne _ htkNeHi, Finmap.lookup_insert_of_ne _ htkNeLo,
      hs3h, Finmap.lookup_union_right hnotReg, Finmap.lookup_union_left (Finmap.mem_keys.mp htkInOwn), htkOwnRd]
  have hs5b_nR : ∀ k : Fin 20, k ≠ 2 → k ≠ 3 → k ≠ 4 → k ≠ 17 → s5b.reg (nR S k) = s.reg (nR S k) := by
    intro k h2 h3 h4 h17
    change Function.update (Function.update (Function.update (Function.update (Function.update s2.reg
      (nR S 2) (.ptr d)) (nR S 3) (.ptr aLo)) (nR S 17) (.scalar 1)) (nR S 4) (.ptr aHi))
      (nR S 17) (.scalar 1) (nR S k) = _
    rw [Function.update_of_ne (nR_ne h17), Function.update_of_ne (nR_ne h4),
      Function.update_of_ne (nR_ne h17), Function.update_of_ne (nR_ne h3),
      Function.update_of_ne (nR_ne h2)]
    exact hs2_nR k
  have hs5b_0 : s5b.reg (nR S 0) = .ptr (tkAddr i) := (hs5b_nR 0 (by decide) (by decide) (by decide) (by decide)).trans r0
  have hs5b_1 : s5b.reg (nR S 1) = lineArW := (hs5b_nR 1 (by decide) (by decide) (by decide) (by decide)).trans r1
  have hs5b_2 : s5b.reg (nR S 2) = .ptr d := by
    simp [s5b, s5a, s4b, s4a, s3, Store.put, nR_ne (by decide : (2 : Fin 20) ≠ 17),
      nR_ne (by decide : (2 : Fin 20) ≠ 4), nR_ne (by decide : (2 : Fin 20) ≠ 3)]
  have hs5b_3 : s5b.reg (nR S 3) = .ptr aLo := by
    simp [s5b, s5a, s4b, s4a, nR_ne (by decide : (3 : Fin 20) ≠ 17),
      nR_ne (by decide : (3 : Fin 20) ≠ 4)]
  have hs5b_4 : s5b.reg (nR S 4) = .ptr aHi := by
    simp [s5b, s5a, nR_ne (by decide : (4 : Fin 20) ≠ 17)]
  let dRowNew : Fin 12 → Word :=
    Function.update (Function.update (Function.update dRow0 6 (.ptr aLo)) 7 (.ptr aHi)) 10 lineArW
  let tkRowNew : Fin 12 → Word := Function.update tkRow0 6 (.ptr d)
  let tHeap : Rows 12 := (s5b.heap.insert d dRowNew).insert (tkAddr i) tkRowNew
  let t : Store (NavRegs S) 12 := ⟨Function.update s5b.reg (nR S 1) (.ptr d), tHeap⟩
  have hev6 : (allocLineLink S).exec s5b = some t := by
    simp only [allocLineLink, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs5b_0, hs5b_1, hs5b_2, hs5b_3, hs5b_4, hd5bRd, htk5bRd,
      Finmap.lookup_insert, Finmap.lookup_insert_of_ne _ hdNeTk.symm,
      Option.bind_some, Pure.pure, Bind.bind]
    congr 1
    refine PointerMachine.Store.mk.injEq .. |>.mpr ⟨rfl, ?_⟩
    apply Finmap.ext_lookup; intro x
    by_cases hxTk : x = tkAddr i
    · subst hxTk; simp [tHeap, tkRowNew]
    · by_cases hxD : x = d
      · subst hxD; simp [tHeap, dRowNew, hdNeTk]
      · simp [tHeap, Finmap.lookup_insert_of_ne _ hxTk, Finmap.lookup_insert_of_ne _ hxD]
  have step6 := ((allocLineLink S).sound (nR S 17) hev6).1
  have hfull := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2
    (Routine.seq_runs (nR S 17) step3
    (Routine.seq_runs (nR S 17) step4a
    (Routine.seq_runs (nR S 17) step4b
    (Routine.seq_runs (nR S 17) step5a
    (Routine.seq_runs (nR S 17) step5b step6))))))
  have hs3Sz : s3.size = s.size + 4 := by
    change s3.heap.keys.card = s.heap.keys.card + 4
    have hdisRF : regRows.Disjoint (owned ∪ frame) := fun x h1 h2 =>
      (Finmap.mem_union.mp h2).elim (hregDisO x h1) (hregDisF x h1)
    rw [hs3h, rows_union_card hdisRF, hheap, hregKeys, List.toFinset_card_of_nodup hbuilt.distinct]
    simp only [Registry.Native.addresses, Registry.Native.lanes, List.length_cons, List.length_nil,
      List.map_cons, List.map_nil]
    omega
  have hs4aSz : s4a.size = s.size + 5 := by
    change (s3.heap.insert aLo _).keys.card = _
    rw [rows_keys_insert, Finset.card_insert_of_notMem haLoFresh]; exact congrArg (· + 1) hs3Sz
  have hs4bSz : s4b.size = s.size + 5 := by
    change s4b.heap.keys.card = _
    rw [hs4bKeys, Finset.card_insert_of_notMem haLoFresh]; exact congrArg (· + 1) hs3Sz
  have hs5aSz : s5a.size = s.size + 6 := by
    change (s4b.heap.insert aHi _).keys.card = _
    rw [rows_keys_insert, Finset.card_insert_of_notMem haHiFresh]; exact congrArg (· + 1) hs4bSz
  have hs5bSz : s5b.size = s.size + 6 := by
    have h5bK : s5b.heap.keys = insert aHi s4b.heap.keys := by
      rw [hs5bHeap, rows_keys_insert, rows_keys_insert, hs4bKeys]
    change s5b.heap.keys.card = _
    rw [h5bK, Finset.card_insert_of_notMem haHiFresh]; exact congrArg (· + 1) hs4bSz
  let c' := Registry.Native.extendedDirectory c (.line i) (Registry.Native.index d f)
    (hbuilt.fresh_for hn.bkt.reg) hbuilt.injective
  have hc'Live : c'.nodes.live = insert (.line i) c.nodes.live := rfl
  have hc'Loc : ∀ k ref, Registry.Native.loc c' k ref =
      if ref = .line i then Registry.Native.index d f k else Registry.Native.loc c k ref := by
    intro k ref; cases k <;> exact Function.update_apply ..
  have hc'Stable : ∀ k ref, ref ∈ c.nodes.live →
      Registry.Native.loc c' k ref = Registry.Native.loc c k ref := by
    intro k ref href
    rw [hc'Loc, ite_eq_right (fun eq => hiNotLive (by rw [← eq]; exact href))]
  have hc'LineD : c'.nodes.address (.line i) = d := (hc'Loc none (.line i)).trans (by simp [Registry.Native.index])
  let tickets' : Rows 12 := tickets.insert (tkAddr i) tkRowNew
  let ownedMid : Rows 12 := regRows ∪ owned
  let owned' : Rows 12 := ((((ownedMid.insert aLo rowLo).insert aHi rowHi).insert d dRowNew).insert (tkAddr i) tkRowNew)
  have hownMidDisF : ownedMid.Disjoint frame := fun x h1 h2 =>
    (Finmap.mem_union.mp h1).elim (fun h => hregDisF x h h2) (fun h => hdisOF x h h2)
  have hown'DisF : owned'.Disjoint frame := by
    intro x h1 h2
    have h2k : x ∈ frame.keys := Finmap.mem_keys.mpr h2
    have h1k : x ∈ owned'.keys := Finmap.mem_keys.mpr h1
    simp only [owned', rows_keys_insert, Finset.mem_insert] at h1k
    rcases h1k with rfl | rfl | rfl | rfl | hm
    · exact hdisOF _ (Finmap.mem_keys.mp htkInOwn) h2
    · exact hregDisF _ (Finmap.mem_keys.mp hdInReg) h2
    · exact haHiNotFrame h2k
    · exact haLoNotFrame h2k
    · exact hownMidDisF x (Finmap.mem_keys.mp hm) h2
  have htHeapEq : t.heap = owned' ∪ frame := by
    change tHeap = _
    simp only [tHeap, hs5bHeap, hs3h, owned', ownedMid, ← Finmap.union_assoc, insert_union_left]
  have hown'Keys : owned'.keys = insert aHi (insert aLo (regRows.keys ∪ owned.keys)) := by
    have hdM : d ∈ insert aHi (insert aLo (regRows.keys ∪ owned.keys)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hdInReg))
    have htkM : tkAddr i ∈ insert aHi (insert aLo (regRows.keys ∪ owned.keys)) :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ htkInOwn))
    simp only [owned', ownedMid, rows_keys_insert, Finmap.keys_union]
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem htkM), Finset.insert_eq_of_mem hdM]
  have hown'LookupOld : ∀ j ∈ owned.keys, j ≠ tkAddr i → owned'.lookup j = owned.lookup j := by
    intro j hj hneTk
    have hneD : j ≠ d := fun eq => hdNotOwn (eq ▸ hj)
    have hneHi : j ≠ aHi := fun eq => haHiNotOwn (eq ▸ hj)
    have hneLo : j ≠ aLo := fun eq => haLoNotOwn (eq ▸ hj)
    have hnotReg : j ∉ regRows := fun hm => hregDisO j hm (Finmap.mem_keys.mp hj)
    simp only [owned', ownedMid]
    rw [Finmap.lookup_insert_of_ne _ hneTk, Finmap.lookup_insert_of_ne _ hneD,
      Finmap.lookup_insert_of_ne _ hneHi, Finmap.lookup_insert_of_ne _ hneLo,
      Finmap.lookup_union_right hnotReg]
  have hown'LookupReg : ∀ j ∈ regRows.keys, j ≠ d → owned'.lookup j = regRows.lookup j := by
    intro j hj hneD
    have hneTk : j ≠ tkAddr i := fun eq => hregDisO j (Finmap.mem_keys.mp hj) (Finmap.mem_keys.mp (eq ▸ htkInOwn))
    have hneHi : j ≠ aHi := fun eq => haHiNotReg (eq ▸ hj)
    have hneLo : j ≠ aLo := fun eq => haLoNotReg (eq ▸ hj)
    simp only [owned', ownedMid]
    rw [Finmap.lookup_insert_of_ne _ hneTk, Finmap.lookup_insert_of_ne _ hneD,
      Finmap.lookup_insert_of_ne _ hneHi, Finmap.lookup_insert_of_ne _ hneLo,
      Finmap.lookup_union_left (Finmap.mem_keys.mp hj)]
  have hproj6_eq : ∀ j ∈ (regRows ∪ owned).keys,
      (Barrier.projectN 6 owned').lookup j = (Barrier.projectN 6 (regRows ∪ owned)).lookup j := by
    intro j hj
    rw [Barrier.projectN_lookup, Barrier.projectN_lookup]
    by_cases hjTk : j = tkAddr i
    · subst hjTk
      have hnotReg : tkAddr i ∉ regRows := fun hm => hregDisO _ hm (Finmap.mem_keys.mp htkInOwn)
      rw [Finmap.lookup_union_right hnotReg, htkOwnRd]
      have hlk : owned'.lookup (tkAddr i) = some tkRowNew := Finmap.lookup_insert ..
      rw [hlk, Option.map_some, Option.map_some]; congr 1
      funext k
      have hne6 : Fin.castAdd 6 k ≠ (6 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
      simp [Barrier.projectRow, tkRowNew, Function.update_of_ne hne6]
    · by_cases hjD : j = d
      · subst j
        rw [Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRow0Rd]
        have hlk : owned'.lookup d = some dRowNew := by
          simp only [owned']
          rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
        rw [hlk, Option.map_some, Option.map_some]; congr 1
        funext k
        have h1 : Fin.castAdd 6 k ≠ (10 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
        have h2 : Fin.castAdd 6 k ≠ (7 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
        have h3 : Fin.castAdd 6 k ≠ (6 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
        simp [Barrier.projectRow, dRowNew, Function.update_of_ne h1, Function.update_of_ne h2,
          Function.update_of_ne h3]
      · rw [Finmap.keys_union, Finset.mem_union] at hj
        rcases hj with hjR | hjO
        · rw [hown'LookupReg j hjR hjD, Finmap.lookup_union_left (Finmap.mem_keys.mp hjR)]
        · have hnotReg : j ∉ regRows := fun hm => hregDisO j hm (Finmap.mem_keys.mp hjO)
          rw [hown'LookupOld j hjO hjTk, Finmap.lookup_union_right hnotReg]
  obtain ⟨hregEnrol, hclosedEnrol⟩ := hbuilt.enrol hn.bkt.reg hn.bkt.regClosed hiNotLive
  have hreg' : Registry.Native.At c' (Registry.Native.moreExtra e (.line i)) (Barrier.projectN 6 owned') m.db.links := by
    refine hregEnrol.mono (fun k ref href => ?_)
    have hmem : Registry.Native.loc c' k ref ∈ (regRows ∪ owned).keys := by
      have := hregEnrol.loc_live k href
      rwa [Barrier.projectN_keys] at this
    exact hproj6_eq _ hmem
  have htk'Keys : tickets'.keys = tickets.keys := by
    rw [rows_keys_insert, Finset.insert_eq_of_mem htkInTk]
  have htk'Pt : ∀ a r, PointAt12 tickets a r → PointAt12 tickets' a r := by
    intro a r ⟨row, rd, r0p, r1p, r3p⟩
    by_cases ha : a = tkAddr i
    · subst ha
      have heq : row = tkRow0 := Option.some.inj (rd.symm.trans htkRd)
      subst heq
      exact ⟨tkRowNew, Finmap.lookup_insert ..,
        by simp [tkRowNew, r0p], by simp [tkRowNew, r1p], by simp [tkRowNew, r3p]⟩
    · exact ⟨row, (Finmap.lookup_insert_of_ne _ ha).trans rd, r0p, r1p, r3p⟩
  have htk'KeyOwned : ∀ pg a k, KeyOwned12 tickets pg a k → KeyOwned12 tickets' pg a k := by
    intro pg a k hk
    obtain ⟨row, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, hrest⟩ := hk
    refine ⟨row, rd, h0, h3, h4, h5, h6, h7, h8, h9, h11, ?_⟩
    cases k with
    | zero | bottom | top => exact hrest
    | crossing x y _ =>
      obtain ⟨pa, pb, r1, r2, hpa, hpb⟩ := hrest
      exact ⟨pa, pb, r1, r2, htk'Pt pa x hpa, htk'Pt pb y hpb⟩
  have htkNotFl : tkAddr i ∉ fleetKeys resSet slot := Finset.disjoint_left.mp hn.ticketsDisjFleet htkInTk
  have htkNotStruct : tkAddr i ∉ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
    Finset.disjoint_left.mp hn.ticketsDisjStruct htkInTk
  have hregDisFl : Disjoint regRows.keys (fleetKeys resSet slot) :=
    Finset.disjoint_left.mpr fun x h1 h2 =>
      hregDisO x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (hn.bkt.fleet.keys_sub h2))
  have haLoNotFl : aLo ∉ fleetKeys resSet slot := fun h => haLoNotOwn (hn.bkt.fleet.keys_sub h)
  have haHiNotFl : aHi ∉ fleetKeys resSet slot := fun h => haHiNotOwn (hn.bkt.fleet.keys_sub h)
  have hregIn' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∈ owned'.keys := by
    intro k ref href
    have h1 := hreg'.loc_live k href
    rwa [Barrier.projectN_keys] at h1
  have hdisjRegFl' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∉ fleetKeys resSet slot := by
    intro k ref href
    rw [hc'Live, Finset.mem_insert] at href
    rcases href with rfl | hold
    · rw [hc'Loc]; simp only [ite_true]
      exact Finset.disjoint_left.mp hregDisFl (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k))
    · rw [hc'Stable k ref hold]; exact hn.bkt.disjRegFleet k ref hold
  have hdisjRegRes' : ∀ k ref, ref ∈ c'.nodes.live → Registry.Native.loc c' k ref ∉ resSet := by
    intro k ref href
    rw [hc'Live, Finset.mem_insert] at href
    rcases href with rfl | hold
    · rw [hc'Loc]; simp only [ite_true]
      intro hm
      obtain ⟨_, _, ⟨rRow, rRd, _⟩, _⟩ := S.header_mem (hn.bkt.fleet.slots _ hm)
      exact hregDisO _ (Finmap.mem_keys.mp (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)))
        (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd))
    · rw [hc'Stable k ref hold]; exact hn.bkt.disjRegRes k ref hold
  have hfleet' : FleetRep S owned' resSet slot := by
    refine hn.bkt.fleet.congr_outside (fun r hr rRow rRd => ?_) (fun j hj => ?_)
    · have hrNeTk : r ≠ tkAddr i := by
        intro eq; subst eq
        rw [hn.resEq] at hr
        obtain ⟨u, hu, huAddr⟩ := Finset.mem_image.mp hr
        have hm : addr u ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
          Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, hu, by simp [nodeOwnKeys]⟩))
        exact htkNotStruct (huAddr ▸ hm)
      exact ⟨rRow, (hown'LookupOld r (Finmap.mem_of_lookup_eq_some rRd) hrNeTk).trans rRd, rfl, rfl⟩
    · exact hown'LookupOld j (hn.bkt.fleet.keys_sub hj) (fun eq => htkNotFl (eq ▸ hj))
  have hnewCl6 : ∀ j ∉ owned.keys, ∀ row, owned'.lookup j = some row →
      ∀ fk : Fin 6, ∀ a, row (Fin.castAdd 6 fk) = .ptr a → a ∈ regRows.keys ∪ {tkAddr i} := by
    intro j hjNotOwn row rd fk a hf
    by_cases hjD : j = d
    · subst j
      have hlk : owned'.lookup d = some dRowNew := by
        simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
      have hreq : row = dRowNew := Option.some.inj (rd.symm.trans hlk)
      subst row
      have h1 : Fin.castAdd 6 fk ≠ (10 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
      have h2 : Fin.castAdd 6 fk ≠ (7 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
      have h3 : Fin.castAdd 6 fk ≠ (6 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
      simp only [dRowNew, Function.update_of_ne h1, Function.update_of_ne h2,
        Function.update_of_ne h3] at hf
      obtain ⟨r6, rd6, h3p, h4p, h5p, hslots⟩ := hbuilt.header
      have hprojD : Barrier.projectRow 6 dRow0 = r6 := by
        have : (Barrier.projectN 6 (regRows ∪ owned)).lookup d = some (Barrier.projectRow 6 dRow0) := by
          rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRow0Rd]; rfl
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
      · change r6 4 = .ptr a at hrf; change r6 4 = s1.reg (embRegN S 1) at h4p; rw [h4p, hs1_emb1] at hrf; cases hrf
      · change r6 5 = .ptr a at hrf; change r6 5 = s1.reg (embRegN S 2) at h5p; rw [h5p, hs1_emb2] at hrf; cases hrf
    · by_cases hjHi : j = aHi
      · subst j
        have hlk : owned'.lookup aHi = some rowHi := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeHi.symm,
            Finmap.lookup_insert_of_ne _ hdNeHi.symm, Finmap.lookup_insert]
        have hreq : row = rowHi := Option.some.inj (rd.symm.trans hlk)
        subst row
        obtain ⟨r0, rd0, z0, z3, z4, z5, _, _, _, _, _, z1, z2⟩ := hkeyHi5b
        have heq : rowHi = r0 := Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd0)
        subst heq
        fin_cases fk
        · change rowHi 0 = .ptr a at hf; rw [z0] at hf; cases hf
        · change rowHi 1 = .ptr a at hf; rw [z1] at hf; cases hf
        · change rowHi 2 = .ptr a at hf; rw [z2] at hf; cases hf
        · change rowHi 3 = .ptr a at hf; rw [z3] at hf; cases hf
        · change rowHi 4 = .ptr a at hf; rw [z4] at hf; cases hf
        · change rowHi 5 = .ptr a at hf; rw [z5] at hf; cases hf
      · by_cases hjLo : j = aLo
        · subst j
          have hlk : owned'.lookup aLo = some rowLo := by
            simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeLo.symm,
              Finmap.lookup_insert_of_ne _ hdNeLo.symm, Finmap.lookup_insert_of_ne _ haHiNeLo.symm,
              Finmap.lookup_insert]
          have hreq : row = rowLo := Option.some.inj (rd.symm.trans hlk)
          subst row
          obtain ⟨r0, rd0, z0, z3, z4, z5, _, _, _, _, _, z1, z2⟩ := hkeyLo4b
          have heq : rowLo = r0 := Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd0)
          subst heq
          fin_cases fk
          · change rowLo 0 = .ptr a at hf; rw [z0] at hf; cases hf
          · change rowLo 1 = .ptr a at hf; rw [z1] at hf; cases hf
          · change rowLo 2 = .ptr a at hf; rw [z2] at hf; cases hf
          · change rowLo 3 = .ptr a at hf; rw [z3] at hf; cases hf
          · change rowLo 4 = .ptr a at hf; rw [z4] at hf; cases hf
          · change rowLo 5 = .ptr a at hf; rw [z5] at hf; cases hf
        · have hjR : j ∈ regRows.keys := by
            have hm : j ∈ owned'.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
            rw [hown'Keys] at hm; simp [hjHi, hjLo, hjNotOwn] at hm; exact hm
          rw [hown'LookupReg j hjR hjD] at rd
          have hjAddrs : j ∈ Registry.Native.addresses d (Registry.Native.lanes f) :=
            List.mem_toFinset.mp (hregKeys ▸ hjR)
          have hmemLane : ∃ k : Registry.Native.Lane, j = f k := by
            simp only [Registry.Native.addresses, Registry.Native.lanes, List.mem_cons,
              List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hjAddrs
            rcases hjAddrs with rfl | rfl | rfl | rfl
            · exact (hjD rfl).elim
            · exact ⟨.settled, rfl⟩
            · exact ⟨.canonical, rfl⟩
            · exact ⟨.actual, rfl⟩
          obtain ⟨k, rfl⟩ := hmemLane
          have hlk6 := hbuilt.links k (f k) (by cases k <;> simp [Registry.Native.lanes])
          have hproj : Barrier.projectRow 6 row = Registry.Native.blankLink (f k) d (Registry.Native.tagValue (.line i)) := by
            have : (Barrier.projectN 6 (regRows ∪ owned)).lookup (f k) = some (Barrier.projectRow 6 row) := by
              rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hjR), rd]; rfl
            exact Option.some.inj (this.symm.trans hlk6)
          have hrf := (congrFun hproj fk).symm.trans hf
          fin_cases fk <;> simp [Registry.Native.blankLink, Registry.Native.tagValue] at hrf
          · subst hrf; exact Finset.mem_union_left _ hjR
          · subst hrf; exact Finset.mem_union_left _ hjR
          · subst hrf; exact Finset.mem_union_left _ hdInReg
  have blanks : RegistryBlanks c' owned' := by
    intro k ref live row rd idx allow
    rcases Finset.mem_insert.mp live with rfl | old
    · rw [hc'Loc, ite_eq_left rfl] at rd
      cases k with
      | none =>
        have hlk : owned'.lookup d = some dRowNew := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
        obtain rfl := Option.some.inj (rd.symm.trans hlk)
        have low := allow rfl ⟨i, rfl⟩
        have high := hregExt d dRow0 hdRow0Rd (Fin.castAdd 2 idx)
        rw [show dRowNew (Fin.natAdd 6 (Fin.castAdd 2 idx)) = dRow0 (Fin.natAdd 6 (Fin.castAdd 2 idx)) by
          fin_cases idx <;> first | rfl | (simp at low)]
        exact high
      | some lane =>
        have ne : Registry.Native.index d f (some lane) ≠ d := fun eq =>
          by have h := hbuilt.injective (show Registry.Native.index d f (some lane) = Registry.Native.index d f none from eq); cases h
        rw [hown'LookupReg _ (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f _)) ne] at rd
        exact hregExt _ _ rd _
    · have ne : Registry.Native.loc c k ref ≠ tkAddr i := by
        intro eq
        apply htkNotStruct
        rw [← eq]
        apply Finset.mem_union_right
        apply Finset.mem_biUnion.mpr
        refine ⟨ref, old, ?_⟩
        cases k with
        | none => simp [Registry.Native.loc]
        | some lane => cases lane <;> simp [Registry.Native.loc]
      rw [hc'Stable k ref old, hown'LookupOld _ (hn.bkt.regIn k ref old) ne] at rd
      exact hn.bkt.blanks k ref old _ rd idx allow
  have hbkt' : SafeBuckets S c' (Registry.Native.moreExtra e (.line i)) addr point owned' resSet slot m.db := by
    refine ⟨⟨hreg', hclosedEnrol, hregIn', hfleet', ?_, ?_, ?_, ?_, hdisjRegFl', hdisjRegRes', ?_⟩, blanks⟩
    · intro u hu
      have huOld : Incidence.Ref.head u ∈ c.nodes.live := (Finset.mem_insert.mp hu).resolve_left (by simp)
      obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, hmod, hpts, hhist⟩ := hn.bkt.pages u huOld
      have hneTk : c.nodes.address (.head u) ≠ tkAddr i := fun eq =>
        htkNotStruct (eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.head u, huOld, by simp⟩))
      refine ⟨hrIn, ⟨hRow, ?_, h3⟩, hmod, hpts, hhist⟩
      have hloc := hc'Stable none (.head u) huOld
      change c'.nodes.address (.head u) = c.nodes.address (.head u) at hloc
      rw [hloc, hown'LookupOld _ (Finmap.mem_of_lookup_eq_some hRd) hneTk, hRd]
    · intro u v hu hv eq
      exact hn.bkt.pageInj u v ((Finset.mem_insert.mp hu).resolve_left (by simp))
        ((Finset.mem_insert.mp hv).resolve_left (by simp)) eq
    · intro j hj
      rw [hc'Live, Finset.mem_insert] at hj
      rcases hj with heq | hold
      · cases heq
        rw [hc'LineD]
        have hlkD : owned'.lookup d = some dRowNew := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
        obtain ⟨r6, rd6, _, h4, h5, _⟩ := hbuilt.header
        have hprojD : Barrier.projectRow 6 dRow0 = r6 := by
          have : (Barrier.projectN 6 (regRows ∪ owned)).lookup d = some (Barrier.projectRow 6 dRow0) := by
            rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRow0Rd]; rfl
          exact Option.some.inj (this.symm.trans rd6)
        refine ⟨dRowNew, hlkD, ?_, ?_⟩
        · have : dRow0 4 = .scalar (point i).1 := by
            have := congrFun hprojD 4; simpa [Barrier.projectRow, hs1_emb1] using this.trans h4
          simp [dRowNew, this]
        · have : dRow0 5 = .scalar (point i).2 := by
            have := congrFun hprojD 5; simpa [Barrier.projectRow, hs1_emb2] using this.trans h5
          simp [dRowNew, this]
      · obtain ⟨lRow, lRd, l4, l5⟩ := hn.bkt.lines j hold
        have hneTk : c.nodes.address (.line j) ≠ tkAddr i := fun eq =>
          htkNotStruct (eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.line j, hold, by simp⟩))
        have hloc := hc'Stable none (.line j) hold
        change c'.nodes.address (.line j) = c.nodes.address (.line j) at hloc
        exact ⟨lRow, by rw [hloc, hown'LookupOld _ (Finmap.mem_of_lookup_eq_some lRd) hneTk, lRd], l4, l5⟩
    · intro j1 j2 hj1 hj2 heq
      rw [hc'Live, Finset.mem_insert] at hj1 hj2
      rcases hj1 with h1 | h1 <;> rcases hj2 with h2 | h2
      · cases h1; cases h2; rfl
      · cases h1; exact (hptFresh j2 ((hn.liveLines j2).mp h2) heq.symm).elim
      · cases h2; exact (hptFresh j1 ((hn.liveLines j1).mp h1) heq).elim
      · exact hn.bkt.pointInj j1 j2 h1 h2 heq
    · intro j row rd hjNF fk a hf
      have hsub : owned.keys \ fleetKeys resSet slot ⊆ owned'.keys \ fleetKeys resSet slot := by
        intro x hx; rw [Finset.mem_sdiff] at hx ⊢
        exact ⟨hown'Keys ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hx.1)), hx.2⟩
      by_cases hjTk : j = tkAddr i
      · subst hjTk
        have hlk : owned'.lookup (tkAddr i) = some tkRowNew := Finmap.lookup_insert ..
        have hreq : row = tkRowNew := Option.some.inj (rd.symm.trans hlk)
        subst hreq
        have hne6 : Fin.castAdd 6 fk ≠ (6 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
        simp only [tkRowNew, Function.update_of_ne hne6] at hf
        rcases hn.bkt.closedNonFleet6 (tkAddr i) tkRow0 htkOwnRd htkNotFl fk a hf with h1 | h2
        · exact .inl (hsub h1)
        · exact .inr h2
      · by_cases hjD : j = d
        · subst j
          have hlk : owned'.lookup d = some dRowNew := by
            simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
          have hreq : row = dRowNew := Option.some.inj (rd.symm.trans hlk)
          subst row
          have h1 : Fin.castAdd 6 fk ≠ (10 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
          have h2 : Fin.castAdd 6 fk ≠ (7 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
          have h3 : Fin.castAdd 6 fk ≠ (6 : Fin 12) := Fin.ne_of_val_ne (by simp; omega)
          simp only [dRowNew, Function.update_of_ne h1, Function.update_of_ne h2,
            Function.update_of_ne h3] at hf
          obtain ⟨r6, rd6, h3p, h4p, h5p, hslots⟩ := hbuilt.header
          have hprojD : Barrier.projectRow 6 dRow0 = r6 := by
            have : (Barrier.projectN 6 (regRows ∪ owned)).lookup d = some (Barrier.projectRow 6 dRow0) := by
              rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hdInReg), hdRow0Rd]; rfl
            exact Option.some.inj (this.symm.trans rd6)
          have hrf : r6 fk = .ptr a := by
            have := congrFun hprojD fk; simp only [Barrier.projectRow] at this; exact this.symm.trans hf
          have haMem : a ∈ regRows.keys ∪ {tkAddr i} := by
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
            · change r6 4 = .ptr a at hrf; change r6 4 = s1.reg (embRegN S 1) at h4p; rw [h4p, hs1_emb1] at hrf; cases hrf
            · change r6 5 = .ptr a at hrf; change r6 5 = s1.reg (embRegN S 2) at h5p; rw [h5p, hs1_emb2] at hrf; cases hrf
          left
          rw [Finset.mem_sdiff, hown'Keys]
          rcases Finset.mem_union.mp haMem with haR | haTk
          · exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ haR)),
              Finset.disjoint_left.mp hregDisFl haR⟩
          · rw [Finset.mem_singleton.mp haTk]
            exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ htkInOwn)), htkNotFl⟩
        · by_cases hjHi : j = aHi
          · subst j
            have hlk : owned'.lookup aHi = some rowHi := by
              simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeHi.symm,
                Finmap.lookup_insert_of_ne _ hdNeHi.symm, Finmap.lookup_insert]
            have hreq : row = rowHi := Option.some.inj (rd.symm.trans hlk)
            subst row
            obtain ⟨r0, rd0, z0, z3, z4, z5, _, _, _, _, _, z1, z2⟩ := hkeyHi5b
            have heq : rowHi = r0 := Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd0)
            subst heq
            fin_cases fk
            · change rowHi 0 = .ptr a at hf; rw [z0] at hf; cases hf
            · change rowHi 1 = .ptr a at hf; rw [z1] at hf; cases hf
            · change rowHi 2 = .ptr a at hf; rw [z2] at hf; cases hf
            · change rowHi 3 = .ptr a at hf; rw [z3] at hf; cases hf
            · change rowHi 4 = .ptr a at hf; rw [z4] at hf; cases hf
            · change rowHi 5 = .ptr a at hf; rw [z5] at hf; cases hf
          · by_cases hjLo : j = aLo
            · subst j
              have hlk : owned'.lookup aLo = some rowLo := by
                simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeLo.symm,
                  Finmap.lookup_insert_of_ne _ hdNeLo.symm, Finmap.lookup_insert_of_ne _ haHiNeLo.symm,
                  Finmap.lookup_insert]
              have hreq : row = rowLo := Option.some.inj (rd.symm.trans hlk)
              subst row
              obtain ⟨r0, rd0, z0, z3, z4, z5, _, _, _, _, _, z1, z2⟩ := hkeyLo4b
              have heq : rowLo = r0 := Option.some.inj ((Finmap.lookup_insert ..).symm.trans rd0)
              subst heq
              fin_cases fk
              · change rowLo 0 = .ptr a at hf; rw [z0] at hf; cases hf
              · change rowLo 1 = .ptr a at hf; rw [z1] at hf; cases hf
              · change rowLo 2 = .ptr a at hf; rw [z2] at hf; cases hf
              · change rowLo 3 = .ptr a at hf; rw [z3] at hf; cases hf
              · change rowLo 4 = .ptr a at hf; rw [z4] at hf; cases hf
              · change rowLo 5 = .ptr a at hf; rw [z5] at hf; cases hf
            · by_cases hjR : j ∈ regRows.keys
              · rw [hown'LookupReg j hjR hjD] at rd
                have hjAddrs : j ∈ Registry.Native.addresses d (Registry.Native.lanes f) :=
                  List.mem_toFinset.mp (hregKeys ▸ hjR)
                have hmemLane : ∃ k : Registry.Native.Lane, j = f k := by
                  simp only [Registry.Native.addresses, Registry.Native.lanes, List.mem_cons,
                    List.map_cons, List.map_nil, List.not_mem_nil, or_false] at hjAddrs
                  rcases hjAddrs with rfl | rfl | rfl | rfl
                  · exact (hjD rfl).elim
                  · exact ⟨.settled, rfl⟩
                  · exact ⟨.canonical, rfl⟩
                  · exact ⟨.actual, rfl⟩
                obtain ⟨k, rfl⟩ := hmemLane
                have hlk6 := hbuilt.links k (f k) (by cases k <;> simp [Registry.Native.lanes])
                have hproj : Barrier.projectRow 6 row = Registry.Native.blankLink (f k) d (Registry.Native.tagValue (.line i)) := by
                  have : (Barrier.projectN 6 (regRows ∪ owned)).lookup (f k) = some (Barrier.projectRow 6 row) := by
                    rw [Barrier.projectN_lookup, Finmap.lookup_union_left (Finmap.mem_keys.mp hjR), rd]; rfl
                  exact Option.some.inj (this.symm.trans hlk6)
                have hrf := (congrFun hproj fk).symm.trans hf
                have haMem : a ∈ regRows.keys := by
                  fin_cases fk <;> simp [Registry.Native.blankLink, Registry.Native.tagValue] at hrf
                  · subst hrf; exact hjR
                  · subst hrf; exact hjR
                  · subst hrf; exact hdInReg
                left
                rw [Finset.mem_sdiff, hown'Keys]
                exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ haMem)),
                  Finset.disjoint_left.mp hregDisFl haMem⟩
              · have hjO : j ∈ owned.keys := by
                  have hm : j ∈ owned'.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd)
                  rw [hown'Keys] at hm
                  simp [hjHi, hjLo, hjR] at hm; exact hm
                rw [hown'LookupOld j hjO hjTk] at rd
                rcases hn.bkt.closedNonFleet6 j row rd hjNF fk a hf with h1 | h2
                · exact .inl (hsub h1)
                · exact .inr h2
  let loBnd' := Function.update loBnd i aLo
  let hiBnd' := Function.update hiBnd i aHi
  have hregCellsEq :
      ({c'.nodes.address (.line i), c'.link .actual (.line i),
        c'.link .canonical (.line i), c'.link .settled (.line i)} : Finset ℕ) = regRows.keys := by
    rw [hregKeys]
    have ha : c'.nodes.address (.line i) = d := hc'LineD
    have h1 : c'.link .actual (.line i) = f .actual := (hc'Loc (some .actual) (.line i)).trans (by simp [Registry.Native.index])
    have h2 : c'.link .canonical (.line i) = f .canonical := (hc'Loc (some .canonical) (.line i)).trans (by simp [Registry.Native.index])
    have h3 : c'.link .settled (.line i) = f .settled := (hc'Loc (some .settled) (.line i)).trans (by simp [Registry.Native.index])
    rw [ha, h1, h2, h3]
    ext x; simp only [Registry.Native.addresses, Registry.Native.lanes, List.map_cons, List.map_nil,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, or_false]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
  have hstruct' :
      navStructKeys c' addr loExt hiExt loBnd' hiBnd' pgSlot (rootNodes m.tree.root) (insert i lineSet) =
        insert aHi (insert aLo (regRows.keys ∪
          navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet)) := by
    unfold navStructKeys
    have hbndBi : (insert i lineSet).biUnion (fun j => ({loBnd' j, hiBnd' j} : Finset ℕ)) =
        {aLo, aHi} ∪ lineSet.biUnion (fun j => {loBnd j, hiBnd j}) := by
      rw [Finset.biUnion_insert]
      have hsame : lineSet.biUnion (fun j => ({loBnd' j, hiBnd' j} : Finset ℕ)) =
          lineSet.biUnion (fun j => {loBnd j, hiBnd j}) := by
        refine Finset.biUnion_congr rfl fun j hj => ?_
        have hne : j ≠ i := fun eq => hiFresh (eq ▸ hj)
        simp [loBnd', hiBnd', Function.update_of_ne hne]
      rw [hsame]; simp [loBnd', hiBnd']
    have hregBi : c'.nodes.live.biUnion (fun ref =>
          ({c'.nodes.address ref, c'.link .actual ref, c'.link .canonical ref, c'.link .settled ref} : Finset ℕ)) =
        regRows.keys ∪ c.nodes.live.biUnion (fun ref =>
          {c.nodes.address ref, c.link .actual ref, c.link .canonical ref, c.link .settled ref}) := by
      rw [hc'Live, Finset.biUnion_insert, hregCellsEq]
      congr 1
      refine Finset.biUnion_congr rfl fun ref href => ?_
      have h0 := hc'Stable none ref href
      have h1 := hc'Stable (some .actual) ref href
      have h2 := hc'Stable (some .canonical) ref href
      have h3 := hc'Stable (some .settled) ref href
      change c'.nodes.address ref = c.nodes.address ref at h0
      change c'.link .actual ref = c.link .actual ref at h1
      change c'.link .canonical ref = c.link .canonical ref at h2
      change c'.link .settled ref = c.link .settled ref at h3
      rw [h0, h1, h2, h3]
    rw [hbndBi, hregBi]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((hN | ((rfl | rfl) | hB)) | (hR | hC))
      · exact .inr (.inr (.inr (.inl (.inl hN))))
      · exact .inr (.inl rfl)
      · exact .inl rfl
      · exact .inr (.inr (.inr (.inl (.inr hB))))
      · exact .inr (.inr (.inl hR))
      · exact .inr (.inr (.inr (.inr hC)))
    · rintro (rfl | rfl | hR | ((hN | hB) | hC))
      · exact .inl (.inr (.inl (.inr rfl)))
      · exact .inl (.inr (.inl (.inl rfl)))
      · exact .inr (.inl hR)
      · exact .inl (.inl hN)
      · exact .inl (.inr (.inr hB))
      · exact .inr (.inr hC)
  have htree' : RootAt12 c' addr loExt hiExt pgSlot tickets' owned' m.tree.extents rootW m.tree.root := by
    cases hrt : m.tree.root with
    | empty => have := hn.tree; rw [hrt] at this; exact this
    | live h tr =>
      have ht := hn.tree; rw [hrt] at ht
      refine ⟨ht.1, ?_⟩
      have aux : ∀ {h0 : ℕ} {t0 : RecordKeys.Tree h0},
          (∀ u ∈ treeNodes h0 t0, u ∈ rootNodes m.tree.root) →
          TreeAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents h0 t0 →
          TreeAt12 c' addr loExt hiExt pgSlot tickets' owned' m.tree.extents h0 t0 := by
        intro h0 t0
        induction h0 with
        | zero =>
          intro hsub ⟨hn0, hpg0, hext0⟩
          have huR : t0.1 ∈ rootNodes m.tree.root := hsub t0.1 (.head _)
          have hmemOwn : ∀ x ∈ nodeOwnKeys addr loExt hiExt pgSlot t0.1, x ∈ owned.keys ∧ x ≠ tkAddr i := by
            intro x hx
            have hst : x ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t0.1, List.mem_toFinset.mpr huR, hx⟩))
            exact ⟨(Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _ hst)).1,
              fun eq => htkNotStruct (eq ▸ hst)⟩
          have hheadEq : c'.nodes.address (.head t0.1) = c.nodes.address (.head t0.1) :=
            hc'Stable none (.head t0.1) ((hn.liveHeads t0.1).mpr huR)
          obtain ⟨row, rd, r0n, r3n, r4n, r5n, r6n, r7n, r8n, r9n, r11n⟩ := hn0.hdr
          have hA := hmemOwn (addr t0.1) (by simp [nodeOwnKeys])
          have hL := hmemOwn (loExt t0.1) (by simp [nodeOwnKeys])
          have hH := hmemOwn (hiExt t0.1) (by simp [nodeOwnKeys])
          refine ⟨⟨⟨row, (hown'LookupOld _ hA.1 hA.2).trans rd,
            r0n, r3n, r4n, r5n, r6n, r7n, hheadEq.symm ▸ r8n, r9n, r11n⟩,
            htk'KeyOwned _ _ _ (hn0.loKey.mono (hown'LookupOld _ hL.1 hL.2)),
            htk'KeyOwned _ _ _ (hn0.hiKey.mono (hown'LookupOld _ hH.1 hH.2)),
            hn0.loNeHi, hn0.loNeAddr, hn0.hiNeAddr⟩, hpg0, hext0⟩
        | succ h0 ih0 =>
          intro hsub ⟨hn0, har0, hext0, hpgAt0, hpgSub0, hch0⟩
          have huR : t0.1 ∈ rootNodes m.tree.root := hsub t0.1 (.head _)
          have hmemOwn : ∀ x ∈ nodeOwnKeys addr loExt hiExt pgSlot t0.1, x ∈ owned.keys ∧ x ≠ tkAddr i := by
            intro x hx
            have hst : x ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
              Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t0.1, List.mem_toFinset.mpr huR, hx⟩))
            exact ⟨(Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _ hst)).1,
              fun eq => htkNotStruct (eq ▸ hst)⟩
          have hheadEq : c'.nodes.address (.head t0.1) = c.nodes.address (.head t0.1) :=
            hc'Stable none (.head t0.1) ((hn.liveHeads t0.1).mpr huR)
          obtain ⟨row, rd, r0n, r3n, r4n, r5n, r6n, r7n, r8n, r9n, r11n⟩ := hn0.hdr
          have hA := hmemOwn (addr t0.1) (by simp [nodeOwnKeys])
          have hL := hmemOwn (loExt t0.1) (by simp [nodeOwnKeys])
          have hH := hmemOwn (hiExt t0.1) (by simp [nodeOwnKeys])
          refine ⟨⟨⟨row, (hown'LookupOld _ hA.1 hA.2).trans rd,
            r0n, r3n, r4n, r5n, r6n, r7n, hheadEq.symm ▸ r8n, r9n, r11n⟩,
            htk'KeyOwned _ _ _ (hn0.loKey.mono (hown'LookupOld _ hL.1 hL.2)),
            htk'KeyOwned _ _ _ (hn0.hiKey.mono (hown'LookupOld _ hH.1 hH.2)),
            hn0.loNeHi, hn0.loNeAddr, hn0.hiNeAddr⟩, har0, hext0,
            ⟨?_, hpgAt0.keys, hpgAt0.nodup, hpgAt0.spine, hpgAt0.head⟩,
            fun x r rdX => by
              have hX := hmemOwn x (Finset.mem_union_right _ (Finmap.mem_of_lookup_eq_some rdX))
              exact (hown'LookupOld x hX.1 hX.2).trans (hpgSub0 x r rdX),
            fun ch hchM => ⟨(hch0 ch hchM).1, (hch0 ch hchM).2.1,
              ih0 (fun u hu => hsub u (.tail _ (List.mem_flatMap.mpr ⟨ch, hchM, hu⟩))) (hch0 ch hchM).2.2⟩⟩
          have hptTree : ∀ {α} {ca : α → ℕ} {pg : Rows 12} {p : RecordKeys.Page α} {rt : ℕ} {ks : Finset ℕ},
              PageTree ca tickets pg p rt ks → PageTree ca tickets' pg p rt ks := by
            intro α ca pg p rt ks hpt
            induction hpt with
            | tip ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi hneLH hneNL hneNH =>
              exact .tip ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
                (htk'KeyOwned _ _ _ hlo) (htk'KeyOwned _ _ _ hhi) hneLH hneNL hneNH
            | fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11 hlo hhi ha hb _ _ hdisLR hcard5 hdisTop ihl ihr =>
              exact .fork ndRow hlk h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h11
                (htk'KeyOwned _ _ _ hlo) (htk'KeyOwned _ _ _ hhi)
                (htk'KeyOwned _ _ _ ha) (htk'KeyOwned _ _ _ hb) ihl ihr hdisLR hcard5 hdisTop
          exact hptTree hpgAt0.tree
      exact aux (fun u hu => by rw [hrt]; exact hu) ht.2
  have hpart' : owned'.keys \ fleetKeys resSet slot =
      tickets'.keys ∪ navStructKeys c' addr loExt hiExt loBnd' hiBnd' pgSlot (rootNodes m.tree.root) (insert i lineSet) := by
    rw [hown'Keys, htk'Keys, hstruct']
    have hdis2 : ∀ x, x ∈ insert aHi (insert aLo regRows.keys) → x ∉ fleetKeys resSet slot := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact haHiNotFl
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact haLoNotFl
        · exact Finset.disjoint_left.mp hregDisFl hx2
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_union]
    have hold := Finset.ext_iff.mp hn.ownedPartition x
    simp only [Finset.mem_sdiff, Finset.mem_union] at hold
    constructor
    · rintro ⟨rfl | rfl | hR | hO, hnf⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inr (.inr (.inl hR)))
      · rcases hold.mp ⟨hO, hnf⟩ with hT | hS
        · exact .inl hT
        · exact .inr (.inr (.inr (.inr hS)))
    · rintro (hT | rfl | rfl | hR | hS)
      · have := hold.mpr (.inl hT); exact ⟨.inr (.inr (.inr this.1)), this.2⟩
      · exact ⟨.inl rfl, haHiNotFl⟩
      · exact ⟨.inr (.inl rfl), haLoNotFl⟩
      · exact ⟨.inr (.inr (.inl hR)), Finset.disjoint_left.mp hregDisFl hR⟩
      · have := hold.mpr (.inr hS); exact ⟨.inr (.inr (.inr this.1)), this.2⟩
  have hnf' : nonFleet owned' resSet slot = nonFleet owned resSet slot + 6 := by
    unfold nonFleet
    have heq : owned'.keys \ fleetKeys resSet slot =
        insert aHi (insert aLo (regRows.keys ∪ (owned.keys \ fleetKeys resSet slot))) := by
      rw [hpart', hn.ownedPartition, htk'Keys, hstruct']
      ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (hT | rfl | rfl | hR | hS)
        · exact .inr (.inr (.inr (.inl hT)))
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl hR))
        · exact .inr (.inr (.inr (.inr hS)))
      · rintro (rfl | rfl | hR | hT | hS)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inl rfl))
        · exact .inr (.inr (.inr (.inl hR)))
        · exact .inl hT
        · exact .inr (.inr (.inr (.inr hS)))
    rw [heq, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_union_of_disjoint,
      hregKeys, List.toFinset_card_of_nodup hbuilt.distinct]
    · simp [Registry.Native.addresses, Registry.Native.lanes]; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2
      exact hregDisO x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp (Finset.mem_sdiff.mp hx2).1)
    · intro hm
      rcases Finset.mem_union.mp hm with h1 | h2
      · exact haLoNotReg h1
      · exact haLoNotOwn (Finset.mem_sdiff.mp h2).1
    · intro hm
      rcases Finset.mem_insert.mp hm with h1 | hm2
      · exact haHiNeLo h1
      · rcases Finset.mem_union.mp hm2 with h2 | h3
        · exact haHiNotReg h2
        · exact haHiNotOwn (Finset.mem_sdiff.mp h3).1
  have hnav' : SafeNav S c' (Registry.Native.moreExtra e (.line i)) addr loExt hiExt loBnd' hiBnd'
      tkAddr pgSlot point tag tickets' owned' resSet (insert i lineSet) slot
      rootW nodeArW (.ptr d) nodeOrder (i :: lineOrder) m := by
    refine ⟨hbkt', htree', hn.nodesNd, hn.nodesFresh, hn.resEq, ?_, ?_, ?_, ?_, ?_, ?_, hpart',
      hn.nodeOwnDisj, hn.nodePageDisjHdr, ?_, ?_, ?_, ?_, ?_, ?_,
      hn.nodeOrderPerm, ?_, hn.nodeArHead, ?_, ?_, ?_, hn.freshEmpty⟩
    · intro u; rw [hc'Live, Finset.mem_insert]; simp [hn.liveHeads u]
    · intro j; rw [hc'Live, Finset.mem_insert, Finset.mem_insert]; simp [hn.liveLines j]
    · intro x row rd
      by_cases hx : x = tkAddr i
      · subst hx
        have heq : row = tkRowNew := Option.some.inj (rd.symm.trans (Finmap.lookup_insert ..))
        subst row; exact Finmap.lookup_insert ..
      · rw [Finmap.lookup_insert_of_ne _ hx] at rd
        exact (hown'LookupOld x (Finmap.mem_of_lookup_eq_some (hn.ticketsSub x row rd)) hx).trans (hn.ticketsSub x row rd)
    · rw [htk'Keys]; exact hn.ticketsDisjFleet
    · rw [htk'Keys, hstruct', Finset.disjoint_right]
      intro x hx hxtk
      have hxO : x ∈ owned.keys := Finmap.mem_of_lookup_eq_some (hn.ticketsSub x _ (Finmap.mem_iff.mp (Finmap.mem_keys.mp hxtk)).choose_spec)
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact haHiNotOwn hxO
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact haLoNotOwn hxO
        · rcases Finset.mem_union.mp hx2 with hxR | hxS
          · exact hregDisO x (Finmap.mem_keys.mp hxR) (Finmap.mem_keys.mp hxO)
          · exact Finset.disjoint_left.mp hn.ticketsDisjStruct hxtk hxS
    · rw [hstruct', Finset.disjoint_left]
      intro x hx hfl
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact haHiNotFl hfl
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact haLoNotFl hfl
        · rcases Finset.mem_union.mp hx2 with hxR | hxS
          · exact Finset.disjoint_left.mp hregDisFl hxR hfl
          · exact Finset.disjoint_left.mp hn.structDisjFleet hxS hfl
    · intro u hu j hj
      have huInO : ∀ x ∈ nodeOwnKeys addr loExt hiExt pgSlot u, x ∈ owned.keys := fun x hx =>
        (Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, hx⟩))))).1
      rcases Finset.mem_insert.mp hj with rfl | hjOld
      · simp only [loBnd', hiBnd', Function.update_self]
        rw [Finset.disjoint_right]; intro x hx hm
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact haLoNotOwn (huInO aLo hm)
        · have hxEq := Finset.mem_singleton.mp hx1; subst x; exact haHiNotOwn (huInO aHi hm)
      · have hne : j ≠ i := fun eq => hiFresh (eq ▸ hjOld)
        simp only [loBnd', hiBnd', Function.update_of_ne hne]
        exact hn.nodeDisjBnd u hu j hjOld
    · intro j1 hj1 j2 hj2 hne
      have hOldInO : ∀ j ∈ lineSet, ∀ x ∈ ({loBnd j, hiBnd j} : Finset ℕ), x ∈ owned.keys := fun j hj x hx =>
        (Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, hx⟩))))).1
      rcases Finset.mem_insert.mp hj1 with rfl | h1 <;> rcases Finset.mem_insert.mp hj2 with rfl | h2
      · exact (hne rfl).elim
      · have hne2 : j2 ≠ j1 := hne.symm
        simp only [loBnd', hiBnd', Function.update_self, Function.update_of_ne hne2]
        rw [Finset.disjoint_left]; intro x hx hm
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact haLoNotOwn (hOldInO j2 h2 aLo hm)
        · have hxEq := Finset.mem_singleton.mp hx1; subst x; exact haHiNotOwn (hOldInO j2 h2 aHi hm)
      · simp only [loBnd', hiBnd', Function.update_self, Function.update_of_ne hne]
        rw [Finset.disjoint_right]; intro x hx hm
        rcases Finset.mem_insert.mp hx with rfl | hx1
        · exact haLoNotOwn (hOldInO j1 h1 aLo hm)
        · have hxEq := Finset.mem_singleton.mp hx1; subst x; exact haHiNotOwn (hOldInO j1 h1 aHi hm)
      · have hne1 : j1 ≠ i := fun eq => hiFresh (eq ▸ h1)
        have hne2 : j2 ≠ i := fun eq => hiFresh (eq ▸ h2)
        simp only [loBnd', hiBnd', Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hn.bndDisj j1 h1 j2 h2 hne
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hjOld
      · simp [loBnd', hiBnd', haHiNeLo.symm]
      · have hne : j ≠ i := fun eq => hiFresh (eq ▸ hjOld)
        simp [loBnd', hiBnd', Function.update_of_ne hne, hn.bndDistinct j hjOld]
    · intro u hu k ref href hm
      have hxO : Registry.Native.loc c' k ref ∈ owned.keys :=
        (Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _
          (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr hu, hm⟩))))).1
      rw [hc'Live, Finset.mem_insert] at href
      rcases href with rfl | hold
      · rw [hc'Loc] at hxO; simp only [ite_true] at hxO
        exact hregDisO _ (Finmap.mem_keys.mp (hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k))) (Finmap.mem_keys.mp hxO)
      · rw [hc'Stable k ref hold] at hm; exact hn.nodeDisjReg u hu k ref hold hm
    · intro j hj k ref href hm
      rcases Finset.mem_insert.mp hj with rfl | hjOld
      · simp only [loBnd', hiBnd', Function.update_self, Finset.mem_insert, Finset.mem_singleton] at hm
        rw [hc'Live, Finset.mem_insert] at href
        rcases href with rfl | hold
        · rw [hc'Loc] at hm; simp only [ite_true] at hm
          have hmemR := hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)
          rcases hm with h1 | h2
          · exact haLoNotReg (h1 ▸ hmemR)
          · exact haHiNotReg (h2 ▸ hmemR)
        · rw [hc'Stable k ref hold] at hm
          have hmemO := hn.bkt.regIn k ref hold
          rcases hm with h1 | h2
          · exact haLoNotOwn (h1 ▸ hmemO)
          · exact haHiNotOwn (h2 ▸ hmemO)
      · have hne : j ≠ i := fun eq => hiFresh (eq ▸ hjOld)
        simp only [loBnd', hiBnd', Function.update_of_ne hne] at hm
        rw [hc'Live, Finset.mem_insert] at href
        rcases href with rfl | hold
        · rw [hc'Loc] at hm; simp only [ite_true] at hm
          have hmemR := hregKeys ▸ List.mem_toFinset.mpr (Registry.Native.active d f k)
          have hmemO : Registry.Native.index d f k ∈ owned.keys :=
            (Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _
              (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjOld, hm⟩))))).1
          exact hregDisO _ (Finmap.mem_keys.mp hmemR) (Finmap.mem_keys.mp hmemO)
        · rw [hc'Stable k ref hold] at hm; exact hn.bndDisjReg j hjOld k ref hold hm
    · intro j hj
      rcases Finset.mem_insert.mp hj with hji | hjOld
      · subst j
        simp only [loBnd', hiBnd', Function.update_self, hbnd0]
        have hlkD : owned'.lookup d = some dRowNew := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
        have hlkLo : owned'.lookup aLo = some rowLo := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeLo.symm,
            Finmap.lookup_insert_of_ne _ hdNeLo.symm, Finmap.lookup_insert_of_ne _ haHiNeLo.symm, Finmap.lookup_insert]
        have hlkHi : owned'.lookup aHi = some rowHi := by
          simp only [owned']; rw [Finmap.lookup_insert_of_ne _ htkNeHi.symm,
            Finmap.lookup_insert_of_ne _ hdNeHi.symm, Finmap.lookup_insert]
        have hInsLo : (s4a.heap.insert aLo rowLo).lookup aLo = some rowLo := Finmap.lookup_insert ..
        have hInsHi : (s5a.heap.insert aHi rowHi).lookup aHi = some rowHi := Finmap.lookup_insert ..
        refine ⟨⟨dRowNew, by rw [hc'LineD]; exact hlkD, by simp [dRowNew], by simp [dRowNew]⟩,
          htk'KeyOwned _ _ _ (hkeyLo4b.mono (hlkLo.trans hInsLo.symm)),
          htk'KeyOwned _ _ _ (hkeyHi5b.mono (hlkHi.trans hInsHi.symm)),
          htk'Pt _ _ ⟨tkRow0, htkRd, htk0, htk1, htk3⟩,
          ⟨tkRowNew, Finmap.lookup_insert .., by rw [hc'LineD]; simp [tkRowNew]⟩⟩
      · have hne : j ≠ i := fun eq => hiFresh (eq ▸ hjOld)
        have hloc : c'.nodes.address (.line j) = c.nodes.address (.line j) :=
          hc'Stable none (.line j) ((hn.liveLines j).mpr hjOld)
        simp only [loBnd', hiBnd', Function.update_of_ne hne]
        obtain ⟨⟨lRow, lRd, l6, l7⟩, hloB, hhiB, hptJ, ⟨tkRowJ, tkRdJ, tk6J⟩⟩ := hn.lineBounds j hjOld
        have hlNeTk : c.nodes.address (.line j) ≠ tkAddr i := fun eq =>
          htkNotStruct (eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.line j, (hn.liveLines j).mpr hjOld, by simp⟩))
        have hloNeTk : loBnd j ≠ tkAddr i := fun eq =>
          htkNotStruct (eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjOld, by simp⟩)))
        have hhiNeTk : hiBnd j ≠ tkAddr i := fun eq =>
          htkNotStruct (eq ▸ Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hjOld, by simp⟩)))
        have hloInO : loBnd j ∈ owned.keys := by obtain ⟨_, rd, _⟩ := hloB; exact Finmap.mem_of_lookup_eq_some rd
        have hhiInO : hiBnd j ∈ owned.keys := by obtain ⟨_, rd, _⟩ := hhiB; exact Finmap.mem_of_lookup_eq_some rd
        have htkJNe : tkAddr j ≠ tkAddr i := by
          intro eq
          obtain ⟨rJ, rdJ, rJ0, rJ1, _⟩ := hptJ
          have heqR : rJ = tkRow0 := Option.some.inj ((eq ▸ rdJ).symm.trans htkRd)
          subst heqR
          have hx : (point j).1 = (point i).1 := Word.scalar.inj (rJ0.symm.trans htk0)
          have hy : (point j).2 = (point i).2 := Word.scalar.inj (rJ1.symm.trans htk1)
          exact hptFresh j hjOld (Prod.ext hx hy)
        exact ⟨⟨lRow, by rw [hloc]; exact (hown'LookupOld _ (Finmap.mem_of_lookup_eq_some lRd) hlNeTk).trans lRd, l6, l7⟩,
          htk'KeyOwned _ _ _ (hloB.mono (hown'LookupOld _ hloInO hloNeTk)),
          htk'KeyOwned _ _ _ (hhiB.mono (hown'LookupOld _ hhiInO hhiNeTk)),
          htk'Pt _ _ hptJ,
          ⟨tkRowJ, (hown'LookupOld _ (Finmap.mem_of_lookup_eq_some tkRdJ) htkJNe).trans tkRdJ, by rw [hloc]; exact tk6J⟩⟩
    · have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ owned.keys ∧ x ≠ tkAddr i) →
          Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
        intro xs
        induction xs with
        | nil => intro _ _; trivial
        | cons x rest ih =>
          intro hm ⟨⟨r, rd, r10⟩, tail⟩
          exact ⟨⟨r, (hown'LookupOld x (hm x (.head _)).1 (hm x (.head _)).2).trans rd, r10⟩,
            ih (fun y hy => hm y (.tail _ hy)) tail⟩
      refine hsp _ (fun x hx => ?_) hn.nodeSpine
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have huR : u ∈ rootNodes m.tree.root := List.mem_toFinset.mp (hn.nodeOrderPerm.2 ▸ List.mem_toFinset.mpr hu)
      have hst : addr u ∈ navStructKeys c addr loExt hiExt loBnd hiBnd pgSlot (rootNodes m.tree.root) lineSet :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huR, by simp [nodeOwnKeys]⟩))
      exact ⟨(Finset.mem_sdiff.mp (hn.ownedPartition.symm ▸ Finset.mem_union_right _ hst)).1,
        fun eq => htkNotStruct (eq ▸ hst)⟩
    · refine ⟨List.nodup_cons.mpr ⟨fun hm => hiFresh (hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hm), hn.lineOrderPerm.1⟩, ?_⟩
      simp [hn.lineOrderPerm.2]
    · have hmapEq : lineOrder.map (fun j => c'.nodes.address (.line j)) =
          lineOrder.map (fun j => c.nodes.address (.line j)) := by
        refine List.map_congr_left fun j hj => ?_
        have hjL : j ∈ lineSet := hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hj
        exact hc'Stable none (.line j) ((hn.liveLines j).mpr hjL)
      rw [List.map_cons, hc'LineD, hmapEq]
      have hlkD : owned'.lookup d = some dRowNew := by
        simp only [owned']; rw [Finmap.lookup_insert_of_ne _ hdNeTk, Finmap.lookup_insert]
      refine ⟨⟨dRowNew, hlkD, by rw [← hn.lineArHead]; simp [dRowNew]⟩, ?_⟩
      have hsp : ∀ xs : List ℕ, (∀ x ∈ xs, x ∈ owned.keys ∧ x ≠ tkAddr i) →
          Arena.SpineAt (F := 10) 10 owned xs → Arena.SpineAt (F := 10) 10 owned' xs := by
        intro xs
        induction xs with
        | nil => intro _ _; trivial
        | cons x rest ih =>
          intro hm ⟨⟨r, rd, r10⟩, tail⟩
          exact ⟨⟨r, (hown'LookupOld x (hm x (.head _)).1 (hm x (.head _)).2).trans rd, r10⟩,
            ih (fun y hy => hm y (.tail _ hy)) tail⟩
      refine hsp _ (fun x hx => ?_) hn.lineSpine
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hjL : j ∈ lineSet := hn.lineOrderPerm.2 ▸ List.mem_toFinset.mpr hj
      have hjLive := (hn.liveLines j).mpr hjL
      exact ⟨hn.bkt.regIn none (.line j) hjLive,
        fun eq => htkNotStruct (eq ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨.line j, hjLive, by simp⟩))⟩
    · simp [hc'LineD, Arena.front]
  have hcostPrep : (allocLinePrep S).cost ≤ 6 := by simp [allocLinePrep, ops, Script.cost]
  have hcostCopy : (assign (.copy (embRegN S 3) (nR S 2)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
  have hcostZeroLo : (writeZeroKey S (nR S 3) (nR S 17)).cost ≤ 18 := by simp [writeZeroKey, ops, Script.cost]
  have hcostZeroHi : (writeZeroKey S (nR S 4) (nR S 17)).cost ≤ 18 := by simp [writeZeroKey, ops, Script.cost]
  have hcostLink : (allocLineLink S).cost ≤ 10 := by simp [allocLineLink, ops, Script.cost]
  have hs1Sz : s1.size = s.size := rfl
  have hs1SubSz : (Store.mk (s1.reg ∘ embRegN S) s1.heap).size = s.size := rfl
  have hs2Sz : s2.size = s3.size := rfl
  refine ⟨t, c', aLo, aHi, tickets', owned', tkRow0,
    hfull.mono (by omega) (by omega),
    htHeapEq, hown'DisF, htkRd, by rw [hc'LineD], hc'Live, hc'Stable,
    by rw [hc'LineD]; exact hnav', hnf', hown'LookupOld,
    (Function.update_of_ne (nR_ne (by decide : (0 : Fin 20) ≠ 1)) ..).trans hs5b_0,
    by rw [hc'LineD]; exact Function.update_self ..,
    by rw [hc'LineD]; exact (Function.update_of_ne (nR_ne (by decide : (2 : Fin 20) ≠ 1)) ..).trans hs5b_2,
    (fun k hk5 hk17 => by
      have hk1 : k ≠ 1 := fun eq => by subst eq; omega
      have hk2 : k ≠ 2 := fun eq => by subst eq; omega
      have hk3 : k ≠ 3 := fun eq => by subst eq; omega
      have hk4 : k ≠ 4 := fun eq => by subst eq; omega
      exact (Function.update_of_ne (nR_ne hk1) ..).trans (hs5b_nR k hk2 hk3 hk4 hk17)),
    fun j hjNotOwn row rd fk a hf => by
      rcases Finset.mem_union.mp (hnewCl6 j hjNotOwn row rd fk a hf) with haR | haTk
      · exact .inl (fun hm => hregDisO a (Finmap.mem_keys.mp haR) (Finmap.mem_keys.mp hm))
      · exact .inr (Finset.mem_singleton.mp haTk)⟩

end DCH.Unified.Bootstrap.PolyNavAlloc
