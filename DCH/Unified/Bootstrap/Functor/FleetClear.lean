module

public import DCH.Unified.Bootstrap.Functor.FleetPlace
import all DCH.Unified.Bootstrap.PolyFleet
import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyFleet
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open Merger.Physical.BridgeCode (Script Atom ops assign)
open CostShadow
open scoped Classical

variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}


theorem safe_clearLoop_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame pktRows resSet m db}
    (xs : List Registry.Native.Entry) (is : List ℕ)
    (hheap : s.heap = owned ∪ (pktRows ∪ frame))
    (hdisOP : owned.Disjoint (pktRows ∪ frame))
    (hrep : SafeBuckets S c e page point owned resSet m db)
    (hxs : xs.map Registry.Native.Entry.site = is.map Incidence.Ref.line)
    (hlive : ∀ i ∈ is, Incidence.Ref.line i ∈ c.nodes.live)
    (hpktCh : PktChain pktRows c (s.reg (hi S 3)) xs)
    (h4 : s.reg (hi S 4) = .nil)
    (h14 : s.reg (hi S 14) = (if s.reg (hi S 3) = .nil then .scalar 1 else .nil)) :
    let links' := (BucketMemory.removeLinks db.links is).ret
    ∃ t owned',
      (Routine.repeatWhile (.equal (hi S 14) (hi S 4)) (hi S 15) (clearLoopBody S)).Runs s t
        (185 * is.length + 1) (s.size + 1) ∧
      t.heap = owned' ∪ (pktRows ∪ frame) ∧ owned'.Disjoint (pktRows ∪ frame) ∧
      SafeBuckets S c e page point owned' resSet m { db with links := links' } ∧
      nonFleet owned' resSet m = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m owned owned' ∧
      owned'.keys = owned.keys ∧
      (∀ k : Fin 16, k ≠ 3 → k ≠ 14 → k ≠ 15 → t.reg (hi S k) = s.reg (hi S k)) := by
  induction xs generalizing s owned db is with
  | nil =>
    cases is with
    | cons _ _ => simp at hxs
    | nil =>
      have h3 : s.reg (hi S 3) = .nil := hpktCh
      have hstop : (Comparison.equal (hi S 14) (hi S 4)).target s = some false := by
        simp [Comparison.target, h14, h3, h4]
      exact ⟨s, owned, (Routine.while_done hstop).mono (by simp) (Nat.le_succ _),
        hheap, hdisOP, hrep, rfl, NonFleetKept.refl .., rfl, fun _ _ _ _ => rfl⟩
  | cons x xs' ih =>
    cases is with
    | nil => simp at hxs
    | cons i is' =>
      simp only [List.map_cons, List.cons.injEq] at hxs
      obtain ⟨hxSite, hxs'⟩ := hxs
      obtain ⟨h3, ⟨pRow, pRd, p0, p1⟩, hpktTail⟩ := hpktCh
      have hgo : (Comparison.equal (hi S 14) (hi S 4)).target s = some true := by
        simp [Comparison.target, h14, h3, h4]
      have hp0_eq : pRow 0 = .ptr (c.nodes.address (.line i)) := by simpa [hxSite] using p0
      have hxInPF : x.address ∈ pktRows ∪ frame := Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)))
      have hxNotOwn : x.address ∉ owned := fun hm => hdisOP x.address hm hxInPF
      have hlkP : s.heap.lookup x.address = some pRow := by
        rw [hheap, Finmap.lookup_union_right hxNotOwn,
          Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)), pRd]
      let s1 := (s.put (embReg S 0) (.ptr (c.nodes.address (.line i)))).put (embReg S 1) .nil
      have hev1 : (clearLoopPrep S).exec s = some s1 := by
        simp [clearLoopPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
          h3, hlkP, hp0_eq, s1]
      have step1 := ((clearLoopPrep S).sound (hi S 15) hev1).1
      have hcost1 : (clearLoopPrep S).cost ≤ 4 := by simp [clearLoopPrep, ops, Script.cost]
      have hs1_r0 : (RegisterMap.gather (embReg S) s1).reg 0 = .ptr (c.nodes.address (.line i)) := by
        simp [RegisterMap.gather, s1, Store.put]
      have hs1_r1 : (RegisterMap.gather (embReg S) s1).reg 1 = Registry.Native.page c none := by
        simp [RegisterMap.gather, s1, Store.put, Registry.Native.page, Incidence.Native.ownerWord]
      have hiLive : Incidence.Ref.line i ∈ c.nodes.live := hlive i (.head _)
      obtain ⟨tSub, owned1, runReg, ht2h, hdis1, hreg1, hkeys1, hkeep1, hUpper, _⟩ :=
        regEdit12_runs .actual (RegisterMap.gather (embReg S) s1) hheap hdisOP hrep.reg hrep.regIn
          hrep.closed6 hiLive none (fun _ h => by cases h) hs1_r0 hs1_r1
      have runRegL := RegisterMap.runs (regEdit12 .actual) (embReg S) s1.reg runReg
      rw [RegisterMap.store_gather] at runRegL
      let s2 := RegisterMap.store (embReg S) s1.reg tSub
      obtain ⟨hrep1, hnf1, hkept1⟩ := hrep.after_regEdit hiLive (fun _ h => by cases h) hreg1 hkeys1 hkeep1 hUpper
      have hs2hi : ∀ k : Fin 16, s2.reg (hi S k) = s.reg (hi S k) := fun k => by
        have h1' : s2.reg (hi S k) = s1.reg (hi S k) :=
          RegisterMap.outside (embReg S) s1.reg tSub.reg (fun j => (hi_ne_embReg S k j).symm)
        rw [h1']; simp [s1, Store.put, Function.update_of_ne (hi_ne_embReg S k 1), Function.update_of_ne (hi_ne_embReg S k 0)]
      have hxNotOwn1 : x.address ∉ owned1 := fun hm => hdis1 x.address hm hxInPF
      have hlkP2 : s2.heap.lookup x.address = some pRow := by
        change tSub.heap.lookup x.address = some pRow
        rw [ht2h, Finmap.lookup_union_right hxNotOwn1,
          Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)), pRd]
      let nxtW := Arena.front (xs'.map Registry.Native.Entry.address) .nil
      let s3 := (s2.put (hi S 3) nxtW).put (hi S 14) (if nxtW = .nil then .scalar 1 else .nil)
      have hev3 : (clearLoopAdv S).exec s2 = some s3 := by
        have ha : (Atom.read (hi S 3) 1 (hi S 3) : Atom (R S) 12).exec s2 = some (s2.put (hi S 3) nxtW) := by
          simp [Atom.exec, hs2hi 3, h3, hlkP2, p1, nxtW]
        have h4m : (s2.put (hi S 3) nxtW).reg (hi S 4) = .nil := by
          simp [Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 3)), hs2hi 4, h4]
        have h3m : (s2.put (hi S 3) nxtW).reg (hi S 3) = nxtW := Function.update_self ..
        simp only [clearLoopAdv, Script.exec, ha, Option.bind_some,
          setNeNilR_exec S _ (hi S 3) (hi S 4) (hi S 14) h4m, h3m, s3]
      have step3 := ((clearLoopAdv S).sound (hi S 15) hev3).1
      have hcost3 : (clearLoopAdv S).cost ≤ 6 := by simp [clearLoopAdv, setNeNilR, assign, Script.cost]
      have hbody := Routine.seq_runs (hi S 15) step1 (Routine.seq_runs (hi S 15) runRegL step3)
      have hs2Sz : s2.size = s.size := by
        change tSub.heap.keys.card = s.heap.keys.card
        rw [ht2h, hheap, card_union_disj hdis1, card_union_disj hdisOP, hkeys1]
      have hs3_3 : s3.reg (hi S 3) = nxtW := by
        simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (3 : Fin 16) ≠ 14))]
      have hs3_4 : s3.reg (hi S 4) = .nil := by
        simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14)),
          Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 3)), hs2hi 4, h4]
      have hs3_14 : s3.reg (hi S 14) = (if s3.reg (hi S 3) = .nil then .scalar 1 else .nil) := by
        rw [hs3_3]; exact Function.update_self ..
      obtain ⟨t, owned', runRest, hth, hdis', hrep', hnf', hkept', hkeys', htkeep⟩ :=
        ih s3 (owned := owned1) (db := { db with links := (Registry.edit .actual db.links i none).ret })
          is' ht2h hdis1 hrep1 hxs' (fun j hj => hlive j (.tail _ hj)) (hs3_3.symm ▸ hpktTail) hs3_4 hs3_14
      have htot := Routine.while_step hgo hbody runRest
      have hs1Sz : s1.size = s.size := rfl
      have hgSz : (RegisterMap.gather (embReg S) s1).size = s.size := rfl
      have hs3Sz : s3.size = s.size := hs2Sz
      refine ⟨t, owned', htot.mono (by simp only [List.length_cons]; omega) (by omega),
        hth, hdis', hrep', hnf'.trans hnf1, hkept1.trans hkept', hkeys'.trans hkeys1, ?_⟩
      intro k hk3 hk14 hk15
      refine (htkeep k hk3 hk14 hk15).trans ?_
      simp [s3, Store.put, Function.update_of_ne (hi_ne hk14), Function.update_of_ne (hi_ne hk3), hs2hi k]

theorem safe_polyClear_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db u}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : SafeBuckets S c e page point owned resSet m db)
    (_hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hhead : Incidence.Ref.head u ∈ c.nodes.live)
    (h1 : s.reg (hi S 1) = .ptr (c.nodes.address (.head u))) :
    let z := BucketMemory.clear hp.toVerticalHeap db u
    let zC := BucketMemory.clear (costHeap D) (shadowDB db) u
    ∃ t pktRows owned' m' xs work,
      (polyClear S).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1) ∧
      t.heap = pktRows ∪ (owned' ∪ frame) ∧
      pktRows.Disjoint owned' ∧ pktRows.Disjoint frame ∧ owned'.Disjoint frame ∧
      pktRows.keys = (xs.map Registry.Native.Entry.address).toFinset ∧
      (xs.map Registry.Native.Entry.address).Nodup ∧
      xs.map Registry.Native.Entry.site = z.ret.2.map Incidence.Ref.line ∧
      PktChain pktRows c (t.reg (hi S 2)) xs ∧
      SafeBuckets S c e page point owned' resSet m' z.ret.1 ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      fleetCap resSet m' ≤ fleetCap resSet m ∧
      fleetCredit resSet m' ≤ fleetCredit resSet m ∧
      work ≤ (S.clearC * (S.spaceC + 1) + 300) * zC.time ∧
      (∀ k : Fin 16, k = 1 ∨ (5 ≤ k.val ∧ k.val ≤ 13) → t.reg (hi S k) = s.reg (hi S k)) := by
  let s1 := s.put (embReg S 0) (s.reg (hi S 1))
  have step1 := ((clearPrepEnum S).sound (hi S 15) (s := s) (t := s1) rfl).1
  have hcost1 : (clearPrepEnum S).cost ≤ 2 := by simp [clearPrepEnum, assign, Script.cost]
  obtain ⟨book, hrepBook, hscopeBook⟩ := hrep.reg.books .actual
  have hlines' : ∀ i, Incidence.Ref.line i ∈ c.nodes.live →
      ∃ lRow, owned.lookup (c.nodes.address (.line i)) = some lRow ∧
        lRow 4 = .scalar (point i).1 ∧ lRow 5 = .scalar (point i).2 := hrep.lines
  obtain ⟨tEnum, pktRows, xs, runEnum, htEnumH, hpktDisOwn, hpktDisFrame, hpktKeys, hxsNd,
      horder, htEnum4, _, _, hlistAt⟩ :=
    regEnum12_runs .actual (RegisterMap.gather (embReg S) s1) hheap hdis hrep.reg hrep.regIn
      hrep.closed6 hrepBook hscopeBook hlines' hhead (by simp [RegisterMap.gather, s1, Store.put, h1])
  have runEnumL := RegisterMap.runs (regEnum12 .actual) (embReg S) s1.reg runEnum
  rw [RegisterMap.store_gather] at runEnumL
  let s2 := RegisterMap.store (embReg S) s1.reg tEnum
  have hs2hi : ∀ k : Fin 16, s2.reg (hi S k) = s.reg (hi S k) := fun k => by
    have h1' : s2.reg (hi S k) = s1.reg (hi S k) :=
      RegisterMap.outside (embReg S) s1.reg tEnum.reg (fun j => (hi_ne_embReg S k j).symm)
    rw [h1']; simp [s1, Store.put, Function.update_of_ne (hi_ne_embReg S k 0)]
  have hs2_e4 : s2.reg (embReg S 4) = Arena.front (xs.map Registry.Native.Entry.address) .nil := by
    change RegisterMap.words (embReg S) s1.reg tEnum.reg (embReg S 4) = _
    rw [RegisterMap.inside]; exact htEnum4
  have hpktCh : PktChain pktRows c (Arena.front (xs.map Registry.Native.Entry.address) .nil) xs :=
    pktChain_of_listAt hpktKeys hxsNd (by simpa [htEnumH, htEnum4] using hlistAt)
  have hbookEq : (Incidence.enumerate db.links.actual u).ret = book u :=
    (Incidence.enumerate_ok hrepBook u).1
  have hxsLen : xs.length = db.links.actual.count u := by
    have h1' := congrArg List.length horder
    simp only [List.length_map] at h1'
    exact h1'.trans (hrepBook.size u).symm
  let frontW := Arena.front (xs.map Registry.Native.Entry.address) .nil
  let s3 := (((s2.put (hi S 2) frontW).put (hi S 3) frontW).put (hi S 4) .nil).put (hi S 14)
    (if frontW = .nil then .scalar 1 else .nil)
  have hev3 : (clearLoopInit S).exec s2 = some s3 := by
    let sm1 := s2.put (hi S 2) frontW
    let sm2 := sm1.put (hi S 3) frontW
    let sm := sm2.put (hi S 4) .nil
    have ha1 : (Atom.assignment (.copy (embReg S 4) (hi S 2)) : Atom (R S) 12).exec s2 = some sm1 := by
      simp [Atom.exec, Assignment.eval, hs2_e4, sm1, frontW]
    have ha2 : (Atom.assignment (.copy (hi S 2) (hi S 3)) : Atom (R S) 12).exec sm1 = some sm2 := by
      simp [Atom.exec, Assignment.eval, sm1, Store.put, sm2]
    have ha3 : (Atom.assignment (.clear (hi S 4)) : Atom (R S) 12).exec sm2 = some sm := rfl
    have ha : (ops [.assignment (.copy (embReg S 4) (hi S 2)), .assignment (.copy (hi S 2) (hi S 3)),
        .assignment (.clear (hi S 4))] : Script (R S) 12).exec s2 = some sm := by
      simp only [ops, Script.exec, ha1, ha2, ha3, Option.bind_some]
    have h4m : sm.reg (hi S 4) = .nil := Function.update_self ..
    have h3m : sm.reg (hi S 3) = frontW := by
      simp [sm, sm2, Store.put, Function.update_of_ne (hi_ne (by decide : (3 : Fin 16) ≠ 4))]
    simp only [clearLoopInit, Script.exec, ha, Option.bind_some,
      setNeNilR_exec S sm (hi S 3) (hi S 4) (hi S 14) h4m, h3m, s3, sm, sm2, sm1]
  have step3 := ((clearLoopInit S).sound (hi S 15) hev3).1
  have hcost3 : (clearLoopInit S).cost ≤ 10 := by simp [clearLoopInit, ops, setNeNilR, assign, Script.cost]
  have hdisOP : owned.Disjoint (pktRows ∪ frame) := by
    intro a h1 h2
    rw [Finmap.mem_union] at h2
    rcases h2 with h2a | h2b
    · exact hpktDisOwn a h2a h1
    · exact hdis a h1 h2b
  have hs3h : s3.heap = owned ∪ (pktRows ∪ frame) := by
    change tEnum.heap = _
    rw [htEnumH]
    apply Finmap.ext_lookup
    intro a
    by_cases h1a : a ∈ pktRows
    · have hno : a ∉ owned := fun hm => hpktDisOwn a h1a hm
      rw [Finmap.lookup_union_left h1a, Finmap.lookup_union_right hno, Finmap.lookup_union_left h1a]
    · by_cases h2a : a ∈ owned
      · rw [Finmap.lookup_union_right h1a, Finmap.lookup_union_left h2a, Finmap.lookup_union_left h2a]
      · rw [Finmap.lookup_union_right h1a, Finmap.lookup_union_right h2a, Finmap.lookup_union_right h2a,
          Finmap.lookup_union_right h1a]
  have hs3_3 : s3.reg (hi S 3) = frontW := by
    simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (3 : Fin 16) ≠ 14)),
      Function.update_of_ne (hi_ne (by decide : (3 : Fin 16) ≠ 4))]
  have hs3_4 : s3.reg (hi S 4) = .nil := by
    simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14))]
  have hs3_14 : s3.reg (hi S 14) = (if s3.reg (hi S 3) = .nil then .scalar 1 else .nil) := by
    rw [hs3_3]; exact Function.update_self ..
  obtain ⟨s4, owned1, runLoop, hs4h, hdis1, hrep1, hnf1, hkept1, hkeys1, hs4keep⟩ :=
    safe_clearLoop_runs S s3 xs (book u) hs3h hdisOP hrep horder
      (fun i hi => (hscopeBook u i hi).2) (hs3_3.symm ▸ hpktCh) hs3_4 hs3_14
  obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, _, _, hhU⟩ := hrep1.pages u hhead
  have hs4_1 : s4.reg (hi S 1) = .ptr (c.nodes.address (.head u)) := by
    refine (hs4keep 1 (by decide) (by decide) (by decide)).trans ?_
    simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 14)),
      Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 4)),
      Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 3)),
      Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 2)), hs2hi 1, h1]
  have hlkH : s4.heap.lookup (c.nodes.address (.head u)) = some hRow := by
    rw [hs4h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hRd)), hRd]
  let r := page u
  let s5 := s4.put (embS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)
  have hev5 : (clearPrepS S).exec s4 = some s5 := by
    simp [clearPrepS, Script.exec, Atom.exec, hs4_1, hlkH, h3, s5, r]
  have step5 := ((clearPrepS S).sound (hi S 15) hev5).1
  have hcost5 : (clearPrepS S).cost ≤ 2 := by simp [clearPrepS, Script.cost]
  obtain ⟨hsplit, hdisMR, _, _⟩ := slot_split hrep1.fleet hrIn hdis1
  have hat5 : S.At (RegisterMap.gather (embS S) s5).heap r (m r).header (m r).state (m r).owned := by
    change S.At s4.heap r (m r).header (m r).state (m r).owned
    rw [hs4h]; exact slot_at_union hrep1.fleet hrIn
  have hs5h : (RegisterMap.gather (embS S) s5).heap =
      (m r).owned ∪ (dropKeys owned1 (m r).owned.keys ∪ (pktRows ∪ frame)) := by
    change s4.heap = _; rw [hs4h]; exact hsplit
  obtain ⟨tS, ownedS', wClear, runClear, htSh, hdisS, hatS, hpresS, hwClear⟩ :=
    S.clear_runs (RegisterMap.gather (embS S) s5) (m r).owned
      (dropKeys owned1 (m r).owned.keys ∪ (pktRows ∪ frame))
      r (m r).header (m r).state hs5h hdisMR hat5
      (by simp [RegisterMap.gather, s5, Store.put])
  have runClearL := RegisterMap.runs S.clear (embS S) s5.reg runClear
  rw [RegisterMap.store_gather] at runClearL
  let t := RegisterMap.store (embS S) s5.reg tS
  obtain ⟨hatOwn', hdisRest', hdisOwnPF'⟩ := slot_drop_frame hrep1.fleet hrIn hdis1 hdisS (htSh ▸ hatS)
  obtain ⟨hrep', hcred', hnf', hkept'⟩ := hrep1.after_slot (hNew := SecondaryStore.empty hp.toVerticalHeap)
    hhead hdisRest' hatOwn' hpresS
    (by simp [S.empty_spec.1, SecondaryStore.empty])
    (by simp [S.empty_spec.2.1, SecondaryStore.empty, Columns.Dictionary.contents])
    (by simp [S.empty_spec.2.2.1, SecondaryStore.empty])
  let owned' := ownedS' ∪ dropKeys owned1 (m r).owned.keys
  let m' := Function.update m r ⟨(m r).header, S.emptyState, ownedS'⟩
  have hpktDisOwn' : pktRows.Disjoint owned' := fun a h1a h2a =>
    hdisOwnPF' a h2a (Finmap.mem_union.mpr (.inl h1a))
  have hdisOF' : owned'.Disjoint frame := fun a h1a h2a =>
    hdisOwnPF' a h1a (Finmap.mem_union.mpr (.inr h2a))
  have hth : t.heap = pktRows ∪ (owned' ∪ frame) := by
    change tS.heap = _
    rw [htSh, ← Finmap.union_assoc]
    change (owned' ∪ (pktRows ∪ frame)) = pktRows ∪ (owned' ∪ frame)
    apply Finmap.ext_lookup
    intro a
    by_cases h1a : a ∈ pktRows
    · have hno : a ∉ owned' := fun hm => hpktDisOwn' a h1a hm
      rw [Finmap.lookup_union_right hno, Finmap.lookup_union_left h1a, Finmap.lookup_union_left h1a]
    · by_cases h2a : a ∈ owned'
      · rw [Finmap.lookup_union_left h2a, Finmap.lookup_union_right h1a, Finmap.lookup_union_left h2a]
      · rw [Finmap.lookup_union_right h2a, Finmap.lookup_union_right h1a, Finmap.lookup_union_right h1a,
          Finmap.lookup_union_right h2a]
  have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
    change s.heap.keys.card ≤ _
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hrep.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdis a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
  have hpktCard : pktRows.keys.card = db.links.actual.count u := by
    rw [hpktKeys, List.toFinset_card_of_nodup hxsNd, List.length_map, hxsLen]
  have hs2Sz : s2.size = s.size + db.links.actual.count u := by
    change tEnum.heap.keys.card = s.heap.keys.card + _
    rw [htEnumH, ← hheap, Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard, Nat.add_comm]
    rw [Finset.disjoint_left]
    intro a h1a h2a
    rw [hheap, Finmap.keys_union, Finset.mem_union] at h2a
    rcases h2a with h2o | h2f
    · exact hpktDisOwn a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2o)
    · exact hpktDisFrame a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2f)
  have hs4Sz : s4.size = s2.size := by
    change s4.heap.keys.card = s2.heap.keys.card
    rw [hs4h, show s2.heap = owned ∪ (pktRows ∪ frame) from hs3h,
      card_union_disj hdis1, card_union_disj hdisOP, hkeys1]
  have hcapLe : fleetCap resSet m' ≤ fleetCap resSet m := by
    have h1' := fleetCap_update (m := m) hrIn ⟨(m r).header, S.emptyState, ownedS'⟩
    have h0 : S.history S.emptyState = 0 := S.empty_spec.2.2.1
    have hmul : S.spaceC * (1 + 0) ≤ S.spaceC * (1 + S.history (m r).state) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [h0] at h1'; dsimp only [m', r] at h1' hmul ⊢; omega
  have hcredLe : fleetCredit resSet m' ≤ fleetCredit resSet m := by
    have h0 : S.credit S.emptyState = 0 := S.empty_spec.2.2.2
    have hcredR : fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit S.emptyState := hcred'
    omega
  have ht2 : t.reg (hi S 2) = frontW := by
    have h1' : t.reg (hi S 2) = s5.reg (hi S 2) :=
      RegisterMap.outside (embS S) s5.reg tS.reg (fun j => (hi_ne_embS S 2 j).symm)
    rw [h1']
    simp only [s5, Store.put, Function.update_of_ne (hi_ne_embS S 2 ⟨0, by have := S.hregs; omega⟩)]
    refine (hs4keep 2 (by decide) (by decide) (by decide)).trans ?_
    simp [s3, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 14)),
      Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 4)),
      Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 3))]
  have hwhole := Routine.seq_runs (hi S 15) step1
    (Routine.seq_runs (hi S 15) runEnumL
      (Routine.seq_runs (hi S 15) step3
        (Routine.seq_runs (hi S 15) runLoop
          (Routine.seq_runs (hi S 15) step5 runClearL))))
  have hbookLen : (book u).length = db.links.actual.count u := (hrepBook.size u).symm
  have hzC : db.links.actual.count u + (1 + (db.heaps u).epoch.history) + 4 ≤
      (BucketMemory.clear (costHeap D) (shadowDB db) u).time := by
    have hremGe : ∀ (st : Registry.State) (l : List ℕ), l.length + 1 ≤ (BucketMemory.removeLinks st l).time := by
      intro st l
      induction l generalizing st with
      | nil => simp [BucketMemory.removeLinks]
      | cons x xs ih =>
        simp only [BucketMemory.removeLinks, List.length_cons]
        have := ih (Registry.edit .actual st x none).ret; omega
    have hrem := hremGe db.links (Incidence.enumerate db.links.actual u).ret
    rw [hbookEq, hbookLen] at hrem
    have hsp : (costHeap D).space (shadowStore (db.heaps u)).heap = 1 + (db.heaps u).epoch.history := rfl
    simp only [BucketMemory.clear, shadowDB]
    rw [hbookEq, hsp]; omega
  have hslotCard : (m r).owned.keys.card ≤ S.spaceC * (1 + (db.heaps u).epoch.history) := by
    have hhU' : S.history (m r).state = (db.heaps u).epoch.history := hhU
    rw [← hhU']; exact S.live_space (hrep.fleet.slots r hrIn)
  have hwClearBnd : wClear ≤ S.clearC * (S.spaceC + 1) * (1 + (db.heaps u).epoch.history) := by
    have h1' : 1 + (m r).owned.keys.card ≤ (S.spaceC + 1) * (1 + (db.heaps u).epoch.history) := by
      have hpos : 1 ≤ 1 + (db.heaps u).epoch.history := by omega
      nlinarith only [hslotCard, hpos]
    calc wClear ≤ S.clearC * (1 + (m r).owned.keys.card) := hwClear
      _ ≤ S.clearC * ((S.spaceC + 1) * (1 + (db.heaps u).epoch.history)) := Nat.mul_le_mul_left _ h1'
      _ = S.clearC * (S.spaceC + 1) * (1 + (db.heaps u).epoch.history) := by ring
  refine ⟨t, pktRows, owned', m', xs, _,
    hwhole.mono le_rfl (by
      have h1s : s1.size = s.size := rfl
      have h3s : s3.size = s2.size := rfl
      have h5s : s5.size = s4.size := rfl
      have hg1 : (RegisterMap.gather (embReg S) s1).size = s.size := rfl
      have hg5 : (RegisterMap.gather (embS S) s5).size = s4.size := rfl
      omega),
    hth, hpktDisOwn', hpktDisFrame, hdisOF', hpktKeys, hxsNd,
    by simpa [BucketMemory.clear, hbookEq] using horder,
    ht2.symm ▸ hpktCh,
    by simpa [BucketMemory.clear, hbookEq] using hrep',
    hnf'.trans hnf1, hkept1.trans hkept', hcapLe, hcredLe, ?_, ?_⟩
  · have hz1 : 1 + (db.heaps u).epoch.history ≤ (BucketMemory.clear (costHeap D) (shadowDB db) u).time := by omega
    have hz2 : db.links.actual.count u + 1 ≤ (BucketMemory.clear (costHeap D) (shadowDB db) u).time := by omega
    have hm1 : S.clearC * (S.spaceC + 1) * (1 + (db.heaps u).epoch.history) ≤
        S.clearC * (S.spaceC + 1) * (BucketMemory.clear (costHeap D) (shadowDB db) u).time :=
      Nat.mul_le_mul_left _ hz1
    have hm2 : 300 * (db.links.actual.count u + 1) ≤
        300 * (BucketMemory.clear (costHeap D) (shadowDB db) u).time :=
      Nat.mul_le_mul_left _ hz2
    rw [Nat.add_mul]
    rw [hbookLen]
    omega
  · intro k hk
    have h1' : t.reg (hi S k) = s5.reg (hi S k) :=
      RegisterMap.outside (embS S) s5.reg tS.reg (fun j => (hi_ne_embS S k j).symm)
    rw [h1']
    simp only [s5, Store.put, Function.update_of_ne (hi_ne_embS S k ⟨0, by have := S.hregs; omega⟩)]
    have hkVal : k.val = 1 ∨ 5 ≤ k.val ∧ k.val ≤ 13 := hk.imp (congrArg Fin.val) id
    have hk3 : k ≠ 3 := fun eq => by rw [eq] at hkVal; omega
    have hk14 : k ≠ 14 := fun eq => by rw [eq] at hkVal; omega
    have hk15 : k ≠ 15 := fun eq => by rw [eq] at hkVal; omega
    have hk2 : k ≠ 2 := fun eq => by rw [eq] at hkVal; omega
    have hk4 : k ≠ 4 := fun eq => by rw [eq] at hkVal; omega
    refine (hs4keep k hk3 hk14 hk15).trans ?_
    simp [s3, Store.put, Function.update_of_ne (hi_ne hk14), Function.update_of_ne (hi_ne hk4),
      Function.update_of_ne (hi_ne hk3), Function.update_of_ne (hi_ne hk2), hs2hi k]

end DCH.Unified.Bootstrap.PolyFleet
