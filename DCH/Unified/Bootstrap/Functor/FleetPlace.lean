module

public import DCH.Unified.Bootstrap.Functor.Registry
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


theorem safe_polyEditHome_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db i} {dest : Option ℕ}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : SafeBuckets S c e page point owned resSet m db)
    (hline : Incidence.Ref.line i ∈ c.nodes.live)
    (hroom : Registry.Native.Room c dest)
    (h0 : s.reg (hi S 0) = .ptr (c.nodes.address (.line i)))
    (h1 : s.reg (hi S 1) = Registry.Native.page c dest) :
    let z := BucketMemory.editHome db i dest
    ∃ t owned',
      (polyEditHome S).Runs s t 172 (s.size + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeBuckets S c e page point owned' resSet m z.ret ∧
      nonFleet owned' resSet m = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m owned owned' ∧
      (∀ k : Fin 16, k.val < 15 → t.reg (hi S k) = s.reg (hi S k)) := by
  let s1 := (s.put (embReg S 0) (s.reg (hi S 0))).put (embReg S 1) (s.reg (hi S 1))
  have hev1 : (prepReg01 S).exec s = some s1 := by
    have hne : hi S 1 ≠ embReg S 0 := hi_ne_embReg S 1 0
    simp [prepReg01, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      Function.update_of_ne hne, s1]
  have step1 := ((prepReg01 S).sound (hi S 15) hev1).1
  have hcost1 : (prepReg01 S).cost ≤ 4 := by simp [prepReg01, ops, Script.cost]
  have hs1_r0 : (RegisterMap.gather (embReg S) s1).reg 0 = .ptr (c.nodes.address (.line i)) := by
    simp [RegisterMap.gather, s1, Store.put, h0]
  have hs1_r1 : (RegisterMap.gather (embReg S) s1).reg 1 = Registry.Native.page c dest := by
    simp [RegisterMap.gather, s1, Store.put, h1]
  obtain ⟨tSub, owned', runSub, hth, hdis', hreg', hkeys', hkeep, hUpper, _⟩ :=
    regEdit12_runs .canonical (RegisterMap.gather (embReg S) s1) hheap hdis hrep.reg hrep.regIn
      hrep.closed6 hline dest hroom hs1_r0 hs1_r1
  have runLift := RegisterMap.runs (regEdit12 .canonical) (embReg S) s1.reg runSub
  rw [RegisterMap.store_gather] at runLift
  let t := RegisterMap.store (embReg S) s1.reg tSub
  have hwhole := Routine.seq_runs (hi S 15) step1 runLift
  obtain ⟨hrep', hnf', hkept'⟩ := hrep.after_regEdit hline hroom hreg' hkeys' hkeep hUpper
  refine ⟨t, owned', hwhole.mono (by omega) (by simp [s1, Store.size, Store.put, RegisterMap.gather]),
    hth, hdis', hrep', hnf', hkept', ?_⟩
  intro k _
  have h1' : t.reg (hi S k) = s1.reg (hi S k) :=
    RegisterMap.outside (embReg S) s1.reg tSub.reg (fun j => (hi_ne_embReg S k j).symm)
  rw [h1']
  simp [s1, Store.put, Function.update_of_ne (hi_ne_embReg S k 1), Function.update_of_ne (hi_ne_embReg S k 0)]

theorem safe_polyPlace_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db i u}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : SafeBuckets S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hfresh : db.links.actual.owner i = none)
    (hline : Incidence.Ref.line i ∈ c.nodes.live)
    (hhead : Incidence.Ref.head u ∈ c.nodes.live)
    (h0 : s.reg (hi S 0) = .ptr (c.nodes.address (.line i)))
    (h1 : s.reg (hi S 1) = .ptr (c.nodes.address (.head u))) :
    let z := BucketMemory.place hp.toVerticalHeap point db i (some u)
    let zC := BucketMemory.place (costHeap D) point (shadowDB db) i (some u)
    ∃ t owned' m' work,
      (polyPlace S).Runs s t work (frame.keys.card + nonFleet owned resSet m + fleetCap resSet m' + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeBuckets S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      fleetCap resSet m ≤ fleetCap resSet m' ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + (S.rate + 180) * zC.time ∧
      (∀ k : Fin 16, k.val < 15 → t.reg (hi S k) = s.reg (hi S k)) := by
  have hroom : Registry.Native.Room c (some u) := fun v hv => by cases hv; exact hhead
  have hnotMem : point i ∉ BucketMemory.contents db u := hrep.not_mem_of_none hval hfresh hline
  let s1 := (s.put (embReg S 0) (s.reg (hi S 0))).put (embReg S 1) (s.reg (hi S 1))
  have hev1 : (prepReg01 S).exec s = some s1 := by
    have hne : hi S 1 ≠ embReg S 0 := hi_ne_embReg S 1 0
    simp [prepReg01, ops, Script.exec, Atom.exec, Assignment.eval, Store.put, Function.update_of_ne hne, s1]
  have step1 := ((prepReg01 S).sound (hi S 15) hev1).1
  have hcost1 : (prepReg01 S).cost ≤ 4 := by simp [prepReg01, ops, Script.cost]
  have hs1_r0 : (RegisterMap.gather (embReg S) s1).reg 0 = .ptr (c.nodes.address (.line i)) := by
    simp [RegisterMap.gather, s1, Store.put, h0]
  have hs1_r1 : (RegisterMap.gather (embReg S) s1).reg 1 = Registry.Native.page c (some u) := by
    simp [RegisterMap.gather, s1, Store.put, h1, Registry.Native.page, Incidence.Native.ownerWord]
  obtain ⟨tSub, owned1, runReg, ht2h, hdis1, hreg1, hkeys1, hkeep1, hUpper, _⟩ :=
    regEdit12_runs .actual (RegisterMap.gather (embReg S) s1) hheap hdis hrep.reg hrep.regIn
      hrep.closed6 hline (some u) hroom hs1_r0 hs1_r1
  have runRegL := RegisterMap.runs (regEdit12 .actual) (embReg S) s1.reg runReg
  rw [RegisterMap.store_gather] at runRegL
  let s2 := RegisterMap.store (embReg S) s1.reg tSub
  obtain ⟨hrep1, hnf1, hkept1⟩ := hrep.after_regEdit hline hroom hreg1 hkeys1 hkeep1 hUpper
  have hs2hi : ∀ k : Fin 16, s2.reg (hi S k) = s.reg (hi S k) := fun k => by
    have h1' : s2.reg (hi S k) = s1.reg (hi S k) :=
      RegisterMap.outside (embReg S) s1.reg tSub.reg (fun j => (hi_ne_embReg S k j).symm)
    rw [h1']; simp [s1, Store.put, Function.update_of_ne (hi_ne_embReg S k 1), Function.update_of_ne (hi_ne_embReg S k 0)]
  obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, hmU, hpU, hhU⟩ := hrep1.pages u hhead
  obtain ⟨lRow, lRd, l4, l5⟩ := hrep1.lines i hline
  have hlkH : s2.heap.lookup (c.nodes.address (.head u)) = some hRow := by
    change tSub.heap.lookup (c.nodes.address (.head u)) = some hRow
    rw [ht2h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hRd)), hRd]
  have hlkL : s2.heap.lookup (c.nodes.address (.line i)) = some lRow := by
    change tSub.heap.lookup (c.nodes.address (.line i)) = some lRow
    rw [ht2h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lRd)), lRd]
  let r := page u
  let s3a := s2.put (embS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)
  let s3b := s3a.put (embS S ⟨1, by have := S.hregs; omega⟩) (.scalar (point i).1)
  let s3 := s3b.put (embS S ⟨2, by have := S.hregs; omega⟩) (.scalar (point i).2)
  have hev3 : (placePrepS S).exec s2 = some s3 := by
    have ha : (Atom.read (hi S 1) 3 (embS S ⟨0, by have := S.hregs; omega⟩) : Atom (R S) 12).exec s2 = some s3a := by
      simp [Atom.exec, hs2hi 1, h1, hlkH, h3, s3a, r]
    have hb : (Atom.read (hi S 0) 4 (embS S ⟨1, by have := S.hregs; omega⟩) : Atom (R S) 12).exec s3a = some s3b := by
      have hr0 : s3a.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
        simp [s3a, Store.put, Function.update_of_ne (hi_ne_embS S 0 ⟨0, by have := S.hregs; omega⟩), hs2hi 0, h0]
      simp [Atom.exec, hr0, show s3a.heap = s2.heap from rfl, hlkL, l4, s3b]
    have hc : (Atom.read (hi S 0) 5 (embS S ⟨2, by have := S.hregs; omega⟩) : Atom (R S) 12).exec s3b = some s3 := by
      have hr0 : s3b.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
        simp [s3b, s3a, Store.put, Function.update_of_ne (hi_ne_embS S 0 ⟨1, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne_embS S 0 ⟨0, by have := S.hregs; omega⟩), hs2hi 0, h0]
      simp [Atom.exec, hr0, show s3b.heap = s2.heap from rfl, hlkL, l5, s3]
    simp [placePrepS, ops, Script.exec, ha, hb, hc]
  have step3 := ((placePrepS S).sound (hi S 15) hev3).1
  have hcost3 : (placePrepS S).cost ≤ 6 := by simp [placePrepS, ops, Script.cost]
  obtain ⟨hsplit, hdisMR, _, _⟩ := slot_split hrep1.fleet hrIn hdis1
  have hat3 : S.At (RegisterMap.gather (embS S) s3).heap r (m r).header (m r).state (m r).owned := by
    change S.At tSub.heap r (m r).header (m r).state (m r).owned
    rw [ht2h]; exact slot_at_union hrep1.fleet hrIn
  have hs3h : (RegisterMap.gather (embS S) s3).heap = (m r).owned ∪ (dropKeys owned1 (m r).owned.keys ∪ frame) := by
    change tSub.heap = _; rw [ht2h]; exact hsplit
  have hne01 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨1, by have := S.hregs; omega⟩ := by
    intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
  have hne02 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
    intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
  have hne12 : embS S ⟨1, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
    intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
  obtain ⟨tS, ownedS', st', wS, runS, htSh, hdisS, hatS, hmodS, hptsS, hhistS, hpresS, hworkS⟩ :=
    S.insert_runs (RegisterMap.gather (embS S) s3) (m r).owned (dropKeys owned1 (m r).owned.keys ∪ frame)
      r (m r).header (m r).state (point i) hs3h hdisMR hat3 (hpU.symm ▸ hnotMem)
      (by simp [RegisterMap.gather, s3, s3b, s3a, Store.put, hne02, hne01])
      (by simp [RegisterMap.gather, s3, s3b, Store.put, hne12])
      (by simp [RegisterMap.gather, s3, Store.put])
  have runSL := RegisterMap.runs S.insert (embS S) s3.reg runS
  rw [RegisterMap.store_gather] at runSL
  let t := RegisterMap.store (embS S) s3.reg tS
  obtain ⟨hatOwn', hdisRest', hdisOwnF'⟩ := slot_drop_frame hrep1.fleet hrIn hdis1 hdisS (htSh ▸ hatS)
  obtain ⟨hmodZ, hhistZ, hcontZ, htimeC⟩ := place_eq_insert (D := D) hval hnotMem
  have hmodEq : S.model st' = ((BucketMemory.place hp.toVerticalHeap point db i (some u)).ret.heaps u).heap := by
    rw [hmodS, hmU, hmodZ]
  have hptsEq : S.points st' = Columns.Dictionary.contents ((BucketMemory.place hp.toVerticalHeap point db i (some u)).ret.heaps u).members := by
    rw [hptsS, hpU, hcontZ]; rfl
  have hhistEq : S.history st' = ((BucketMemory.place hp.toVerticalHeap point db i (some u)).ret.heaps u).epoch.history := by
    rw [hhistS, hhU, hhistZ]
  obtain ⟨hrep', hcred', hnf', hkept'⟩ := hrep1.after_slot hhead hdisRest' hatOwn' hpresS hmodEq hptsEq hhistEq
  let owned' := ownedS' ∪ dropKeys owned1 (m r).owned.keys
  let m' := Function.update m r ⟨(m r).header, st', ownedS'⟩
  have hcapGe : fleetCap resSet m ≤ fleetCap resSet m' :=
    fleetCap_update_ge hrIn ⟨(m r).header, st', ownedS'⟩ (by simp [hhistS, r])
  have hpeakS : S.spaceC * (1 + S.history (m r).state + 1) + (dropKeys owned1 (m r).owned.keys ∪ frame).keys.card ≤
      frame.keys.card + nonFleet owned resSet m + fleetCap resSet m' := by
    have hsp := slot_peak_le hrep1.toBucketRep hrIn hdis1 ⟨(m r).header, st', ownedS'⟩
    simp only [hhistS, hnf1] at hsp
    change S.spaceC * (1 + S.history (m r).state + 1) + _ ≤ _
    have hadd : 1 + S.history (m r).state + 1 = 1 + (S.history (m r).state + 1) := by omega
    rw [hadd]; exact hsp
  have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
    change s.heap.keys.card ≤ _
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hrep.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2; exact hdis x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)
  have hs2Sz : s2.size = s.size := by
    change tSub.heap.keys.card = s.heap.keys.card
    rw [ht2h, hheap, Finmap.keys_union, Finmap.keys_union, Finset.card_union_of_disjoint,
      Finset.card_union_of_disjoint, hkeys1]
    · rw [Finset.disjoint_left]; intro x hx1 hx2; exact hdis x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)
    · rw [Finset.disjoint_left]; intro x hx1 hx2; exact hdis1 x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)
  have hwhole := Routine.seq_runs (hi S 15) step1
    (Routine.seq_runs (hi S 15) runRegL (Routine.seq_runs (hi S 15) step3 runSL))
  refine ⟨t, owned', m', _,
    hwhole.mono le_rfl (by
      have h1s : s1.size = s.size := rfl
      have h3s : s3.size = s2.size := rfl
      have hgSz : (RegisterMap.gather (embReg S) s1).size = s.size := rfl
      omega),
    by change tS.heap = _; rw [htSh, Finmap.union_assoc], hdisOwnF',
    by simpa [BucketMemory.place] using hrep', hnf'.trans hnf1, hkept1.trans hkept', hcapGe, ?_, ?_⟩
  · have hposC : 1 ≤ (BucketMemory.place (costHeap D) point (shadowDB db) i (some u)).time := by omega
    have hhU' : S.history (m r).state = (db.heaps u).epoch.history := hhU
    have hcredR : fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit st' := hcred'
    have hlogC : logBudget (S.history (m r).state + 1) ≤
        (BucketMemory.place (costHeap D) point (shadowDB db) i (some u)).time := by rw [hhU']; omega
    have hmulR : S.rate * logBudget (S.history (m r).state + 1) ≤
        S.rate * (BucketMemory.place (costHeap D) point (shadowDB db) i (some u)).time :=
      Nat.mul_le_mul_left _ hlogC
    have hmulC : 180 ≤ 180 * (BucketMemory.place (costHeap D) point (shadowDB db) i (some u)).time := by omega
    rw [Nat.add_mul]
    omega
  · intro k _
    have htOut : t.reg (hi S k) = s3.reg (hi S k) :=
      RegisterMap.outside (embS S) s3.reg tS.reg (fun j => (hi_ne_embS S k j).symm)
    rw [htOut]
    simp only [s3, s3b, s3a, Store.put,
      Function.update_of_ne (hi_ne_embS S k ⟨2, by have := S.hregs; omega⟩),
      Function.update_of_ne (hi_ne_embS S k ⟨1, by have := S.hregs; omega⟩),
      Function.update_of_ne (hi_ne_embS S k ⟨0, by have := S.hregs; omega⟩), hs2hi k]

end DCH.Unified.Bootstrap.PolyFleet
