module

public import DCH.Unified.Bootstrap.Functor.FleetLoad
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


theorem safe_polyErase_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {c e page point owned frame resSet m db i}
    (hheap : s.heap = owned ∪ frame) (hdis : owned.Disjoint frame)
    (hrep : SafeBuckets S c e page point owned resSet m db)
    (hval : BucketMemory.Valid hp.toVerticalHeap point db)
    (hline : Incidence.Ref.line i ∈ c.nodes.live)
    (h0 : s.reg (hi S 0) = .ptr (c.nodes.address (.line i))) :
    let z := BucketMemory.erase hp.toVerticalHeap point db i
    let zC := BucketMemory.erase (costHeap D) point (shadowDB db) i
    ∃ t owned' m' work,
      (polyErase S).Runs s t work
        (frame.keys.card + nonFleet owned resSet m + fleetCap resSet m +
          (db.links.actual.owner i).elim 0 (fun u => db.links.actual.count u) + 1) ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      SafeBuckets S c e page point owned' resSet m' z.ret ∧
      nonFleet owned' resSet m' = nonFleet owned resSet m ∧
      NonFleetKept c resSet m m' owned owned' ∧
      fleetCap resSet m' ≤ fleetCap resSet m ∧
      work + fleetCredit resSet m' ≤ fleetCredit resSet m + polyRate S * zC.time ∧
      (∀ k : Fin 16, 8 ≤ k.val ∧ k.val ≤ 12 → t.reg (hi S k) = s.reg (hi S k)) := by
  have hsSz : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
    change s.heap.keys.card ≤ _
    rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint]
    · have := hrep.owned_card_le; omega
    · rw [Finset.disjoint_left]; intro x hx1 hx2; exact hdis x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)
  obtain ⟨s0, hevR, hs0h, hs0_1, hs0keep⟩ := readOwner12_exec S .actual s hheap hrep.reg hline h0
  let s1 := s0.put (hi S 4) .nil
  have hev1 : (eraseEnter S).exec s = some s1 := by
    simp [eraseEnter, Script.exec, hevR, Atom.exec, Assignment.eval, s1]
  have step1 := ((eraseEnter S).sound (hi S 15) hev1).1
  have hcost1 : (eraseEnter S).cost ≤ 12 := by simp [eraseEnter, readOwner12, ops, Script.cost]
  have hs1h : s1.heap = owned ∪ frame := hs0h.trans hheap
  have hs1_1 : s1.reg (hi S 1) = Registry.Native.page c (db.links.actual.owner i) := by
    simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 4)), hs0_1, Registry.Native.Lane.get]
  have hs1_4 : s1.reg (hi S 4) = .nil := Function.update_self ..
  have hs1_0 : s1.reg (hi S 0) = .ptr (c.nodes.address (.line i)) := by
    simp only [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 4))]
    exact (hs0keep (hi S 0) (hi_ne (by decide)) (hi_ne (by decide)) (hi_ne (by decide))).trans h0
  have hs1_812 : ∀ k : Fin 16, 8 ≤ k.val ∧ k.val ≤ 12 → s1.reg (hi S k) = s.reg (hi S k) := by
    intro k ⟨hlo, hhi⟩
    simp only [s1, Store.put, Function.update_of_ne (hi_ne (show k ≠ 4 by intro eq; subst eq; omega))]
    exact hs0keep (hi S k) (hi_ne (by intro eq; subst eq; omega))
      (hi_ne (by intro eq; subst eq; omega)) (hi_ne (by intro eq; subst eq; omega))
  cases hown : db.links.actual.owner i with
  | none =>
    have hbr : (Comparison.equal (hi S 1) (hi S 4)).target s1 = some true := by
      simp [Comparison.target, hs1_1, hown, Registry.Native.page, Incidence.Native.ownerWord, hs1_4]
    have hwhole := Routine.seq_runs (hi S 15) step1 (Routine.branch_runs (Q := eraseLiveBody S) hbr (Routine.skip_runs s1))
    have hs1Sz : s1.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs0h
    refine ⟨s1, owned, m, _, hwhole.mono le_rfl (by omega), hs1h, hdis,
      by simpa [BucketMemory.erase, hown] using hrep, rfl, NonFleetKept.refl .., le_rfl,
      by simp [BucketMemory.erase, shadowDB, hown, polyRate]; omega, hs1_812⟩
  | some u =>
    have huLive : Incidence.Ref.head u ∈ c.nodes.live := hrep.reg.room .actual i u hown
    have hbrLive : (Comparison.equal (hi S 1) (hi S 4)).target s1 = some false := by
      simp [Comparison.target, hs1_1, hown, Registry.Native.page, Incidence.Native.ownerWord, hs1_4]
    have hs1_1u : s1.reg (hi S 1) = .ptr (c.nodes.address (.head u)) := by
      simpa [hown, Registry.Native.page, Incidence.Native.ownerWord] using hs1_1
    let s2 := (((s1.put (hi S 5) (.ptr (c.nodes.address (.line i)))).put
      (hi S 6) (.ptr (c.nodes.address (.head u)))).put
      (embReg S 0) (.ptr (c.nodes.address (.line i)))).put (embReg S 1) .nil
    have hev2 : (eraseUnlinkPrep S).exec s1 = some s2 := by
      simp [eraseUnlinkPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        Function.update_of_ne (hi_ne (by decide : (1 : Fin 16) ≠ 5)),
        Function.update_of_ne (hi_ne (by decide : (5 : Fin 16) ≠ 6)),
        hs1_0, hs1_1u, s2]
    have step2 := ((eraseUnlinkPrep S).sound (hi S 15) hev2).1
    have hcost2 : (eraseUnlinkPrep S).cost ≤ 8 := by simp [eraseUnlinkPrep, ops, Script.cost]
    have hs2_r0 : (RegisterMap.gather (embReg S) s2).reg 0 = .ptr (c.nodes.address (.line i)) := by
      simp [RegisterMap.gather, s2, Store.put]
    have hs2_r1 : (RegisterMap.gather (embReg S) s2).reg 1 = Registry.Native.page c none := by
      simp [RegisterMap.gather, s2, Store.put, Registry.Native.page, Incidence.Native.ownerWord]
    obtain ⟨tReg, owned1, runReg, htRegH, hdis1, hreg1, hkeys1, hkeep1, hUpper, _⟩ :=
      regEdit12_runs .actual (RegisterMap.gather (embReg S) s2) hs1h hdis hrep.reg hrep.regIn
        hrep.closed6 hline none (fun _ h => by cases h) hs2_r0 hs2_r1
    have runRegL := RegisterMap.runs (regEdit12 .actual) (embReg S) s2.reg runReg
    rw [RegisterMap.store_gather] at runRegL
    let s3 := RegisterMap.store (embReg S) s2.reg tReg
    have hs3h : s3.heap = owned1 ∪ frame := htRegH
    obtain ⟨hrep1, hnf1, hkept1⟩ := hrep.after_regEdit hline (fun _ h => by cases h) hreg1 hkeys1 hkeep1 hUpper
    have hs3hi : ∀ k : Fin 16, s3.reg (hi S k) = s2.reg (hi S k) := fun k =>
      RegisterMap.outside (embReg S) s2.reg tReg.reg (fun j => (hi_ne_embReg S k j).symm)
    have hs3_4 : s3.reg (hi S 4) = .nil := by
      rw [hs3hi 4]; simp [s2, Store.put,
        Function.update_of_ne (hi_ne_embReg S 4 1), Function.update_of_ne (hi_ne_embReg S 4 0),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 6)),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 5)), hs1_4]
    have hs3_5 : s3.reg (hi S 5) = .ptr (c.nodes.address (.line i)) := by
      rw [hs3hi 5]; simp [s2, Store.put,
        Function.update_of_ne (hi_ne_embReg S 5 1), Function.update_of_ne (hi_ne_embReg S 5 0),
        Function.update_of_ne (hi_ne (by decide : (5 : Fin 16) ≠ 6))]
    have hs3_6 : s3.reg (hi S 6) = .ptr (c.nodes.address (.head u)) := by
      rw [hs3hi 6]; simp [s2, Store.put,
        Function.update_of_ne (hi_ne_embReg S 6 1), Function.update_of_ne (hi_ne_embReg S 6 0)]
    have hs3_812 : ∀ k : Fin 16, 8 ≤ k.val ∧ k.val ≤ 12 → s3.reg (hi S k) = s.reg (hi S k) := by
      intro k ⟨hlo, hhi⟩
      rw [hs3hi k]; simp only [s2, Store.put,
        Function.update_of_ne (hi_ne_embReg S k 1), Function.update_of_ne (hi_ne_embReg S k 0),
        Function.update_of_ne (hi_ne (show k ≠ 6 by intro eq; subst eq; omega)),
        Function.update_of_ne (hi_ne (show k ≠ 5 by intro eq; subst eq; omega))]
      exact hs1_812 k ⟨hlo, hhi⟩
    have hcntOld : db.links.actual.count u = (db.heaps u).epoch.live := hrep.count_eq_live hval
    have hmemPt : point i ∈ BucketMemory.contents db u := (hval.2.2 (point i) u).mpr ⟨i, hown, rfl⟩
    have hposLive : 0 < (db.heaps u).epoch.live := (hval.2.1 u).2.1 ▸ Finset.card_pos.mpr ⟨point i, hmemPt⟩
    have hcntNew : (Registry.edit .actual db.links i none).ret.actual.count u = (db.heaps u).epoch.live - 1 := by
      have hed := Registry.edit_ok .actual db.links hval.1 i none
      have hpopOld := Registry.populations hval.1 u
      have hpopNew := Registry.populations hed.1 u
      have hoccNew : Registry.occupants (Registry.edit .actual db.links i none).ret.actual u =
          (Registry.occupants db.links.actual u).erase i := by
        obtain ⟨b1, rb1⟩ := hval.1.1
        obtain ⟨b2, rb2⟩ := hed.1.1
        ext j
        rw [Finset.mem_erase, (Registry.occupants_ok rb2 u).2, (Registry.occupants_ok rb1 u).2, hed.2.2.1]
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji]
      have hiInOcc : i ∈ Registry.occupants db.links.actual u := by
        obtain ⟨b1, rb1⟩ := hval.1.1; exact (Registry.occupants_ok rb1 u).2 i |>.mpr hown
      rw [← hpopNew.1, hoccNew, Finset.card_erase_of_mem hiInOcc, hpopOld.1, hcntOld]
    let r := page u
    obtain ⟨hrIn, ⟨hRow, hRd, h3⟩, hmU, hpU, hhU⟩ := hrep1.pages u huLive
    obtain ⟨_, _, ⟨rRow, rRd, r1, r2⟩, ⟨aRow, aRd, a4, _⟩⟩ := S.header_mem (hrep1.fleet.slots r hrIn)
    have hlkH : s3.heap.lookup (c.nodes.address (.head u)) = some hRow := by
      rw [hs3h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some hRd)), hRd]
    have hlkR : s3.heap.lookup r = some rRow := by
      rw [hs3h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd)), rRd]
    have hlkA : s3.heap.lookup (m r).header = some aRow := by
      have haO := hrep1.fleet.sub r hrIn (m r).header aRow aRd
      rw [hs3h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some haO)), haO]
    obtain ⟨hRow6, hRd6, hPorts⟩ := hrep1.reg.descriptors (.head u) huLive
    have hRow0 : hRow 0 = .ptr (c.link .actual (.head u)) := by
      rw [Barrier.projectN_lookup, hRd, Option.map_some] at hRd6
      obtain rfl := Option.some.inj hRd6
      exact hPorts .actual
    have hactLane := hrep1.reg.lanes .actual (.head u) huLive
    rw [Barrier.projectN_lookup] at hactLane
    obtain ⟨act12, ard12, haEq⟩ := Option.map_eq_some_iff.mp hactLane
    have hlkAct : s3.heap.lookup (c.link .actual (.head u)) = some act12 := by
      change s3.heap.lookup ((c.sites .actual).address (.head u)) = some act12
      rw [hs3h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some ard12)), ard12]
    have ha2 : act12 2 = .scalar (((db.heaps u).epoch.live - 1 : ℕ) : ℝ) := by
      have := congrFun haEq 2
      simpa [Barrier.projectRow, Incidence.Native.values, Incidence.Native.aux, Registry.Native.Lane.get, hcntNew] using this
    let hist := (db.heaps u).epoch.history
    let live' := (db.heaps u).epoch.live - 1
    let s4 := (((s3.put (hi S 7) (.ptr r)).put (hi S 13) (.scalar (hist : ℝ))).put
      (hi S 14) (.scalar ((live' : ℝ) + (live' : ℝ))))
    have hev4 : (eraseDensityCheck S).exec s3 = some s4 := by
      have hhU' : S.history (m r).state = hist := hhU
      have ha4 : aRow 4 = .scalar (hist : ℝ) := by simpa [hhU'] using a4
      let sa := s3.put (hi S 7) (.ptr r)
      let sb := sa.put (hi S 13) (.ptr (m r).header)
      let sc := sb.put (hi S 13) (.scalar (hist : ℝ))
      let sd := sc.put (hi S 14) (.ptr (c.link .actual (.head u)))
      let se := sd.put (hi S 14) (.scalar (live' : ℝ))
      let sf := se.put (hi S 14) (.scalar ((live' : ℝ) + (live' : ℝ)))
      have hs3_7a : (Atom.read (hi S 6) 3 (hi S 7) : Atom (R S) 12).exec s3 = some sa := by
        simp [Atom.exec, hs3_6, hlkH, h3, sa, r]
      have hs3_13a : (Atom.read (hi S 7) 1 (hi S 13) : Atom (R S) 12).exec sa = some sb := by
        simp [Atom.exec, sa, Store.put, hlkR, r1, sb]
      have hs3_13b : (Atom.read (hi S 13) 4 (hi S 13) : Atom (R S) 12).exec sb = some sc := by
        have h13 : sb.reg (hi S 13) = .ptr (m r).header := Function.update_self ..
        have hhb : sb.heap = s3.heap := rfl
        simp [Atom.exec, h13, hhb, hlkA, ha4, sc, Store.put]
      have hsc_6 : sc.reg (hi S 6) = .ptr (c.nodes.address (.head u)) := by
        simp [sc, sb, sa, Store.put, Function.update_of_ne (hi_ne (by decide : (6 : Fin 16) ≠ 13)),
          Function.update_of_ne (hi_ne (by decide : (6 : Fin 16) ≠ 7)), hs3_6]
      have hs3_14a : (Atom.read (hi S 6) 0 (hi S 14) : Atom (R S) 12).exec sc = some sd := by
        simp [Atom.exec, hsc_6, show sc.heap = s3.heap from rfl, hlkH, hRow0, sd]
      have hs3_14b : (Atom.read (hi S 14) 2 (hi S 14) : Atom (R S) 12).exec sd = some se := by
        have h14 : sd.reg (hi S 14) = .ptr (c.link .actual (.head u)) := Function.update_self ..
        have hhd : sd.heap = s3.heap := rfl
        simp [Atom.exec, h14, hhd, hlkAct, ha2, live', se, Store.put]
      have hs3_14c : (Atom.assignment (.arithmetic .add (hi S 14) (hi S 14) (hi S 14)) : Atom (R S) 12).exec se =
          some sf := by
        simp [Atom.exec, Assignment.eval, Arithmetic.eval, se, Store.put, sf]
      have hsfEq : sf = s4 := by
        cases s3 with | mk reg hp =>
        simp [sf, se, sd, sc, sb, sa, s4, Store.put]
      simp only [eraseDensityCheck, ops, Script.exec, hs3_7a, Option.bind_some, hs3_13a, hs3_13b,
        hs3_14a, hs3_14b, hs3_14c, hsfEq]
    have step4 := ((eraseDensityCheck S).sound (hi S 15) hev4).1
    have hcost4 : (eraseDensityCheck S).cost ≤ 12 := by simp [eraseDensityCheck, ops, Script.cost]
    have hs4h : s4.heap = owned1 ∪ frame := hs3h
    have hs4_4 : s4.reg (hi S 4) = .nil := by
      simp [s4, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14)),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 13)),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 7)), hs3_4]
    have hs4_5 : s4.reg (hi S 5) = .ptr (c.nodes.address (.line i)) := by
      simp [s4, Store.put, Function.update_of_ne (hi_ne (by decide : (5 : Fin 16) ≠ 14)),
        Function.update_of_ne (hi_ne (by decide : (5 : Fin 16) ≠ 13)),
        Function.update_of_ne (hi_ne (by decide : (5 : Fin 16) ≠ 7)), hs3_5]
    have hs4_6 : s4.reg (hi S 6) = .ptr (c.nodes.address (.head u)) := by
      simp [s4, Store.put, Function.update_of_ne (hi_ne (by decide : (6 : Fin 16) ≠ 14)),
        Function.update_of_ne (hi_ne (by decide : (6 : Fin 16) ≠ 13)),
        Function.update_of_ne (hi_ne (by decide : (6 : Fin 16) ≠ 7)), hs3_6]
    have hs4_7 : s4.reg (hi S 7) = .ptr r := by
      simp [s4, Store.put, Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 14)),
        Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 13))]
    have hs4_13 : s4.reg (hi S 13) = .scalar (hist : ℝ) := by
      simp [s4, Store.put, Function.update_of_ne (hi_ne (by decide : (13 : Fin 16) ≠ 14))]
    have hs4_14 : s4.reg (hi S 14) = .scalar ((live' : ℝ) + (live' : ℝ)) := Function.update_self ..
    have hs4_812 : ∀ k : Fin 16, 8 ≤ k.val ∧ k.val ≤ 12 → s4.reg (hi S k) = s.reg (hi S k) := by
      intro k ⟨hlo, hhi⟩
      simp only [s4, Store.put,
        Function.update_of_ne (hi_ne (show k ≠ 14 by intro eq; subst eq; omega)),
        Function.update_of_ne (hi_ne (show k ≠ 13 by intro eq; subst eq; omega)),
        Function.update_of_ne (hi_ne (show k ≠ 7 by intro eq; subst eq; omega))]
      exact hs3_812 k ⟨hlo, hhi⟩
    have hs1Sz : s1.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) hs0h
    have hs3Sz : s3.size = s.size := by
      change s3.heap.keys.card = s.heap.keys.card
      rw [hs3h, hheap, Finmap.keys_union, Finmap.keys_union, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint, hkeys1]
      · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdis a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
      · rw [Finset.disjoint_left]; intro a h1a h2a; exact hdis1 a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp h2a)
    obtain ⟨hwfE, hcontE, _⟩ := Columns.Dictionary.erase_correct (db.heaps u).members (hval.2.1 u).1 (point i)
    change (Columns.Tree.erase (compare (toLex (point i))) (db.heaps u).members).1.WF compare at hwfE
    change Columns.Dictionary.contents (Columns.Tree.erase (compare (toLex (point i))) (db.heaps u).members).1 =
      (BucketMemory.contents db u).erase (point i) at hcontE
    by_cases hdue : (db.heaps u).epoch.rebuildDue
    · as_aux_lemma =>
        have hnotLt : ¬ ((hist : ℝ) < (live' : ℝ) + (live' : ℝ)) := by
          have hle : 2 * live' ≤ hist := hdue
          have : ¬ hist < live' + live' := by omega
          exact_mod_cast this
        have hbrDue : (Comparison.less (hi S 13) (hi S 14)).target s4 = some false := by
          simp only [Comparison.target, hs4_13, hs4_14, decide_eq_false hnotLt]; rfl
        let s5 := s4.put (embReg S 0) (s4.reg (hi S 6))
        have step5 := ((eraseEnumPrep S).sound (hi S 15) (s := s4) (t := s5) rfl).1
        have hcost5 : (eraseEnumPrep S).cost ≤ 2 := by simp [eraseEnumPrep, assign, Script.cost]
        obtain ⟨book1, hrepB1, hscopeB1⟩ := hrep1.reg.books .actual
        obtain ⟨tEnum, pktRows, xs, runEnum, htEnumH, hpktDisO1, hpktDisF, hpktKeys, hxsNd,
            horder, htEnum4, _, _, hlistAt⟩ :=
          regEnum12_runs .actual (RegisterMap.gather (embReg S) s5) hs4h hdis1 hrep1.reg hrep1.regIn
            hrep1.closed6 hrepB1 hscopeB1 hrep1.lines huLive (by simp [RegisterMap.gather, s5, Store.put, hs4_6])
        have runEnumL := RegisterMap.runs (regEnum12 .actual) (embReg S) s5.reg runEnum
        rw [RegisterMap.store_gather] at runEnumL
        let s6 := RegisterMap.store (embReg S) s5.reg tEnum
        have hs6hi : ∀ k : Fin 16, s6.reg (hi S k) = s4.reg (hi S k) := fun k => by
          have h1' : s6.reg (hi S k) = s5.reg (hi S k) :=
            RegisterMap.outside (embReg S) s5.reg tEnum.reg (fun j => (hi_ne_embReg S k j).symm)
          rw [h1']; simp [s5, Store.put, Function.update_of_ne (hi_ne_embReg S k 0)]
        have hs6_e4 : s6.reg (embReg S 4) = Arena.front (xs.map Registry.Native.Entry.address) .nil := by
          change RegisterMap.words (embReg S) s5.reg tEnum.reg (embReg S 4) = _
          rw [RegisterMap.inside]; exact htEnum4
        let s7 := s6.put (embSort S 0) (s6.reg (embReg S 4))
        have step7 := ((eraseSortPrep S).sound (hi S 15) (s := s6) (t := s7) rfl).1
        have hcost7 : (eraseSortPrep S).cost ≤ 2 := by simp [eraseSortPrep, assign, Script.cost]
        let descFn : ℕ → ℕ := fun a => match xs.find? (fun x => x.address = a) with
          | some x => c.nodes.address x.site | none => 0
        let ptFn : ℕ → Point := fun a => match xs.find? (fun x => x.address = a) with
          | some x => (match x.site with | .line idx => point idx | .head _ => (0, 0))
          | none => (0, 0)
        have hfindXs : ∀ x ∈ xs, xs.find? (fun y => y.address = x.address) = some x := by
          intro x hx
          clear * - hx hxsNd
          induction xs with
          | nil => cases hx
          | cons y ys ih =>
            obtain ⟨hyNot, hnd'⟩ := List.nodup_cons.mp hxsNd
            rcases List.mem_cons.mp hx with rfl | hm
            · simp
            · have hne : y.address ≠ x.address := fun eq => hyNot (eq ▸ List.mem_map_of_mem hm)
              simp [hne, ih hnd' hm]
        have hxsLive : ∀ x ∈ xs, ∃ idx, x.site = .line idx ∧ idx ∈ book1 u ∧ Incidence.Ref.line idx ∈ c.nodes.live := by
          intro x hx
          have hm : x.site ∈ (book1 u).map Incidence.Ref.line := horder ▸ List.mem_map_of_mem hx
          obtain ⟨idx, hidx, hsite⟩ := List.mem_map.mp hm
          exact ⟨idx, hsite.symm, hidx, (hscopeB1 u idx hidx).2⟩
        have hdescNotIn : ∀ a ∈ xs.map Registry.Native.Entry.address, descFn a ∉ xs.map Registry.Native.Entry.address := by
          intro a ha hbad
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
          obtain ⟨idx, hsite, _, hidxL⟩ := hxsLive x hx
          have hdEq : descFn x.address = c.nodes.address (.line idx) := by simp [descFn, hfindXs x hx, hsite]
          rw [hdEq] at hbad
          have hinP : c.nodes.address (.line idx) ∈ pktRows := Finmap.mem_keys.mp (hpktKeys ▸ List.mem_toFinset.mpr hbad)
          have hinO : c.nodes.address (.line idx) ∈ owned1 := Finmap.mem_keys.mp (hrep1.regIn none (.line idx) hidxL)
          exact hpktDisO1 _ hinP hinO
        obtain ⟨tSort, xs', runSort, hmodSort, hpermSort, hpwSort, hlistSort⟩ :=
          mergeSort12_runs (RegisterMap.gather (embSort S) s7) (xs.map Registry.Native.Entry.address)
            hxsNd hdescNotIn (by
              have h0s : (RegisterMap.gather (embSort S) s7).reg 0 = Arena.front (xs.map Registry.Native.Entry.address) .nil := by
                simp [RegisterMap.gather, s7, Store.put, hs6_e4]
              rw [h0s]
              change ListAt tEnum.heap descFn ptFn (Arena.front (xs.map Registry.Native.Entry.address) .nil) _
              rw [← htEnum4]; exact hlistAt)
        have runSortL := RegisterMap.runs mergeSort12 (embSort S) s7.reg runSort
        rw [RegisterMap.store_gather] at runSortL
        let s8 := RegisterMap.store (embSort S) s7.reg tSort
        have hs8hi : ∀ k : Fin 16, s8.reg (hi S k) = s4.reg (hi S k) := fun k => by
          have h1' : s8.reg (hi S k) = s7.reg (hi S k) :=
            RegisterMap.outside (embSort S) s7.reg tSort.reg (fun j => (hi_ne_embSort S k j).symm)
          rw [h1']; simp [s7, Store.put, Function.update_of_ne (hi_ne_embSort S k 0), hs6hi k]
        let pktRowsS : Rows 12 := Arena.clearedRows tSort.heap (owned1 ∪ frame).keys.toList
        have hkeysSort : tSort.heap.keys = pktRows.keys ∪ (owned1 ∪ frame).keys := by
          rw [hmodSort.1]; change tEnum.heap.keys = _; rw [htEnumH, Finmap.keys_union]
        have hpktSKeys : pktRowsS.keys = xs'.toFinset := by
          rw [Arena.clearedRows_keys, hkeysSort]
          ext a; simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset, Finset.mem_toList]
          constructor
          · rintro ⟨hp | hof, hnof⟩
            · exact hpermSort.mem_iff.mpr (List.mem_toFinset.mp (hpktKeys ▸ hp))
            · exact (hnof hof).elim
          · intro ha
            have hp : a ∈ pktRows.keys := hpktKeys ▸ List.mem_toFinset.mpr (hpermSort.mem_iff.mp ha)
            refine ⟨.inl hp, fun hof => ?_⟩
            rw [Finmap.keys_union, Finset.mem_union] at hof
            rcases hof with ho | hf
            · exact hpktDisO1 a (Finmap.mem_keys.mp hp) (Finmap.mem_keys.mp ho)
            · exact hpktDisF a (Finmap.mem_keys.mp hp) (Finmap.mem_keys.mp hf)
        have hpktSDisO1 : pktRowsS.Disjoint owned1 := fun a h1a h2a => by
          have hp : a ∈ pktRows := Finmap.mem_keys.mp (hpktKeys ▸ List.mem_toFinset.mpr
            (hpermSort.mem_iff.mp (List.mem_toFinset.mp (hpktSKeys ▸ Finmap.mem_keys.mpr h1a))))
          exact hpktDisO1 a hp h2a
        have hpktSDisF : pktRowsS.Disjoint frame := fun a h1a h2a => by
          have hp : a ∈ pktRows := Finmap.mem_keys.mp (hpktKeys ▸ List.mem_toFinset.mpr
            (hpermSort.mem_iff.mp (List.mem_toFinset.mp (hpktSKeys ▸ Finmap.mem_keys.mpr h1a))))
          exact hpktDisF a hp h2a
        have hs8h : s8.heap = pktRowsS ∪ (owned1 ∪ frame) := by
          change tSort.heap = _
          apply Finmap.ext_lookup
          intro a
          by_cases hp : a ∈ pktRowsS
          · have hnoOF : a ∉ (owned1 ∪ frame).keys := by
              intro hof; rw [Finmap.keys_union, Finset.mem_union] at hof
              rcases hof with ho | hf
              · exact hpktSDisO1 a hp (Finmap.mem_keys.mp ho)
              · exact hpktSDisF a hp (Finmap.mem_keys.mp hf)
            rw [Finmap.lookup_union_left hp, Arena.clearedRows_lookup]
            simp [hnoOF]
          · have hnoPkt : a ∉ (xs.map Registry.Native.Entry.address).toFinset := by
              intro hm; apply hp; rw [← Finmap.mem_keys, hpktSKeys, List.mem_toFinset]
              exact hpermSort.mem_iff.mpr (List.mem_toFinset.mp hm)
            rw [Finmap.lookup_union_right hp, hmodSort.2.1 a hnoPkt]
            change tEnum.heap.lookup a = _
            rw [htEnumH, Finmap.lookup_union_right (fun hm => hnoPkt (hpktKeys ▸ Finmap.mem_keys.mpr hm))]
        have hsch : SortedChain pktRowsS descFn (tSort.reg 0) xs' :=
          sortedChain_of_listAt (fun a ha => Finmap.mem_keys.mp (hpktSKeys ▸ List.mem_toFinset.mpr ha))
            (hs8h ▸ hlistSort)
        let s9 := (s8.put (hi S 2) (tSort.reg 0)).put (embS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)
        have hs8_s0 : s8.reg (embSort S 0) = tSort.reg 0 := by
          change RegisterMap.words (embSort S) s7.reg tSort.reg (embSort S 0) = _
          rw [RegisterMap.inside]
        have hev9 : (eraseClearPrep S).exec s8 = some s9 := by
          simp [eraseClearPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
            Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 2)),
            hs8_s0, hs8hi 7, hs4_7, s9]
        have step9 := ((eraseClearPrep S).sound (hi S 15) hev9).1
        have hcost9 : (eraseClearPrep S).cost ≤ 4 := by simp [eraseClearPrep, ops, Script.cost]
        let rest := dropKeys owned1 (m r).owned.keys
        obtain ⟨hsplit1, hdisMR1, hrestDisF, _⟩ := slot_split hrep1.fleet hrIn hdis1
        have hslotDisR : (m r).owned.Disjoint rest := (split_union (hrep1.fleet.sub r hrIn)).2
        have hslotDisF : (m r).owned.Disjoint frame := fun a h1a h2a => hdisMR1 a h1a (Finmap.mem_union.mpr (.inr h2a))
        have hpktSDisSlot : pktRowsS.Disjoint (m r).owned := fun a h1a h2a => by
          obtain ⟨row, rd⟩ := Finmap.mem_iff.mp h2a
          exact hpktSDisO1 a h1a (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some (hrep1.fleet.sub r hrIn a row rd)))
        have hpktSDisRest : pktRowsS.Disjoint rest := fun a h1a h2a => by
          have hk : a ∈ rest.keys := Finmap.mem_keys.mpr h2a
          rw [dropKeys_keys, Finset.mem_sdiff] at hk
          exact hpktSDisO1 a h1a (Finmap.mem_keys.mp hk.1)
        have hdisMR_PRF : (m r).owned.Disjoint (pktRowsS ∪ (rest ∪ frame)) := fun a h1a h2a => by
          rw [Finmap.mem_union, Finmap.mem_union] at h2a
          rcases h2a with hp | hr' | hf
          · exact hpktSDisSlot a hp h1a
          · exact hslotDisR a h1a hr'
          · exact hslotDisF a h1a hf
        have hs9h_slot : (RegisterMap.gather (embS S) s9).heap = (m r).owned ∪ (pktRowsS ∪ (rest ∪ frame)) := by
          change s8.heap = _
          rw [hs8h, hsplit1]
          apply Finmap.ext_lookup
          intro a
          by_cases hp : a ∈ pktRowsS
          · have hno : a ∉ (m r).owned := fun h => hpktSDisSlot a hp h
            rw [Finmap.lookup_union_left hp, Finmap.lookup_union_right hno, Finmap.lookup_union_left hp]
          · by_cases hs : a ∈ (m r).owned
            · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_left hs, Finmap.lookup_union_left hs]
            · rw [Finmap.lookup_union_right hp, Finmap.lookup_union_right hs, Finmap.lookup_union_right hs,
                Finmap.lookup_union_right hp]
        have hat9 : S.At (RegisterMap.gather (embS S) s9).heap r (m r).header (m r).state (m r).owned := by
          have hrNotP : r ∉ pktRowsS := fun h => hpktSDisO1 r h (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd))
          have hrLk9 : s8.heap.lookup r = some rRow := by
            rw [hs8h, Finmap.lookup_union_right hrNotP,
              Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd)), rRd]
          exact S.at_congr (hrep1.fleet.slots r hrIn) ⟨rRow, hrLk9, r1, r2⟩
            (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
        obtain ⟨tClr, ownedClr, wClr, runClr, htClrH, hdisClr, hatClr, hpresClr, hwClr⟩ :=
          S.clear_runs (RegisterMap.gather (embS S) s9) (m r).owned (pktRowsS ∪ (rest ∪ frame))
            r (m r).header (m r).state hs9h_slot hdisMR_PRF hat9 (by simp [RegisterMap.gather, s9, Store.put])
        have runClrL := RegisterMap.runs S.clear (embS S) s9.reg runClr
        rw [RegisterMap.store_gather] at runClrL
        let s10 := RegisterMap.store (embS S) s9.reg tClr
        have hpktSDisClr : pktRowsS.Disjoint ownedClr := fun a h1a h2a => hdisClr a h2a (Finmap.mem_union.mpr (.inl h1a))
        have hclrDisR : ownedClr.Disjoint rest := fun a h1a h2a => hdisClr a h1a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h2a))))
        have hclrDisF : ownedClr.Disjoint frame := fun a h1a h2a => hdisClr a h1a (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2a))))
        have hrNotClr : r ∉ ownedClr := fun h => hclrDisR r h (by
          rw [← Finmap.mem_keys, dropKeys_keys, Finset.mem_sdiff]
          exact ⟨Finmap.mem_of_lookup_eq_some rRd, hrep1.fleet.noDir r hrIn r hrIn⟩)
        have hrRdRest : rest.lookup r = some rRow := by
          rw [dropKeys_lookup, ite_eq_right (hrep1.fleet.noDir r hrIn r hrIn), rRd]
        have hatClrRest : S.At (ownedClr ∪ rest) r (m r).header S.emptyState ownedClr :=
          S.at_congr hatClr ⟨rRow, by rw [Finmap.lookup_union_right hrNotClr, hrRdRest], r1, r2⟩
            (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
        have hs10hi : ∀ k : Fin 16, s10.reg (hi S k) = s9.reg (hi S k) := fun k =>
          RegisterMap.outside (embS S) s9.reg tClr.reg (fun j => (hi_ne_embS S k j).symm)
        have hs10_2 : s10.reg (hi S 2) = tSort.reg 0 := by
          rw [hs10hi 2]; simp [s9, Store.put, Function.update_of_ne (hi_ne_embS S 2 ⟨0, by have := S.hregs; omega⟩)]
        have hs10_4 : s10.reg (hi S 4) = .nil := by
          rw [hs10hi 4]; simp [s9, Store.put, Function.update_of_ne (hi_ne_embS S 4 ⟨0, by have := S.hregs; omega⟩),
            Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 2)), hs8hi 4, hs4_4]
        have hs10_7 : s10.reg (hi S 7) = .ptr r := by
          rw [hs10hi 7]; simp [s9, Store.put, Function.update_of_ne (hi_ne_embS S 7 ⟨0, by have := S.hregs; omega⟩),
            Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 2)), hs8hi 7, hs4_7]
        let s11 := s10.put (hi S 14) (if tSort.reg 0 = .nil then .scalar 1 else .nil)
        have hev11 : (loadInit S).exec s10 = some s11 := by
          simpa [loadInit, hs10_2, s11] using setNeNilR_exec S s10 (hi S 2) (hi S 4) (hi S 14) hs10_4
        have step11 := ((loadInit S).sound (hi S 15) hev11).1
        have hcost11 : (loadInit S).cost ≤ 4 := by simp [loadInit, setNeNilR, assign, Script.cost]
        have hs11h : s11.heap = pktRowsS ∪ (ownedClr ∪ (rest ∪ frame)) := by
          change tClr.heap = _
          rw [htClrH]
          apply Finmap.ext_lookup
          intro a
          by_cases hp : a ∈ pktRowsS
          · have hno : a ∉ ownedClr := fun h => hpktSDisClr a hp h
            rw [Finmap.lookup_union_right hno, Finmap.lookup_union_left hp, Finmap.lookup_union_left hp]
          · by_cases hc : a ∈ ownedClr
            · rw [Finmap.lookup_union_left hc, Finmap.lookup_union_right hp, Finmap.lookup_union_left hc]
            · rw [Finmap.lookup_union_right hc, Finmap.lookup_union_right hp, Finmap.lookup_union_right hp,
                Finmap.lookup_union_right hc]
        have hxs'Nd : xs'.Nodup := hpermSort.nodup_iff.mpr hxsNd
        have hxs'Desc : ∀ a ∈ xs', ∃ dRow, rest.lookup (descFn a) = some dRow ∧
            dRow 4 = .scalar (ptFn a).1 ∧ dRow 5 = .scalar (ptFn a).2 := by
          intro a ha
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hpermSort.mem_iff.mp ha)
          obtain ⟨idx, hsite, _, hidxL⟩ := hxsLive x hx
          obtain ⟨lRow, lRd, l4, l5⟩ := hrep1.lines idx hidxL
          have hnotMR : c.nodes.address (.line idx) ∉ (m r).owned.keys := fun hm =>
            hrep1.disjRegFleet none (.line idx) hidxL (Finset.mem_biUnion.mpr ⟨r, hrIn, hm⟩)
          refine ⟨lRow, ?_, ?_, ?_⟩
          · have hd : descFn x.address = c.nodes.address (.line idx) := by simp [descFn, hfindXs x hx, hsite]
            rw [hd, dropKeys_lookup, ite_eq_right hnotMR]
            exact lRd
          · simpa [ptFn, hfindXs x hx, hsite] using l4
          · simpa [ptFn, hfindXs x hx, hsite] using l5
        have hxs'PtNd : (xs'.map ptFn).Nodup := by
          have hpermPt : (xs'.map ptFn).Perm ((xs.map Registry.Native.Entry.address).map ptFn) := hpermSort.map ptFn
          rw [hpermPt.nodup_iff, List.map_map]
          have hmapEq : (xs.map (ptFn ∘ Registry.Native.Entry.address)) = (book1 u).map point := by
            have h1 : xs.map (ptFn ∘ Registry.Native.Entry.address) =
                xs.map (fun x => match x.site with | .line idx => point idx | .head _ => (0, 0)) := by
              apply List.map_congr_left
              intro x hx; simp [ptFn, hfindXs x hx]
            rw [h1]
            have h2 : (xs.map Registry.Native.Entry.site).map (fun s => match s with | .line idx => point idx | .head _ => (0, 0)) =
                xs.map (fun x => match x.site with | .line idx => point idx | .head _ => (0, 0)) := by
              rw [List.map_map]; rfl
            rw [← h2, horder, List.map_map]; rfl
          rw [hmapEq]
          refine (hrepB1.unique u).map_on ?_
          intro j1 hj1 j2 hj2 heq
          exact hrep1.pointInj j1 j2 (hscopeB1 u j1 hj1).2 (hscopeB1 u j2 hj2).2 heq
        have hxs'Fin : (xs'.map ptFn).toFinset =
            Columns.Dictionary.contents (Columns.Tree.erase (compare (toLex (point i))) (db.heaps u).members).1 := by
          rw [hcontE]
          ext q
          simp only [List.mem_toFinset, List.mem_map, Finset.mem_erase]
          constructor
          · rintro ⟨a, ha, rfl⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (hpermSort.mem_iff.mp ha)
            obtain ⟨idx, hsite, hidxB1, hidxL⟩ := hxsLive x hx
            have hptEq : ptFn x.address = point idx := by simp [ptFn, hfindXs x hx, hsite]
            rw [hptEq]
            have hown1 : (Registry.edit .actual db.links i none).ret.actual.owner idx = some u :=
              (hrepB1.owns idx u).mpr hidxB1
            have hed := Registry.edit_ok .actual db.links hval.1 i none
            rw [hed.2.2.1] at hown1
            have hneIdx : idx ≠ i := by intro eq; subst eq; simp at hown1
            rw [Function.update_of_ne hneIdx] at hown1
            refine ⟨fun eq => hneIdx (hrep.pointInj idx i hidxL hline eq), (hval.2.2 (point idx) u).mpr ⟨idx, hown1, rfl⟩⟩
          · rintro ⟨hne, hmem⟩
            obtain ⟨idx, hidxOwn, rfl⟩ := (hval.2.2 q u).mp hmem
            have hneIdx : idx ≠ i := fun eq => hne (congrArg point eq)
            have hown1 : (Registry.edit .actual db.links i none).ret.actual.owner idx = some u := by
              have hed := Registry.edit_ok .actual db.links hval.1 i none
              rw [hed.2.2.1, Function.update_of_ne hneIdx]; exact hidxOwn
            have hidxB1 : idx ∈ book1 u := (hrepB1.owns idx u).mp hown1
            have hmemS : Incidence.Ref.line idx ∈ xs.map Registry.Native.Entry.site :=
              horder.symm ▸ List.mem_map_of_mem hidxB1
            obtain ⟨x, hx, hsite⟩ := List.mem_map.mp hmemS
            refine ⟨x.address, hpermSort.mem_iff.mpr (List.mem_map_of_mem hx), ?_⟩
            simp [ptFn, hfindXs x hx, hsite]
        have hcollectEq : xs'.map ptFn =
            (SecondaryStore.collect (Columns.Tree.erase (compare (toLex (point i))) (db.heaps u).members).1 []).ret :=
          sorted_eq_collect _ hwfE (xs'.map ptFn) hxs'PtNd hxs'Fin hpwSort
        have hs11_2 : s11.reg (hi S 2) = tSort.reg 0 := by
          simp [s11, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 14)), hs10_2]
        have hs11_4 : s11.reg (hi S 4) = .nil := by
          simp [s11, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14)), hs10_4]
        have hs11_7 : s11.reg (hi S 7) = .ptr r := by
          simp [s11, Store.put, Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 14)), hs10_7]
        have hs11_14 : s11.reg (hi S 14) = (if s11.reg (hi S 2) = .nil then .scalar 1 else .nil) := by
          rw [hs11_2]; exact Function.update_self ..
        obtain ⟨t, ownedS', st', wLoad, runLoad, hthLoad, hdisRest', hdisF', hatRest', hpresLoad,
            hmodLoad, hptsLoad, hhistLoad, hwLoad, htkeep⟩ :=
          safe_loadLoop_runs S s11 descFn ptFn xs' hs11h hpktSDisClr hpktSDisRest hpktSDisF hclrDisR hclrDisF
            hrestDisF hpktSKeys hxs'Nd hatClrRest hxs'Desc hxs'PtNd
            (by intro a _; simp [S.empty_spec.2.1]) (hs11_2.symm ▸ hsch) hs11_4 hs11_7 hs11_14
        have hpresAll : ∀ oldA newA, (m r).owned.lookup (m r).header = some oldA →
            ownedS'.lookup (m r).header = some newA →
            newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11 := by
          intro oldA newA r1 r2
          obtain ⟨_, _, _, ⟨midA, midRd, _, _⟩⟩ := S.header_mem hatClrRest
          have p1 := hpresClr oldA midA r1 midRd
          have p2 := hpresLoad midA newA midRd r2
          exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.1.trans p1.2.2.1, p2.2.2.2.trans p1.2.2.2⟩
        have hxs'Len : xs'.length = live' := by
          rw [hpermSort.length_eq, List.length_map]
          have h1' := congrArg List.length horder
          simp only [List.length_map] at h1'
          have hbSz : (book1 u).length = (Registry.edit .actual db.links i none).ret.actual.count u := (hrepB1.size u).symm
          rw [h1', hbSz, hcntNew]
        have hmodFinal : S.model st' = (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.heap := by
          simp only [SecondaryStore.erase, hdue, ↓reduceIte]
          rw [hmodLoad, S.empty_spec.1, hcollectEq]
        have hptsFinal : S.points st' =
            Columns.Dictionary.contents (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.members := by
          simp only [SecondaryStore.erase, hdue, ↓reduceIte]
          rw [hptsLoad, S.empty_spec.2.1, Finset.empty_union, hxs'Fin]
        have hhistFinal : S.history st' = (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.epoch.history := by
          simp only [SecondaryStore.erase, hdue, ↓reduceIte, Rebuild.Epoch.delete]
          rw [hhistLoad, S.empty_spec.2.2.1, Nat.zero_add, hxs'Len]; rfl
        obtain ⟨hrep', hcred', hnf', hkept'⟩ := hrep1.after_slot huLive hdisRest' hatRest' hpresAll hmodFinal hptsFinal hhistFinal
        let owned' := ownedS' ∪ rest
        let m' := Function.update m r ⟨(m r).header, st', ownedS'⟩
        have hdisOF' : owned'.Disjoint frame := fun a h1a h2a => by
          rw [Finmap.mem_union] at h1a
          rcases h1a with hs' | hr'
          · exact hdisF' a hs' h2a
          · exact hrestDisF a hr' h2a
        have hcapLe : fleetCap resSet m' ≤ fleetCap resSet m := by
          have h1' := fleetCap_update (m := m) hrIn ⟨(m r).header, st', ownedS'⟩
          have hhU' : S.history (m r).state = hist := hhU
          have hleH : S.history st' ≤ S.history (m r).state := by
            rw [hhistLoad, S.empty_spec.2.2.1, Nat.zero_add, hxs'Len, hhU']
            have : 2 * live' ≤ hist := hdue; omega
          have hmul : S.spaceC * (1 + S.history st') ≤ S.spaceC * (1 + S.history (m r).state) :=
            Nat.mul_le_mul_left _ (by omega)
          dsimp only [m', r] at h1' hmul ⊢; omega
        have hxsLen : xs.length = live' := by
          have h1' := congrArg List.length horder
          simp only [List.length_map] at h1'
          have hbSz : (book1 u).length = (Registry.edit .actual db.links i none).ret.actual.count u := (hrepB1.size u).symm
          rw [h1', hbSz, hcntNew]
        have hpktCard : pktRows.keys.card = live' := by
          rw [hpktKeys, List.toFinset_card_of_nodup hxsNd, List.length_map, hxsLen]
        have hs6Sz : s6.size = s.size + live' := by
          change tEnum.heap.keys.card = s.heap.keys.card + live'
          rw [htEnumH, ← hs4h, Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard, Nat.add_comm]
          · exact congrArg (· + live') hs3Sz
          · rw [Finset.disjoint_left]; intro a h1a h2a
            rw [hs4h, Finmap.keys_union, Finset.mem_union] at h2a
            rcases h2a with ho | hf
            · exact hpktDisO1 a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp ho)
            · exact hpktDisF a (Finmap.mem_keys.mp h1a) (Finmap.mem_keys.mp hf)
        have hs8Sz : s8.size = s6.size := hmodSort.size_eq
        have hrfCard : (rest ∪ frame).keys.card + S.spaceC * (1 + S.history S.emptyState + xs'.length) ≤
            frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
          have hpk := slot_peak_le hrep1.toBucketRep hrIn hdis1 ⟨(m r).header, st', ownedS'⟩
          rw [hhistLoad, S.empty_spec.2.2.1, Nat.zero_add, hnf1] at hpk
          have hleCap : fleetCap resSet (Function.update m (page u) ⟨(m r).header, st', ownedS'⟩) ≤ fleetCap resSet m := hcapLe
          rw [S.empty_spec.2.2.1, Nat.add_zero]
          dsimp only [rest, r] at hpk hleCap ⊢; omega
        let loadC := SecondaryStore.load (costHeap D) (costHeap D).empty (xs'.map ptFn)
        have hloadC_ge := load_costHeap_ge D (xs'.map ptFn)
        have hloadC_eq : loadC.time =
            (SecondaryStore.load (costHeap D) (S.points S.emptyState, S.history S.emptyState) (xs'.map ptFn)).time := by
          simp [loadC, costHeap, S.empty_spec.2.1, S.empty_spec.2.2.1]
        have hzC_ge : loadC.time + (1 + hist) + 5 ≤
            (BucketMemory.erase (costHeap D) point (shadowDB db) i).time := by
          simp only [BucketMemory.erase, shadowDB, shadowStore, hown, SecondaryStore.erase, hdue, ↓reduceIte]
          have hsp : (costHeap D).space (Columns.Dictionary.contents (db.heaps u).members, (db.heaps u).epoch.history) =
              1 + hist := rfl
          have hld : (SecondaryStore.load (costHeap D) (costHeap D).empty
              (SecondaryStore.collect (Columns.Tree.erase (compare (toLex (point i))) (db.heaps u).members).1 []).ret).time =
              loadC.time := by rw [← hcollectEq]
          rw [hsp, hld]; omega
        have hsortBnd : 210 * (xs.length + 1) * logBudget xs.length + 25 ≤ 870 * loadC.time := by
          have h1' : xs'.length = xs.length := by rw [hxs'Len, hxsLen]
          have hlenEq : (xs'.map ptFn).length = xs.length := by rw [List.length_map, h1']
          have hge1 : xs.length + 1 ≤ loadC.time := by simpa [hlenEq] using hloadC_ge.1
          have hge2 : xs.length * logBudget xs.length ≤ 2 * loadC.time := by simpa [hlenEq] using hloadC_ge.2
          have hlog1 : logBudget xs.length ≤ 2 * loadC.time := by
            cases hxz : xs.length with
            | zero =>
              have : logBudget 0 = 1 := by decide
              omega
            | succ n =>
              have hle1 : logBudget (n + 1) ≤ (n + 1) * logBudget (n + 1) := Nat.le_mul_of_pos_left _ (by omega)
              rw [hxz] at hge2; omega
          have hprod : (xs.length + 1) * logBudget xs.length ≤ 4 * loadC.time := by
            rw [Nat.add_one_mul]; omega
          have h1le : 1 ≤ loadC.time := by omega
          nlinarith only [hprod, h1le]
        have hslotCard : (m r).owned.keys.card ≤ S.spaceC * (1 + hist) := by
          have hhU' : S.history (m r).state = hist := hhU
          rw [← hhU']; exact S.live_space (hrep.fleet.slots r hrIn)
        have hwClrBnd : wClr ≤ S.clearC * (S.spaceC + 1) * (1 + hist) := by
          have hpos : 1 ≤ 1 + hist := by omega
          have h1' : 1 + (m r).owned.keys.card ≤ (S.spaceC + 1) * (1 + hist) := by nlinarith only [hslotCard, hpos]
          calc wClr ≤ S.clearC * (1 + (m r).owned.keys.card) := hwClr
            _ ≤ S.clearC * ((S.spaceC + 1) * (1 + hist)) := Nat.mul_le_mul_left _ h1'
            _ = S.clearC * (S.spaceC + 1) * (1 + hist) := by ring
        have hrebRun := Routine.seq_runs (hi S 15) step5
          (Routine.seq_runs (hi S 15) runEnumL
            (Routine.seq_runs (hi S 15) step7
              (Routine.seq_runs (hi S 15) runSortL
                (Routine.seq_runs (hi S 15) step9
                  (Routine.seq_runs (hi S 15) runClrL
                    (Routine.seq_runs (hi S 15) step11 runLoad))))))
        have hliveRun := Routine.seq_runs (hi S 15) step2
          (Routine.seq_runs (hi S 15) runRegL
            (Routine.seq_runs (hi S 15) step4 (Routine.branch_runs (P := eraseDirect S) hbrDue hrebRun)))
        have hwhole := Routine.seq_runs (hi S 15) step1 (Routine.branch_runs (P := Routine.skip (R S) 12) hbrLive hliveRun)
        have hpeakA :
            max s.size (max s1.size (max s1.size (max ((RegisterMap.gather (embReg S) s2).size + 1)
              (max s3.size (max s4.size (max s4.size (max ((RegisterMap.gather (embReg S) s5).size + (book1 u).length + 1)
                (max s6.size (max (RegisterMap.gather (embSort S) s7).size
                  (max s8.size (max (RegisterMap.gather (embS S) s9).size
                    (max s10.size ((rest ∪ frame).keys.card + S.spaceC * (1 + S.history S.emptyState + xs'.length) + xs'.length + 1)))))))))))))
            ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by
          have h2s : s2.size = s1.size := rfl
          have h4s : s4.size = s3.size := rfl
          have h5s : s5.size = s4.size := rfl
          have h7s : s7.size = s6.size := rfl
          have h9s : s9.size = s8.size := rfl
          have h10s : s10.size = tClr.size := rfl
          have htClrSz : tClr.size ≤ s8.size := runClr.output_size
          have hb1Len : (book1 u).length = live' := by
            have hbSz : (book1 u).length = (Registry.edit .actual db.links i none).ret.actual.count u := (hrepB1.size u).symm
            rw [hbSz, hcntNew]
          have hregG : (RegisterMap.gather (embReg S) s2).size = s2.size := rfl
          have hregG5 : (RegisterMap.gather (embReg S) s5).size = s5.size := rfl
          have hsortG : (RegisterMap.gather (embSort S) s7).size = s7.size := rfl
          have hsG9 : (RegisterMap.gather (embS S) s9).size = s9.size := rfl
          clear * - hsSz hs1Sz hs3Sz hs6Sz hs8Sz hrfCard hcntOld hcntNew hposLive hxs'Len hxsLen htClrSz hb1Len
            h2s h4s h5s h7s h9s h10s hregG hregG5 hsortG hsG9
          have p0 : s.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p1 : s1.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p2 : (RegisterMap.gather (embReg S) s2).size + 1 ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p3 : s3.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p4 : s4.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p5 : (RegisterMap.gather (embReg S) s5).size + (book1 u).length + 1 ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p6 : s6.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p7 : (RegisterMap.gather (embSort S) s7).size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p8 : s8.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p9 : (RegisterMap.gather (embS S) s9).size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p10 : s10.size ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          have p11 : (rest ∪ frame).keys.card + S.spaceC * (1 + S.history S.emptyState + xs'.length) + xs'.length + 1 ≤ frame.keys.card + nonFleet owned resSet m + fleetCap resSet m + db.links.actual.count u + 1 := by omega
          exact max_le p0 (max_le p1 (max_le p1 (max_le p2 (max_le p3 (max_le p4 (max_le p4 (max_le p5 (max_le p6 (max_le p7 (max_le p8 (max_le p9 (max_le p10 p11))))))))))))
        refine ⟨t, owned', m', _,
          hwhole.mono le_rfl (by simpa only [Option.elim_some] using hpeakA),
          by rw [hthLoad, Finmap.union_assoc], hdisOF',
          by simpa [BucketMemory.erase, hown] using hrep', hnf'.trans hnf1, hkept1.trans hkept', hcapLe, ?_, ?_⟩
        · have hzeroE : S.credit S.emptyState = 0 := S.empty_spec.2.2.2
          have hlenLe : xs.length + 1 ≤ loadC.time := by
            have := hloadC_ge.1; rw [List.length_map, hxs'Len, ← hxsLen] at this; exact this
          have h1L : 1 ≤ loadC.time := by omega
          have hb1Len : (book1 u).length = xs.length := by
            have hbSz : (book1 u).length = (Registry.edit .actual db.links i none).ret.actual.count u := (hrepB1.size u).symm
            rw [hbSz, hcntNew]; exact hxsLen.symm
          have hcredR : fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit st' := hcred'
          have hmulS : (S.rate + 25) * loadC.time ≤ (S.rate + 25) * (BucketMemory.erase (costHeap D) point (shadowDB db) i).time :=
            Nat.mul_le_mul_left _ (by omega)
          have hmulC : S.clearC * (S.spaceC + 1) * (1 + hist) ≤
              S.clearC * (S.spaceC + 1) * (BucketMemory.erase (costHeap D) point (shadowDB db) i).time :=
            Nat.mul_le_mul_left _ (by omega)
          have hmulK : 1160 * loadC.time ≤ 1160 * (BucketMemory.erase (costHeap D) point (shadowDB db) i).time :=
            Nat.mul_le_mul_left _ (by omega)
          have hrate : (S.rate + 25) + S.clearC * (S.spaceC + 1) + 1160 ≤ polyRate S := by dsimp [polyRate]; omega
          have hmulTot := Nat.mul_le_mul_right (BucketMemory.erase (costHeap D) point (shadowDB db) i).time hrate
          rw [Nat.add_mul, Nat.add_mul] at hmulTot
          rw [← hloadC_eq, hzeroE] at hwLoad
          rw [hb1Len, List.length_map]
          clear * - hcost1 hcost2 hcost4 hcost5 hcost7 hcost9 hcost11 hsortBnd hwClrBnd hwLoad
            hcredR hmulS hmulC hmulK hmulTot hlenLe h1L hzC_ge
          omega
        · intro k hk
          refine (htkeep k hk).trans ?_
          have hk14 : k ≠ 14 := by intro eq; subst eq; omega
          have hk2 : k ≠ 2 := by intro eq; subst eq; omega
          simp only [s11, Store.put, Function.update_of_ne (hi_ne hk14), hs10hi k, s9,
            Function.update_of_ne (hi_ne_embS S k ⟨0, by have := S.hregs; omega⟩),
            Function.update_of_ne (hi_ne hk2), hs8hi k, hs4_812 k hk]
    · -- CASE B: `¬ rebuildDue` (`hist < 2 * live'`) → `eraseDirect` (`S.delete`)!
      have hlt : hist < live' + live' := by
        have : ¬ 2 * live' ≤ hist := hdue; omega
      have hltR : (hist : ℝ) < (live' : ℝ) + (live' : ℝ) := by exact_mod_cast hlt
      have hbrDir : (Comparison.less (hi S 13) (hi S 14)).target s4 = some true := by
        simp only [Comparison.target, hs4_13, hs4_14, decide_eq_true hltR]; rfl
      obtain ⟨lRow, lRd, l4, l5⟩ := hrep1.lines i hline
      have hlkL : s4.heap.lookup (c.nodes.address (.line i)) = some lRow := by
        rw [hs4h, Finmap.lookup_union_left (Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some lRd)), lRd]
      let s5 := ((s4.put (embS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)).put
        (embS S ⟨1, by have := S.hregs; omega⟩) (.scalar (point i).1)).put
        (embS S ⟨2, by have := S.hregs; omega⟩) (.scalar (point i).2)
      have hev5 : (eraseDirectPrep S).exec s4 = some s5 := by
        simp [eraseDirectPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
          Function.update_of_ne (hi_ne_embS S 5 ⟨0, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne_embS S 5 ⟨1, by have := S.hregs; omega⟩),
          hs4_7, hs4_5, hlkL, l4, l5, s5]
      have step5 := ((eraseDirectPrep S).sound (hi S 15) hev5).1
      have hcost5 : (eraseDirectPrep S).cost ≤ 6 := by simp [eraseDirectPrep, ops, Script.cost]
      obtain ⟨hsplit1, hdisMR1, _, _⟩ := slot_split hrep1.fleet hrIn hdis1
      have hat5 : S.At (RegisterMap.gather (embS S) s5).heap r (m r).header (m r).state (m r).owned := by
        change S.At s4.heap r (m r).header (m r).state (m r).owned
        rw [hs4h]; exact slot_at_union hrep1.fleet hrIn
      have hs5h : (RegisterMap.gather (embS S) s5).heap = (m r).owned ∪ (dropKeys owned1 (m r).owned.keys ∪ frame) := by
        change s4.heap = _; rw [hs4h]; exact hsplit1
      have hne01 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨1, by have := S.hregs; omega⟩ := by
        intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
      have hne02 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
        intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
      have hne12 : embS S ⟨1, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
        intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
      obtain ⟨tS, ownedS', st', wDel, runDel, htSh, hdisS, hatS, hmodS, hptsS, hhistS, hpresS, hwDel⟩ :=
        S.delete_runs (RegisterMap.gather (embS S) s5) (m r).owned (dropKeys owned1 (m r).owned.keys ∪ frame)
          r (m r).header (m r).state (point i) hs5h hdisMR1 hat5 (hpU.symm ▸ hmemPt)
          (by simp [RegisterMap.gather, s5, Store.put, hne02, hne01])
          (by simp [RegisterMap.gather, s5, Store.put, hne12])
          (by simp [RegisterMap.gather, s5, Store.put])
      have runDelL := RegisterMap.runs S.delete (embS S) s5.reg runDel
      rw [RegisterMap.store_gather] at runDelL
      let t := RegisterMap.store (embS S) s5.reg tS
      obtain ⟨hatOwn', hdisRest', hdisOF'⟩ := slot_drop_frame hrep1.fleet hrIn hdis1 hdisS (htSh ▸ hatS)
      have hmodFinal : S.model st' = (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.heap := by
        simp only [SecondaryStore.erase, hdue, ↓reduceIte]; rw [hmodS, hmU]
      have hptsFinal : S.points st' =
          Columns.Dictionary.contents (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.members := by
        simp only [SecondaryStore.erase, hdue, ↓reduceIte]; rw [hptsS, hpU, hcontE]; rfl
      have hhistFinal : S.history st' = (SecondaryStore.erase hp.toVerticalHeap (db.heaps u) (point i)).ret.epoch.history := by
        simp only [SecondaryStore.erase, hdue, ↓reduceIte, Rebuild.Epoch.delete]; rw [hhistS, hhU]; rfl
      obtain ⟨hrep', hcred', hnf', hkept'⟩ := hrep1.after_slot huLive hdisRest' hatOwn' hpresS hmodFinal hptsFinal hhistFinal
      let owned' := ownedS' ∪ dropKeys owned1 (m r).owned.keys
      let m' := Function.update m r ⟨(m r).header, st', ownedS'⟩
      have hcapEq : fleetCap resSet m' = fleetCap resSet m := by
        have := fleetCap_update (m := m) hrIn ⟨(m r).header, st', ownedS'⟩
        simp only [hhistS] at this; dsimp only [m', r] at this ⊢; omega
      have hpeakDel : S.spaceC * (1 + S.history (m r).state) + (dropKeys owned1 (m r).owned.keys ∪ frame).keys.card ≤
          frame.keys.card + nonFleet owned resSet m + fleetCap resSet m := by
        have hsp := slot_peak_le hrep1.toBucketRep hrIn hdis1 ⟨(m r).header, st', ownedS'⟩
        simp only [hhistS, hnf1] at hsp
        have hcap' : fleetCap resSet (Function.update m (page u) ⟨(m r).header, st', ownedS'⟩) = fleetCap resSet m := hcapEq
        rw [hcap'] at hsp; exact hsp
      have hdirRun := Routine.seq_runs (hi S 15) step5 runDelL
      have hliveRun := Routine.seq_runs (hi S 15) step2
        (Routine.seq_runs (hi S 15) runRegL
          (Routine.seq_runs (hi S 15) step4 (Routine.branch_runs (Q := eraseRebuild S) hbrDir hdirRun)))
      have hwhole := Routine.seq_runs (hi S 15) step1 (Routine.branch_runs (P := Routine.skip (R S) 12) hbrLive hliveRun)
      have hzC_ge : D hist + logBudget (hist + 1) + 5 ≤
          (BucketMemory.erase (costHeap D) point (shadowDB db) i).time := by
        simp only [BucketMemory.erase, shadowDB, shadowStore, hown, SecondaryStore.erase, hdue, ↓reduceIte]
        have hd : ((costHeap D).delete (Columns.Dictionary.contents (db.heaps u).members, (db.heaps u).epoch.history)
            (point i)).time = D hist + logBudget (hist + 1) + 1 := rfl
        rw [hd]; omega
      refine ⟨t, owned', m', _,
        hwhole.mono le_rfl (by
          have h2s : s2.size = s1.size := rfl
          have h4s : s4.size = s3.size := rfl
          have h5s : s5.size = s4.size := rfl
          have hregG : (RegisterMap.gather (embReg S) s2).size = s2.size := rfl
          simp only [Option.elim_some]
          omega),
        by change tS.heap = _; rw [htSh, Finmap.union_assoc], hdisOF',
        by simpa [BucketMemory.erase, hown] using hrep', hnf'.trans hnf1, hkept1.trans hkept', hcapEq.le, ?_, ?_⟩
      · have hposC : 1 ≤ (BucketMemory.erase (costHeap D) point (shadowDB db) i).time := by omega
        have hhU' : S.history (m r).state = hist := hhU
        have hcredR : fleetCredit resSet m' + S.credit (m r).state = fleetCredit resSet m + S.credit st' := hcred'
        have hdelC : D (S.history (m r).state) + logBudget (S.history (m r).state + 1) ≤
            (BucketMemory.erase (costHeap D) point (shadowDB db) i).time := by rw [hhU']; omega
        have hmulR : S.rate * (D (S.history (m r).state) + logBudget (S.history (m r).state + 1)) ≤
            S.rate * (BucketMemory.erase (costHeap D) point (shadowDB db) i).time :=
          Nat.mul_le_mul_left _ hdelC
        have hmulK : 220 ≤ 220 * (BucketMemory.erase (costHeap D) point (shadowDB db) i).time := by omega
        have hrate : S.rate + 220 ≤ polyRate S := by dsimp [polyRate]; omega
        have hmulTot := Nat.mul_le_mul_right (BucketMemory.erase (costHeap D) point (shadowDB db) i).time hrate
        rw [Nat.add_mul] at hmulTot
        omega
      · intro k hk
        have htOut : t.reg (hi S k) = s5.reg (hi S k) :=
          RegisterMap.outside (embS S) s5.reg tS.reg (fun j => (hi_ne_embS S k j).symm)
        rw [htOut]
        simp only [s5, Store.put,
          Function.update_of_ne (hi_ne_embS S k ⟨2, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne_embS S k ⟨1, by have := S.hregs; omega⟩),
          Function.update_of_ne (hi_ne_embS S k ⟨0, by have := S.hregs; omega⟩), hs4_812 k hk]

end DCH.Unified.Bootstrap.PolyFleet
