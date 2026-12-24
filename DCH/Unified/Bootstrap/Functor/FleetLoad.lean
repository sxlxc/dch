module

public import DCH.Unified.Bootstrap.Functor.FleetRepair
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


theorem safe_loadLoop_runs (S : PhysSecondary hp X) (s : Store (R S) 12)
    {r a : ℕ} {slotOwned rest frame pktRows : Rows 12} {st : S.State}
    (desc : ℕ → ℕ) (pt : ℕ → Point) (as : List ℕ)
    (hheap : s.heap = pktRows ∪ (slotOwned ∪ (rest ∪ frame)))
    (hpktDisS : pktRows.Disjoint slotOwned) (hpktDisR : pktRows.Disjoint rest) (hpktDisF : pktRows.Disjoint frame)
    (hslotDisR : slotOwned.Disjoint rest) (hslotDisF : slotOwned.Disjoint frame) (_hrestDisF : rest.Disjoint frame)
    (hpktKeys : pktRows.keys = as.toFinset)
    (hasNd : as.Nodup)
    (hat : S.At (slotOwned ∪ rest) r a st slotOwned)
    (hdescPt : ∀ x ∈ as, ∃ dRow, rest.lookup (desc x) = some dRow ∧
      dRow 4 = .scalar (pt x).1 ∧ dRow 5 = .scalar (pt x).2)
    (hptNd : (as.map pt).Nodup)
    (hptFresh : ∀ x ∈ as, pt x ∉ S.points st)
    (hch : SortedChain pktRows desc (s.reg (hi S 2)) as)
    (h4 : s.reg (hi S 4) = .nil)
    (h7 : s.reg (hi S 7) = .ptr r)
    (h14 : s.reg (hi S 14) = (if s.reg (hi S 2) = .nil then .scalar 1 else .nil)) :
    let loadV := SecondaryStore.load hp.toVerticalHeap (S.model st) (as.map pt)
    let loadC := SecondaryStore.load (costHeap D) (S.points st, S.history st) (as.map pt)
    ∃ t slotOwned' st' work,
      (Routine.repeatWhile (.equal (hi S 14) (hi S 4)) (hi S 15) (loadStepBody S)).Runs s t work
        ((rest ∪ frame).keys.card + S.spaceC * (1 + S.history st + as.length) + as.length + 1) ∧
      t.heap = slotOwned' ∪ (rest ∪ frame) ∧
      slotOwned'.Disjoint rest ∧ slotOwned'.Disjoint frame ∧
      S.At (slotOwned' ∪ rest) r a st' slotOwned' ∧
      (∀ oldA newA, slotOwned.lookup a = some oldA → slotOwned'.lookup a = some newA →
        newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11) ∧
      S.model st' = loadV.ret ∧
      S.points st' = S.points st ∪ (as.map pt).toFinset ∧
      S.history st' = S.history st + as.length ∧
      work + S.credit st' ≤ S.credit st + (S.rate + 25) * loadC.time ∧
      (∀ k : Fin 16, 8 ≤ k.val ∧ k.val ≤ 12 → t.reg (hi S k) = s.reg (hi S k)) := by
  induction as generalizing s pktRows slotOwned st with
  | nil =>
    have h2 : s.reg (hi S 2) = .nil := hch
    have hstop : (Comparison.equal (hi S 14) (hi S 4)).target s = some false := by
      simp [Comparison.target, h14, h2, h4]
    have hpktEmpty : pktRows = ∅ := finmap_eq_empty_of_keys (by rw [hpktKeys]; simp)
    have hliveS := S.live_space hat
    have hdisSRF : slotOwned.Disjoint (rest ∪ frame) := fun x h1 h2 => by
      rw [Finmap.mem_union] at h2; rcases h2 with h2r | h2f
      · exact hslotDisR x h1 h2r
      · exact hslotDisF x h1 h2f
    have hsSz : s.size ≤ (rest ∪ frame).keys.card + S.spaceC * (1 + S.history st + 0) + 0 + 1 := by
      change s.heap.keys.card ≤ _
      rw [hheap, hpktEmpty, Finmap.empty_union, Finmap.keys_union, Finset.card_union_of_disjoint]
      · simp only [Nat.add_zero]; omega
      · rw [Finset.disjoint_left]; intro x hx1 hx2; exact hdisSRF x (Finmap.mem_keys.mp hx1) (Finmap.mem_keys.mp hx2)
    refine ⟨s, slotOwned, st, 1,
      (Routine.while_done hstop).mono le_rfl hsSz,
      by simpa [hpktEmpty] using hheap, hslotDisR, hslotDisF, hat,
      fun oldA newA r1 r2 => by obtain rfl := Option.some.inj (r1.symm.trans r2); exact ⟨rfl, rfl, rfl, rfl⟩,
      rfl, by simp, by simp, by simp [SecondaryStore.load]; omega, fun _ _ => rfl⟩
  | cons x xs' ih =>
    obtain ⟨hxNot, hasNd'⟩ := List.nodup_cons.mp hasNd
    obtain ⟨hptNot, hptNd'⟩ := List.nodup_cons.mp (List.map_cons ▸ hptNd)
    obtain ⟨h2, ⟨pRow, pRd, p0, p1⟩, hchTail⟩ := hch
    have hgo : (Comparison.equal (hi S 14) (hi S 4)).target s = some true := by
      simp [Comparison.target, h14, h2, h4]
    have hxInPkt : x ∈ pktRows := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some pRd)
    have hlkP : s.heap.lookup x = some pRow := by rw [hheap, Finmap.lookup_union_left hxInPkt, pRd]
    let nxtW := Arena.front xs' .nil
    let s1 := (s.put (hi S 0) (.ptr (desc x))).put (hi S 3) nxtW
    have hev1 : (loadStepPrep S).exec s = some s1 := by
      simp [loadStepPrep, ops, Script.exec, Atom.exec, Store.put,
        Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 0)),
        h2, hlkP, p0, p1, s1, nxtW]
    have step1 := ((loadStepPrep S).sound (hi S 15) hev1).1
    have hcost1 : (loadStepPrep S).cost ≤ 4 := by simp [loadStepPrep, ops, Script.cost]
    have hs1_2 : s1.reg (hi S 2) = .ptr x := by
      simp [s1, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 3)),
        Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 0)), h2]
    have hxLiveS1 : x ∈ s1.heap := by change x ∈ s.heap; rw [hheap]; exact Finmap.mem_union.mpr (.inl hxInPkt)
    have stepFree := Barrier.freeReg_runs s1 (hi S 2) hs1_2 hxLiveS1
    let s2 : Store (R S) 12 := ⟨s1.reg, s1.heap.erase x⟩
    let pkt' := pktRows.erase x
    have hpktKeys' : pkt'.keys = xs'.toFinset := by
      rw [Finmap.keys_erase, hpktKeys, List.toFinset_cons, Finset.erase_insert]
      simpa [List.mem_toFinset] using hxNot
    have hpktDisS' : pkt'.Disjoint slotOwned := fun y h1y h2y => hpktDisS y (mem_of_mem_erase h1y) h2y
    have hpktDisR' : pkt'.Disjoint rest := fun y h1y h2y => hpktDisR y (mem_of_mem_erase h1y) h2y
    have hpktDisF' : pkt'.Disjoint frame := fun y h1y h2y => hpktDisF y (mem_of_mem_erase h1y) h2y
    have hdisS_PRF : slotOwned.Disjoint (pkt' ∪ (rest ∪ frame)) := fun y h1y h2y => by
      rw [Finmap.mem_union, Finmap.mem_union] at h2y
      rcases h2y with hp | hr | hf
      · exact hpktDisS' y hp h1y
      · exact hslotDisR y h1y hr
      · exact hslotDisF y h1y hf
    have hs2h_slot : s2.heap = slotOwned ∪ (pkt' ∪ (rest ∪ frame)) := by
      change s.heap.erase x = _
      rw [hheap]
      apply Finmap.ext_lookup
      intro y
      by_cases hyx : y = x
      · rcases hyx with rfl
        have hnoP : y ∉ pkt' := fun h => (Finmap.mem_erase.mp h).1 rfl
        have hnoS : y ∉ slotOwned := fun h => hpktDisS y hxInPkt h
        have hnoR : y ∉ rest := fun h => hpktDisR y hxInPkt h
        have hnoF : y ∉ frame := fun h => hpktDisF y hxInPkt h
        rw [Finmap.lookup_erase, Finmap.lookup_union_right hnoS, Finmap.lookup_union_right hnoP,
          Finmap.lookup_union_right hnoR, Finmap.lookup_eq_none.mpr hnoF]
      · rw [Finmap.lookup_erase_ne hyx]
        by_cases hp : y ∈ pktRows
        · have hp' : y ∈ pkt' := Finmap.mem_erase.mpr ⟨hyx, hp⟩
          have hnoS : y ∉ slotOwned := fun h => hpktDisS y hp h
          rw [Finmap.lookup_union_left hp, Finmap.lookup_union_right hnoS, Finmap.lookup_union_left hp',
            Finmap.lookup_erase_ne hyx]
        · have hp' : y ∉ pkt' := fun h => hp (mem_of_mem_erase h)
          rw [Finmap.lookup_union_right hp]
          by_cases hs : y ∈ slotOwned
          · rw [Finmap.lookup_union_left hs, Finmap.lookup_union_left hs]
          · rw [Finmap.lookup_union_right hs, Finmap.lookup_union_right hs, Finmap.lookup_union_right hp']
    obtain ⟨dRow, dRd, d4, d5⟩ := hdescPt x (.head _)
    have hdInR : desc x ∈ rest := Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some dRd)
    have hdNotS : desc x ∉ slotOwned := fun h => hslotDisR _ h hdInR
    have hdNotP' : desc x ∉ pkt' := fun h => hpktDisR' _ h hdInR
    have hlkD : s2.heap.lookup (desc x) = some dRow := by
      rw [hs2h_slot, Finmap.lookup_union_right hdNotS, Finmap.lookup_union_right hdNotP',
        Finmap.lookup_union_left hdInR, dRd]
    let s3 := (((s2.put (hi S 2) nxtW).put (embS S ⟨0, by have := S.hregs; omega⟩) (.ptr r)).put
      (embS S ⟨1, by have := S.hregs; omega⟩) (.scalar (pt x).1)).put
      (embS S ⟨2, by have := S.hregs; omega⟩) (.scalar (pt x).2)
    have hs2_3 : s2.reg (hi S 3) = nxtW := Function.update_self ..
    have hs2_7 : s2.reg (hi S 7) = .ptr r := by
      simp [s2, s1, Store.put, Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 3)),
        Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 0)), h7]
    have hs2_0 : s2.reg (hi S 0) = .ptr (desc x) := by
      simp [s2, s1, Store.put, Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 3))]
    have hev3 : (loadStepInsertPrep S).exec s2 = some s3 := by
      simp [loadStepInsertPrep, ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 2)),
        Function.update_of_ne (hi_ne (by decide : (0 : Fin 16) ≠ 2)),
        Function.update_of_ne (hi_ne_embS S 0 ⟨0, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 0 ⟨1, by have := S.hregs; omega⟩),
        hs2_3, hs2_7, hs2_0, hlkD, d4, d5, s3]
    have step3 := ((loadStepInsertPrep S).sound (hi S 15) hev3).1
    have hcost3 : (loadStepInsertPrep S).cost ≤ 8 := by simp [loadStepInsertPrep, ops, Script.cost]
    obtain ⟨_, hrNotSlot, ⟨rRow, rRd, r1, r2⟩, _⟩ := S.header_mem hat
    have hrInR : r ∈ rest := by
      rw [Finmap.lookup_union_right (fun h => hrNotSlot (Finmap.mem_keys.mpr h))] at rRd
      exact Finmap.mem_keys.mp (Finmap.mem_of_lookup_eq_some rRd)
    have hrRdRest : rest.lookup r = some rRow := by
      rwa [Finmap.lookup_union_right (fun h => hrNotSlot (Finmap.mem_keys.mpr h))] at rRd
    have hrNotP' : r ∉ pkt' := fun h => hpktDisR' r h hrInR
    have hrLkS2 : s2.heap.lookup r = some rRow := by
      rw [hs2h_slot, Finmap.lookup_union_right (fun h => hrNotSlot (Finmap.mem_keys.mpr h)),
        Finmap.lookup_union_right hrNotP', Finmap.lookup_union_left hrInR, hrRdRest]
    have hat3 : S.At (RegisterMap.gather (embS S) s3).heap r a st slotOwned :=
      S.at_congr hat ⟨rRow, hrLkS2, r1, r2⟩ (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
    have hne01 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨1, by have := S.hregs; omega⟩ := by
      intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
    have hne02 : embS S ⟨0, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
      intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
    have hne12 : embS S ⟨1, by have := S.hregs; omega⟩ ≠ embS S ⟨2, by have := S.hregs; omega⟩ := by
      intro eq; have := congrArg Fin.val ((embS S).injective eq); simp at this
    obtain ⟨tS, slotOwned1, st1, wIns, runIns, htSh, hdisS1, hatS1, hmod1, hpts1, hhist1, hpres1, hwIns⟩ :=
      S.insert_runs (RegisterMap.gather (embS S) s3) slotOwned (pkt' ∪ (rest ∪ frame))
        r a st (pt x) hs2h_slot hdisS_PRF hat3 (hptFresh x (.head _))
        (by simp [RegisterMap.gather, s3, Store.put, hne02, hne01])
        (by simp [RegisterMap.gather, s3, Store.put, hne12])
        (by simp [RegisterMap.gather, s3, Store.put])
    have runInsL := RegisterMap.runs S.insert (embS S) s3.reg runIns
    rw [RegisterMap.store_gather] at runInsL
    let s4 := RegisterMap.store (embS S) s3.reg tS
    have hpktDisS1 : pkt'.Disjoint slotOwned1 := fun y h1y h2y =>
      hdisS1 y h2y (Finmap.mem_union.mpr (.inl h1y))
    have hslotDisR1 : slotOwned1.Disjoint rest := fun y h1y h2y =>
      hdisS1 y h1y (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inl h2y))))
    have hslotDisF1 : slotOwned1.Disjoint frame := fun y h1y h2y =>
      hdisS1 y h1y (Finmap.mem_union.mpr (.inr (Finmap.mem_union.mpr (.inr h2y))))
    have hrNotSlot1 : r ∉ slotOwned1 := fun h => hslotDisR1 r h hrInR
    have hat1 : S.At (slotOwned1 ∪ rest) r a st1 slotOwned1 :=
      S.at_congr hatS1 ⟨rRow, by rw [Finmap.lookup_union_right hrNotSlot1, hrRdRest], r1, r2⟩
        (fun _ _ => rfl) (fun oldA hlk => ⟨oldA, hlk, fun _ _ _ _ _ => rfl⟩)
    have hs4hi : ∀ k : Fin 16, s4.reg (hi S k) = s3.reg (hi S k) := fun k =>
      RegisterMap.outside (embS S) s3.reg tS.reg (fun j => (hi_ne_embS S k j).symm)
    have hs4_2 : s4.reg (hi S 2) = nxtW := by
      rw [hs4hi 2]; simp [s3, Store.put,
        Function.update_of_ne (hi_ne_embS S 2 ⟨2, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 2 ⟨1, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 2 ⟨0, by have := S.hregs; omega⟩)]
    have hs4_4 : s4.reg (hi S 4) = .nil := by
      rw [hs4hi 4]; simp [s3, s2, s1, Store.put,
        Function.update_of_ne (hi_ne_embS S 4 ⟨2, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 4 ⟨1, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 4 ⟨0, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 2)),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 3)),
        Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 0)), h4]
    have hs4_7 : s4.reg (hi S 7) = .ptr r := by
      rw [hs4hi 7]; simp [s3, Store.put,
        Function.update_of_ne (hi_ne_embS S 7 ⟨2, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 7 ⟨1, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S 7 ⟨0, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 2)), hs2_7]
    let s5 := s4.put (hi S 14) (if nxtW = .nil then .scalar 1 else .nil)
    have hev5 : (setNeNilR S (hi S 2) (hi S 4) (hi S 14)).exec s4 = some s5 := by
      simpa [hs4_2, s5] using setNeNilR_exec S s4 (hi S 2) (hi S 4) (hi S 14) hs4_4
    have step5 := ((setNeNilR S (hi S 2) (hi S 4) (hi S 14)).sound (hi S 15) hev5).1
    have hcost5 : (setNeNilR S (hi S 2) (hi S 4) (hi S 14)).cost ≤ 4 := by simp [setNeNilR, assign, Script.cost]
    have hbody := Routine.seq_runs (hi S 15) step1
      (Routine.seq_runs (hi S 15) stepFree
        (Routine.seq_runs (hi S 15) step3
          (Routine.seq_runs (hi S 15) runInsL step5)))
    have hs5h : s5.heap = pkt' ∪ (slotOwned1 ∪ (rest ∪ frame)) := by
      change tS.heap = _
      rw [htSh]
      apply Finmap.ext_lookup
      intro y
      by_cases hp : y ∈ pkt'
      · have hnoS1 : y ∉ slotOwned1 := fun h => hpktDisS1 y hp h
        rw [Finmap.lookup_union_right hnoS1, Finmap.lookup_union_left hp, Finmap.lookup_union_left hp]
      · by_cases hs1 : y ∈ slotOwned1
        · rw [Finmap.lookup_union_left hs1, Finmap.lookup_union_right hp, Finmap.lookup_union_left hs1]
        · rw [Finmap.lookup_union_right hs1, Finmap.lookup_union_right hp, Finmap.lookup_union_right hp,
            Finmap.lookup_union_right hs1]
    have hs5_2 : s5.reg (hi S 2) = nxtW := by
      simp [s5, Store.put, Function.update_of_ne (hi_ne (by decide : (2 : Fin 16) ≠ 14)), hs4_2]
    have hs5_4 : s5.reg (hi S 4) = .nil := by
      simp [s5, Store.put, Function.update_of_ne (hi_ne (by decide : (4 : Fin 16) ≠ 14)), hs4_4]
    have hs5_7 : s5.reg (hi S 7) = .ptr r := by
      simp [s5, Store.put, Function.update_of_ne (hi_ne (by decide : (7 : Fin 16) ≠ 14)), hs4_7]
    have hs5_14 : s5.reg (hi S 14) = (if s5.reg (hi S 2) = .nil then .scalar 1 else .nil) := by
      rw [hs5_2]; exact Function.update_self ..
    have hptFresh' : ∀ y ∈ xs', pt y ∉ S.points st1 := by
      intro y hy
      rw [hpts1, Finset.mem_insert, not_or]
      exact ⟨fun eq => hptNot (eq ▸ List.mem_map_of_mem hy), hptFresh y (.tail _ hy)⟩
    obtain ⟨t, slotOwned', st', wRest, runRest, hth, hdisR', hdisF', hat', hpresRest, hmod', hpts', hhist', hwRest, htkeep⟩ :=
      ih s5 (pktRows := pkt') (slotOwned := slotOwned1) (st := st1) hs5h hpktDisS1 hpktDisR' hpktDisF'
        hslotDisR1 hslotDisF1 hpktKeys' hasNd' hat1 (fun y hy => hdescPt y (.tail _ hy))
        hptNd' hptFresh' (hs5_2.symm ▸ sortedChain_erase hchTail hxNot) hs5_4 hs5_7 hs5_14
    have htot := Routine.while_step hgo hbody runRest
    have hpktCard : pktRows.keys.card = (x :: xs').length := by
      rw [hpktKeys, List.toFinset_card_of_nodup hasNd]
    have hpktCard' : pkt'.keys.card = xs'.length := by
      rw [hpktKeys', List.toFinset_card_of_nodup hasNd']
    have hprfCard' : (pkt' ∪ (rest ∪ frame)).keys.card = (rest ∪ frame).keys.card + xs'.length := by
      rw [Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard', Nat.add_comm]
      rw [Finset.disjoint_left]; intro y h1y h2y
      rw [Finmap.keys_union, Finset.mem_union] at h2y
      rcases h2y with hr | hf
      · exact hpktDisR' y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp hr)
      · exact hpktDisF' y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp hf)
    have hsSz : s.size ≤ (rest ∪ frame).keys.card + S.spaceC * (1 + S.history st + (x :: xs').length) + (x :: xs').length := by
      change s.heap.keys.card ≤ _
      have hliveS := S.live_space hat
      have hdisSRF : slotOwned.Disjoint (rest ∪ frame) := fun y h1y h2y => by
        rw [Finmap.mem_union] at h2y; rcases h2y with hr | hf
        · exact hslotDisR y h1y hr
        · exact hslotDisF y h1y hf
      rw [hheap, Finmap.keys_union, Finset.card_union_of_disjoint, Finmap.keys_union, Finset.card_union_of_disjoint, hpktCard]
      · have hle : S.spaceC * (1 + S.history st) ≤ S.spaceC * (1 + S.history st + (x :: xs').length) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      · rw [Finset.disjoint_left]; intro y h1y h2y; exact hdisSRF y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp h2y)
      · rw [Finset.disjoint_left]; intro y h1y h2y
        rw [Finmap.keys_union, Finmap.keys_union, Finset.mem_union, Finset.mem_union] at h2y
        rcases h2y with hs | hr | hf
        · exact hpktDisS y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp hs)
        · exact hpktDisR y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp hr)
        · exact hpktDisF y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp hf)
    have hs2Sz : s2.size ≤ s.size := by
      change (s.heap.erase x).keys.card ≤ s.heap.keys.card
      rw [Finmap.keys_erase]; exact Finset.card_erase_le
    have hs4Sz : s4.size ≤ (rest ∪ frame).keys.card + S.spaceC * (1 + S.history st + (x :: xs').length) + xs'.length := by
      change tS.heap.keys.card ≤ _
      have hliveS1 := S.live_space hat1
      rw [htSh, Finmap.keys_union, Finset.card_union_of_disjoint, hprfCard']
      · have hle : S.spaceC * (1 + S.history st1) ≤ S.spaceC * (1 + S.history st + (x :: xs').length) := by
          rw [hhist1]; exact Nat.mul_le_mul_left _ (by simp; omega)
        omega
      · rw [Finset.disjoint_left]; intro y h1y h2y; exact hdisS1 y (Finmap.mem_keys.mp h1y) (Finmap.mem_keys.mp h2y)
    have hpresAll : ∀ oldA newA, slotOwned.lookup a = some oldA → slotOwned'.lookup a = some newA →
        newA 3 = oldA 3 ∧ newA 5 = oldA 5 ∧ newA 10 = oldA 10 ∧ newA 11 = oldA 11 := by
      intro oldA newA r1 r2
      obtain ⟨_, _, _, ⟨midA, midRd, _, _⟩⟩ := S.header_mem hat1
      have p1 := hpres1 oldA midA r1 midRd
      have p2 := hpresRest midA newA midRd r2
      exact ⟨p2.1.trans p1.1, p2.2.1.trans p1.2.1, p2.2.2.1.trans p1.2.2.1, p2.2.2.2.trans p1.2.2.2⟩
    have hloadC_eq : (SecondaryStore.load (costHeap D) (S.points st, S.history st) ((x :: xs').map pt)).time =
        logBudget (S.history st + 1) +
        (SecondaryStore.load (costHeap D) (S.points st1, S.history st1) (xs'.map pt)).time + 1 := by
      simp only [List.map_cons, SecondaryStore.load]
      have hret : ((costHeap D).insert (S.points st, S.history st) (pt x)).ret = (S.points st1, S.history st1) := by
        simp only [hpts1, hhist1]; rfl
      have htm : ((costHeap D).insert (S.points st, S.history st) (pt x)).time = logBudget (S.history st + 1) := rfl
      rw [hret, htm]
    refine ⟨t, slotOwned', st', _,
      htot.mono le_rfl (by
        have h1s : s1.size = s.size := rfl
        have h3s : s3.size = s2.size := rfl
        have h5s : s5.size = s4.size := rfl
        have hmul1 : S.spaceC * (1 + S.history st + 1) ≤ S.spaceC * (1 + S.history st + (x :: xs').length) :=
          Nat.mul_le_mul_left _ (by simp)
        have hmul2 : S.spaceC * (1 + S.history st1 + xs'.length) = S.spaceC * (1 + S.history st + (x :: xs').length) := by
          rw [hhist1]; congr 1; simp; omega
        rw [hprfCard', hmul2]
        simp only [List.length_cons] at hsSz hs4Sz hmul1 ⊢
        omega),
      hth, hdisR', hdisF', hat', hpresAll,
      by simp only [List.map_cons, SecondaryStore.load, ← hmod1]; exact hmod',
      by rw [hpts', hpts1]; simp [List.map_cons, Finset.union_insert],
      by rw [hhist', hhist1]; simp; omega, ?_, ?_⟩
    · rw [hloadC_eq, Nat.mul_add, Nat.mul_add]
      have hlog1 : 1 ≤ logBudget (S.history st + 1) := Nat.le_add_right 1 _
      have hstep : S.rate * logBudget (S.history st + 1) + 25 ≤
          (S.rate + 25) * logBudget (S.history st + 1) + (S.rate + 25) * 1 := by nlinarith
      omega
    · intro k ⟨hlo, hhi⟩
      refine (htkeep k ⟨hlo, hhi⟩).trans ?_
      have hk14 : k ≠ 14 := by intro eq; subst eq; omega
      have hk2 : k ≠ 2 := by intro eq; subst eq; omega
      have hk3 : k ≠ 3 := by intro eq; subst eq; omega
      have hk0 : k ≠ 0 := by intro eq; subst eq; omega
      simp only [s5, Store.put, Function.update_of_ne (hi_ne hk14), hs4hi k, s3,
        Function.update_of_ne (hi_ne_embS S k ⟨2, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S k ⟨1, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne_embS S k ⟨0, by have := S.hregs; omega⟩),
        Function.update_of_ne (hi_ne hk2), s2, s1,
        Function.update_of_ne (hi_ne hk3), Function.update_of_ne (hi_ne hk0)]

end DCH.Unified.Bootstrap.PolyFleet
