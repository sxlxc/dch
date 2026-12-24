module

public import DCH.Unified.Bootstrap.Functor.NavPairSplit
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


theorem safe_putAscendTwo_runs (S : PhysSecondary hp X)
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
    (hm : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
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
      SafeMid S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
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
      safe_putAscendTwoNoSplit_runs S s6 hs6h hdisP1_R hdisP1_E hdisP1_Rest hdisP1_F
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
      safe_putAscendTwoSplit_runs S s6 hs6h hdisP1_P2 hdisP1_R hdisP1_E hdisP1_Rest hdisP1_F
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

end DCH.Unified.Bootstrap.PolyNav
