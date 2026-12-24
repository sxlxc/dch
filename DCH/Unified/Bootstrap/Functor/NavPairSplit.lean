module

public import DCH.Unified.Bootstrap.Functor.NavPair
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


theorem safe_putAscendTwoSplit_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned pg1 pg2 restStkRows
      evRows frame resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {rootPar g h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)} {focus : RecordKeys.Page.Focus (RecordKeys.Tree h)}
    {hcur : focus.entry.data = cur} {hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir}
    {up : AscentPath (h + 1) (u, st) hRoot tRoot}
    {a bChild : RecordKeys.Tree h} {evs : List RecordKeys.Event} {evAddrs : List ℕ}
    {fresh : ℕ} {extents : ℕ → RecordKeys.Site}
    {r1 r2 : ℕ} {ar1W ar2W : Word} {a1 a2 : List ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = pg1 ∪ (pg2 ∪ (restStkRows ∪ (evRows ∪ (dropKeys owned (pgSlot u).rows.keys ∪ frame)))))
    (hdisP1_P2 : pg1.Disjoint pg2)
    (hdisP1_R : pg1.Disjoint restStkRows) (hdisP1_E : pg1.Disjoint evRows)
    (hdisP1_Rest : pg1.Disjoint (dropKeys owned (pgSlot u).rows.keys)) (hdisP1_F : pg1.Disjoint frame)
    (hdisP2_R : pg2.Disjoint restStkRows) (hdisP2_E : pg2.Disjoint evRows)
    (hdisP2_Rest : pg2.Disjoint (dropKeys owned (pgSlot u).rows.keys)) (hdisP2_F : pg2.Disjoint frame)
    (hdisR_E : restStkRows.Disjoint evRows) (hdisR_O : restStkRows.Disjoint owned) (hdisR_F : restStkRows.Disjoint frame)
    (hdisE_O : evRows.Disjoint owned) (hdisE_F : evRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hevKeys : evRows.keys = evAddrs.toFinset) (hevNd : evAddrs.Nodup)
    (hevQ : EventQueue c loExt hiExt evRows false (s.reg (nR S 16)) (s.reg (nR S 14)) evs.reverse evAddrs)
    (hevsOk : EventsOk liveNodes (growthNodes h (.two a bChild)) rootPar false loExt hiExt tag tickets owned evs.reverse)
    (hm : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (.step u st focus hcur hclose up) ⟨.two a bChild, evs, fresh⟩ extents)
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (hastkUp : AscentStack addr pgSlot tickets restStkRows (s.reg (nR S 11)) up)
    (hg1 : 1 ≤ g) (hge : 2 * g ≤ st.arity)
    (hpg1At : PageAt12 (fun ch => addr (nodeId h ch)) tickets pg1
      (RecordKeys.Page.build (RecordKeys.entry h a)
        ((RecordKeys.Page.collect (RecordKeys.Page.close focus.path
          (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret []).ret.take g)).ret
      r1 ar1W a1)
    (hpg2At : PageAt12 (fun ch => addr (nodeId h ch)) tickets pg2
      (RecordKeys.Page.build (RecordKeys.entry h bChild)
        ((RecordKeys.Page.collect (RecordKeys.Page.close focus.path
          (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret []).ret.drop g)).ret
      r2 ar2W a2)
    (re0 : s.reg (embRep S (pR 0)) = .ptr r1) (re1 : s.reg (embRep S (pR 1)) = .ptr r2)
    (re2 : s.reg (embRep S (pR 2)) = ar1W) (re3 : s.reg (embRep S (pR 3)) = ar2W)
    (r5 : s.reg (nR S 5) = nodeArW) (r9 : s.reg (nR S 9) = .scalar (g : ℝ))
    (r15 : s.reg (nR S 15) = .ptr (addr u)) (r19 : s.reg (nR S 19) = .nil) :
    let q := (RecordKeys.Page.close focus.path
      (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret
    let xs := (RecordKeys.Page.collect q []).ret
    let st1 : RecordKeys.Store (RecordKeys.Tree h) := ⟨g, (RecordKeys.Page.build (RecordKeys.entry h a) (xs.take g)).ret⟩
    let st2 : RecordKeys.Store (RecordKeys.Tree h) := ⟨st.arity + 1 - g, (RecordKeys.Page.build (RecordKeys.entry h bChild) (xs.drop g)).ret⟩
    let b' : RecordKeys.Batch (h + 1) := RecordKeys.attach u (up.parentOf rootPar) ⟨.two a bChild, evs, fresh⟩ (.two st1 st2)
    let ws1 := RecordKeys.writeRoots (h + 1) b'.result []
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' evRows' : Rows 12)
      (evAddrs' : List ℕ) (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (nodeArW' : Word)
      (nodeOrder' liveNodes' : List ℕ) (work : ℕ),
      (putAscendTwoSplit S).Runs s t work (s.size + S.spaceC + 10) ∧
      work ≤ S.rate + 360 ∧
      t.heap = restStkRows ∪ (evRows' ∪ (owned' ∪ frame)) ∧
      restStkRows.Disjoint evRows' ∧ restStkRows.Disjoint owned' ∧
      evRows'.Disjoint owned' ∧ evRows'.Disjoint frame ∧ owned'.Disjoint frame ∧
      evRows'.keys = evAddrs'.toFinset ∧ evAddrs'.Nodup ∧
      EventQueue c' loExt' hiExt' evRows' (pathIsTop up) (t.reg (nR S 16)) (t.reg (nR S 14))
        b'.events.reverse evAddrs' ∧
      EventsOk liveNodes' (growthNodes (h + 1) b'.result) rootPar (pathIsTop up)
        loExt' hiExt' tag tickets owned' b'.events.reverse ∧
      SafeMid S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' nodeArW' lineArW nodeOrder' lineOrder db bounds liveNodes' rootPar
        up b' (RecordKeys.publish extents ws1) ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' liveNodes' ∧
      ((∀ k ref i, e k ref i = .nil) → ∀ k ref i, e' k ref i = .nil) ∧
      AscentStack addr' pgSlot' tickets restStkRows (t.reg (nR S 11)) up ∧
      nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 10 ∧
      fleetCap resSet' slot' = fleetCap resSet slot + S.spaceC ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧
      t.reg (nR S 12) = .ptr (addr' u) ∧ t.reg (nR S 13) = .ptr (addr' fresh) ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  intro q xs st1 st2 b' ws1
  obtain ⟨hlnkA, hvalA, htA, hlnkB, hvalB, htB⟩ := hm.growthOk
  obtain ⟨hnU, harU, hextU, hlnkU, hvalU, hpgAtU, hpgSubU, hsibsU, hancUp⟩ := hm.ancOk
  have huOut : u ∈ (AscentPath.step u st focus hcur hclose up).outsideNodes := List.mem_cons_self
  have huLive : u ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr huOut))
  let pgU := (pgSlot u).rows
  let ownedRest := dropKeys owned pgU.keys
  let baseFrame := restStkRows ∪ (evRows ∪ frame)
  let extFrame1 := pg2 ∪ baseFrame
  have hrestSubOwn : ∀ x, x ∈ ownedRest → x ∈ owned := fun x hx =>
    Finmap.mem_keys.mp (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr hx)).1
  have hdisRestBF : ownedRest.Disjoint baseFrame :=
    rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisR_O x h2 (hrestSubOwn x h1),
      rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisE_O x h2 (hrestSubOwn x h1),
        fun x h1 h2 => hdisOF x (hrestSubOwn x h1) h2⟩⟩
  have hdisP2BF : pg2.Disjoint baseFrame :=
    rows_disj_union_right.mpr ⟨hdisP2_R, rows_disj_union_right.mpr ⟨hdisP2_E, hdisP2_F⟩⟩
  have hdisP1EF1 : pg1.Disjoint extFrame1 :=
    rows_disj_union_right.mpr ⟨hdisP1_P2, rows_disj_union_right.mpr ⟨hdisP1_R, rows_disj_union_right.mpr ⟨hdisP1_E, hdisP1_F⟩⟩⟩
  have hdisRestEF1 : ownedRest.Disjoint extFrame1 :=
    rows_disj_union_right.mpr ⟨rows_disj_symm hdisP2_Rest, hdisRestBF⟩
  have hsHeap1 : s.heap = (pg1 ∪ ownedRest) ∪ extFrame1 := by
    rw [hheap]
    apply Finmap.ext_lookup; intro x
    by_cases h1 : x ∈ pg1
    · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases hro : x ∈ ownedRest
      · have hn2 : x ∉ pg2 := fun m => hdisP2_Rest x m hro
        have hnr : x ∉ restStkRows := fun m => hdisR_O x m (hrestSubOwn x hro)
        have hne : x ∉ evRows := fun m => hdisE_O x m (hrestSubOwn x hro)
        rw [Finmap.lookup_union_right hn2, Finmap.lookup_union_right hnr, Finmap.lookup_union_right hne,
          Finmap.lookup_union_left hro, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hro)),
          Finmap.lookup_union_right h1]
      · have hno : x ∉ pg1 ∪ ownedRest := fun m => (Finmap.mem_union.mp m).elim h1 hro
        rw [Finmap.lookup_union_right hno]
        by_cases h2 : x ∈ pg2
        · rw [Finmap.lookup_union_left h2, Finmap.lookup_union_left h2]
        · rw [Finmap.lookup_union_right h2, Finmap.lookup_union_right h2]
          by_cases hr : x ∈ restStkRows
          · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
          · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
            by_cases he : x ∈ evRows
            · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
            · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he, Finmap.lookup_union_right hro]
  have hcollEq : xs = pageItems q := by simpa [xs] using collect_eq_pageItems q []
  have hqPermItems : (pageItems q).Perm
      (focus.path.flatMap frameItems ++ [RecordKeys.entry h a, RecordKeys.entry h bChild]) := by
    simpa [q, RecordKeys.Page.link, pageItems] using
      pageItems_close_perm focus.path (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
  have hqLen : (pageItems q).length = st.arity + 1 := by
    obtain ⟨pre, post, h1, h2⟩ :=
      pageItems_close focus.path (.tip focus.entry) (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))
    rw [hclose] at h1
    have hl1 := congrArg List.length h1
    have hl2 := congrArg List.length h2
    simp only [pageItems, RecordKeys.Page.link, List.length_append, List.length_cons, List.length_nil] at hl1 hl2
    dsimp only [q, RecordKeys.Page.link]; omega
  have hxsLen : xs.length = st.arity + 1 := by rw [hcollEq, hqLen]
  have htakeNe : xs.take g ≠ [] := by intro h0; have := congrArg List.length h0; simp [hxsLen] at this; omega
  have hdropNe : xs.drop g ≠ [] := by intro h0; have := congrArg List.length h0; simp [hxsLen] at this; omega
  have hst1Items : pageItems st1.dir = xs.take g := pageItems_build _ _ htakeNe
  have hst2Items : pageItems st2.dir = xs.drop g := pageItems_build _ _ hdropNe
  have hst12App : pageItems st1.dir ++ pageItems st2.dir = pageItems q := by
    rw [hst1Items, hst2Items, List.take_append_drop, hcollEq]
  have har1 : st1.arity = (pageItems st1.dir).length := by rw [hst1Items, List.length_take, hxsLen]; dsimp only [st1]; omega
  have har2 : st2.arity = (pageItems st2.dir).length := by rw [hst2Items, List.length_drop, hxsLen]
  have hchLiveQ : ∀ e0 ∈ pageItems q, nodeId h e0.data ∈ liveNodes := fun e0 he0 => by
    have hpm := hqPermItems.mem_iff.mp he0
    rw [← List.mem_toFinset, hm.liveEq, Finset.mem_union]
    rcases List.mem_append.mp hpm with hSib | hAB
    · left; obtain ⟨fr, hfr, heFr⟩ := List.mem_flatMap.mp hSib
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
        (List.mem_flatMap.mpr ⟨fr, hfr, List.mem_flatMap.mpr ⟨e0, heFr, nodeId_mem_treeNodes h e0.data⟩⟩)))
    · right; simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
      rcases hAB with rfl | rfl
      · rw [entry_data_eq]; exact List.mem_toFinset.mpr (List.mem_append_left _ (nodeId_mem_treeNodes h a))
      · rw [entry_data_eq]; exact List.mem_toFinset.mpr (List.mem_append_right _ (nodeId_mem_treeNodes h bChild))
  have hchLive1 : ∀ e0 ∈ pageItems st1.dir, nodeId h e0.data ∈ liveNodes := fun e0 he0 =>
    hchLiveQ e0 (hst12App ▸ List.mem_append_left _ he0)
  have hchLive2 : ∀ e0 ∈ pageItems st2.dir, nodeId h e0.data ∈ liveNodes := fun e0 he0 =>
    hchLiveQ e0 (hst12App ▸ List.mem_append_right _ he0)
  obtain ⟨rUrow, hrURd, _, _, _, _, _, hrU7, _, _, _⟩ := hnU.hdr
  obtain ⟨_, _, _, hrestNode3, _, _, _, _⟩ := hm.inv.split_nodePage huLive hpgSubU
  have hrUInRest : addr u ∈ ownedRest := Finmap.mem_of_lookup_eq_some ((hrestNode3 u huLive).1.trans hrURd)
  have hrURdS : s.heap.lookup (addr u) = some rUrow := by
    have hnotP1 : addr u ∉ pg1 := fun m => hdisP1_Rest _ m hrUInRest
    rw [hsHeap1, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hrUInRest)),
      Finmap.lookup_union_right hnotP1, (hrestNode3 u huLive).1, hrURd]
  let s1 := ((((((s.put (nR S 0) (.ptr r1)).put (nR S 1) ar1W).put (nR S 7) (.ptr r2)).put
    (nR S 8) ar2W).put (nR S 12) (.scalar ((st.arity + 1 - g : ℕ) : ℝ))).put (nR S 2) (.scalar (g : ℝ)))
  have hev1 : (ops [.assignment (.copy (embRep S (pR 0)) (nR S 0)),
           .assignment (.copy (embRep S (pR 2)) (nR S 1)),
           .assignment (.copy (embRep S (pR 1)) (nR S 7)),
           .assignment (.copy (embRep S (pR 3)) (nR S 8)),
           .read (nR S 15) 7 (nR S 12),
           .assignment (.constant 1 (nR S 2)),
           .assignment (.arithmetic .add (nR S 12) (nR S 2) (nR S 12)),
           .assignment (.arithmetic .sub (nR S 12) (nR S 9) (nR S 12)),
           .assignment (.copy (nR S 9) (nR S 2))] : Script (NavRegs S) 12).exec s = some s1 := by
    have hsub : ((st.arity : ℝ) + 1) - (g : ℝ) = ((st.arity + 1 - g : ℕ) : ℝ) := by
      have hgLe : g ≤ st.arity + 1 := by omega
      rw [Nat.cast_sub hgLe, Nat.cast_add, Nat.cast_one]
    have hne1 : embRep S (pR 2) ≠ nR S 0 := (nR_ne_embRep S 0 (pR 2)).symm
    have hne2 : embRep S (pR 1) ≠ nR S 1 := (nR_ne_embRep S 1 (pR 1)).symm
    have hne3 : embRep S (pR 1) ≠ nR S 0 := (nR_ne_embRep S 0 (pR 1)).symm
    have hne4 : embRep S (pR 3) ≠ nR S 7 := (nR_ne_embRep S 7 (pR 3)).symm
    have hne5 : embRep S (pR 3) ≠ nR S 1 := (nR_ne_embRep S 1 (pR 3)).symm
    have hne6 : embRep S (pR 3) ≠ nR S 0 := (nR_ne_embRep S 0 (pR 3)).symm
    simp only [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put]
    simp [re0, re1, re2, re3, r9, r15, hrURdS, hrU7, nR_eq_iff, hne1, hne2, hne3, hne4, hne5, hne6, hsub]
    cases s; simp only [s1, Store.put, PointerMachine.Store.mk.injEq, and_true]; funext k
    by_cases hk2 : k = nR S 2; · subst hk2; simp
    by_cases hk12 : k = nR S 12; · subst hk12; simp [nR_eq_iff]
    by_cases hk8 : k = nR S 8; · subst hk8; simp [nR_eq_iff]
    by_cases hk7 : k = nR S 7; · subst hk7; simp [nR_eq_iff]
    by_cases hk1 : k = nR S 1; · subst hk1; simp [nR_eq_iff]
    by_cases hk0 : k = nR S 0; · subst hk0; simp [nR_eq_iff]
    simp [hk2, hk12, hk8, hk7, hk1, hk0]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Keep : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have hne : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 7 ∧ k ≠ 8 ∧ k ≠ 12 := by
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [s1, Store.put, nR_eq_iff, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
  obtain ⟨s2, owned1, w2, step2, hw2, hs2h, hdisO1_EF1, hs2Sz, hO1Keys, hst1, hiso1, hnf1Eq,
      hnodeU1, hpg1Sub, hownUnchanged1, hs2Keep⟩ :=
    safe_updateUHeaderAndExt_runs S (arity1 := g) (p1 := st1.dir) (stOld := st) s1
      hm.inv hiso huLive hnU hpgSubU hsHeap1 hdisP1_Rest hdisP1EF1 hdisRestEF1 hpg1At hchLive1
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put])
      ((hs1Keep 15 (by simp)).trans r15)
  have hdisP2_O1 : pg2.Disjoint owned1 := rows_disj_symm (rows_disj_union_right.mp hdisO1_EF1).1
  have hdisO1_BF : owned1.Disjoint baseFrame := (rows_disj_union_right.mp hdisO1_EF1).2
  let ownedMid : Rows 12 := pg2 ∪ owned1
  have hdisMid_BF : ownedMid.Disjoint baseFrame := rows_disj_union_left.mpr ⟨hdisP2BF, hdisO1_BF⟩
  have hs2HeapMid : s2.heap = ownedMid ∪ baseFrame := by
    rw [hs2h]
    apply Finmap.ext_lookup; intro x
    by_cases h2 : x ∈ pg2
    · have hn1 : x ∉ owned1 := fun m => hdisP2_O1 x h2 m
      rw [Finmap.lookup_union_right hn1, Finmap.lookup_union_left h2,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h2)), Finmap.lookup_union_left h2]
    · by_cases h1 : x ∈ owned1
      · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr h1)),
          Finmap.lookup_union_right h2]
      · have hnm : x ∉ ownedMid := fun m => (Finmap.mem_union.mp m).elim h2 h1
        rw [Finmap.lookup_union_right h1, Finmap.lookup_union_right h2, Finmap.lookup_union_right hnm]
  have hpg2DisFl : Disjoint pg2.keys (fleetKeys resSet slot) :=
    Finset.disjoint_left.mpr fun x h1 h2 => hdisP2_O1 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (hst1.bkt.fleet.keys_sub h2))
  have hbktMid : SafeBuckets S c e addr point ownedMid resSet slot db := by
    refine SafeBuckets.absorb_nonFleet hst1.bkt hdisP2_O1 (fun j row rd fk a0 hf => .inl ?_)
    have htkNF : tickets.keys ⊆ owned1.keys \ fleetKeys resSet slot := by
      rw [hst1.ownedPartition]; exact Finset.subset_union_left
    have hchNF : ∀ e0 ∈ pageItems st2.dir, addr (nodeId h e0.data) ∈ owned1.keys \ fleetKeys resSet slot := fun e0 he0 => by
      rw [hst1.ownedPartition]
      exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨nodeId h e0.data, List.mem_toFinset.mpr (hchLive2 e0 he0), by simp [nodeOwnKeys]⟩)))
    exact pageAt12_closed6 hpg2At htkNF hchNF hpg2DisFl j row rd fk a0 hf
  obtain ⟨r2Row, lo2, hi2, hr2Rd, hr2_4, hr2_5, _, _, hkoLo2, hkoHi2⟩ := hpg2At.tree.extrema
  have hr2InS2 : s2.heap.lookup r2 = some r2Row := by
    have hmem : r2 ∈ pg2 := Finmap.mem_of_lookup_eq_some hr2Rd
    rw [hs2HeapMid, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hmem)), Finmap.lookup_union_left hmem, hr2Rd]
  have hs2_7 : s2.reg (nR S 7) = .ptr r2 :=
    (hs2Keep 7 (.inr ⟨by decide, by decide⟩)).trans (by simp [s1, Store.put, nR_eq_iff])
  have hs2_8 : s2.reg (nR S 8) = ar2W :=
    (hs2Keep 8 (.inr ⟨by decide, by decide⟩)).trans (by simp [s1, Store.put, nR_eq_iff])
  have hs2_12 : s2.reg (nR S 12) = .scalar ((st.arity + 1 - g : ℕ) : ℝ) :=
    (hs2Keep 12 (.inr ⟨by decide, by decide⟩)).trans (by simp [s1, Store.put, nR_eq_iff])
  let s3 := ((((s2.put (nR S 0) (.ptr lo2)).put (nR S 1) (.ptr hi2)).put (nR S 2) (.ptr r2)).put
    (nR S 3) ar2W).put (nR S 4) (.scalar ((st.arity + 1 - g : ℕ) : ℝ))
  have hev3 : (ops [.read (nR S 7) 4 (nR S 0),
           .read (nR S 7) 5 (nR S 1),
           .assignment (.copy (nR S 7) (nR S 2)),
           .assignment (.copy (nR S 8) (nR S 3)),
           .assignment (.copy (nR S 12) (nR S 4))] : Script (NavRegs S) 12).exec s2 = some s3 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_7, hs2_8, hs2_12,
      hr2InS2, hr2_4, hr2_5, nR_eq_iff, s3]
  have step3 := ((ops _).sound (nR S 17) hev3).1
  have hs3Keep : ∀ k : Fin 20, 5 ≤ k.val → s3.reg (nR S k) = s2.reg (nR S k) := fun k hk => by
    have h0 : k ≠ 0 := fun e => by subst e; omega
    have h1 : k ≠ 1 := fun e => by subst e; omega
    have h2 : k ≠ 2 := fun e => by subst e; omega
    have h3 : k ≠ 3 := fun e => by subst e; omega
    have h4 : k ≠ 4 := fun e => by subst e; omega
    simp [s3, Store.put, nR_eq_iff, h0, h1, h2, h3, h4]
  let sib := fresh
  have hsibNotLive : sib ∉ liveNodes := fun hm0 => by have := (hm.liveFresh sib hm0).1; dsimp only [sib] at this; omega
  have hsibFresh : Incidence.Ref.head sib ∉ c.nodes.live := fun hm0 => hsibNotLive ((hst1.liveHeads sib).mp hm0)
  have hsibEmpty : db.heaps sib = SecondaryStore.empty hp.toVerticalHeap := hst1.freshEmpty sib hsibNotLive
  have htkSubMid : ∀ j row, tickets.lookup j = some row → ownedMid.lookup j = some row := fun j row rd => by
    have h1 := hst1.ticketsSub j row rd
    rw [Finmap.lookup_union_right (fun hm0 => hdisP2_O1 j hm0 (Finmap.mem_of_lookup_eq_some h1)), h1]
  have hlo2S3 : KeyOwned12 tickets s3.heap lo2 st2.dir.low := by
    have ⟨_, rd, _⟩ := hkoLo2
    exact hkoLo2.mono (by change s2.heap.lookup lo2 = _; rw [hs2HeapMid,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)])
  have hhi2S3 : KeyOwned12 tickets s3.heap hi2 st2.dir.high := by
    have ⟨_, rd, _⟩ := hkoHi2
    exact hkoHi2.mono (by change s2.heap.lookup hi2 = _; rw [hs2HeapMid,
      Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_of_lookup_eq_some rd))),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd)])
  have hr2InMidNF : ∀ a0, (.ptr r2 : Word) = .ptr a0 → a0 ∈ ownedMid.keys \ fleetKeys resSet slot := fun a0 h0 => by
    cases h0
    have hmem : r2 ∈ pg2.keys := Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hr2Rd)
    exact Finset.mem_sdiff.mpr ⟨by rw [Finmap.keys_union]; exact Finset.mem_union_left _ hmem,
      Finset.disjoint_left.mp hpg2DisFl hmem⟩
  have har2InMidNF : ∀ a0, ar2W = .ptr a0 → a0 ∈ ownedMid.keys \ fleetKeys resSet slot := fun a0 h0 => by
    rw [hpg2At.head] at h0
    cases ha2 : a2 with
    | nil => simp [Arena.front, ha2] at h0
    | cons x2 xs2 =>
      simp [Arena.front, ha2] at h0; subst h0
      have hmem : x2 ∈ pg2.keys := hpg2At.keys ▸ by simp [ha2]
      exact Finset.mem_sdiff.mpr ⟨by rw [Finmap.keys_union]; exact Finset.mem_union_left _ hmem,
        Finset.disjoint_left.mp hpg2DisFl hmem⟩
  obtain ⟨s4, c', rSib, loESib, hiESib, aHdr, ownedR, regRows, owned', w4, run4, hw4, hs4h, hdisO'_BF,
      hrNotMid, hloNotMid, hhiNotMid, hrNeLo, hrNeHi, hloNeHi, hownRKeys, hownRDisMid, haNeR, haNeLo, haNeHi,
      hregDisMid, hregDisOR, hrNotReg, hloNotReg, hhiNotReg, hc'Live, hc'Stable, hregCells, hown'Keys,
      hown'Old, hnodeSib, hr10, hbkt', hnf4, hcap4, hcred4, hs4_5, hs4_6, _, _, hs4Keep, hregCl6⟩ :=
    safe_allocDirNode_runs S (loExt := loExt) (hiExt := hiExt) (u := sib) (arity := st.arity + 1 - g)
      (dirW := .ptr r2) (pgArW := ar2W) (nodeArW := nodeArW)
      s3 hs2HeapMid hdisMid_BF hbktMid htkSubMid hst1.ticketsDisjFleet hsibFresh hsibEmpty hlo2S3 hhi2S3
      hr2InMidNF har2InMidNF
      (by simp [s3, Store.put, nR_eq_iff])
      (by simp [s3, Store.put, nR_eq_iff])
      (by simp [s3, Store.put, nR_eq_iff])
      (by simp [s3, Store.put, nR_eq_iff])
      (by simp [s3, Store.put])
      ((hs3Keep 5 (by decide)).trans ((hs2Keep 5 (.inr ⟨by decide, by decide⟩)).trans ((hs1Keep 5 (by simp)).trans r5)))
  let newSlot1 : PageSlot := ⟨pg1, r1, ar1W, a1⟩
  let newSlot2 : PageSlot := ⟨pg2, r2, ar2W, a2⟩
  let addr' := Function.update addr sib rSib
  let loExt' := Function.update loExt sib loESib
  let hiExt' := Function.update hiExt sib hiESib
  let pgSlot1 := Function.update pgSlot u newSlot1
  let pgSlot' := Function.update pgSlot1 sib newSlot2
  let resSet' := insert rSib resSet
  let slot' := Function.update slot rSib ⟨aHdr, S.emptyState, ownedR⟩
  have hst' := SafeStruct.add_node hst1 newSlot2 rfl hsibNotLive hdisP2_O1
    hrNotMid hloNotMid hhiNotMid hrNeLo hrNeHi hloNeHi hownRKeys hownRDisMid haNeR haNeLo haNeHi
    hregDisMid hregDisOR hrNotReg hloNotReg hhiNotReg hc'Live hc'Stable hregCells hown'Keys
    hown'Old hr10 hbkt'
  have hiso' : PagesIsolated addr' pgSlot' owned' resSet' slot' (sib :: liveNodes) := by
    refine PagesIsolated.safe_of_add_node newSlot2 rfl hst1 hiso1 hsibNotLive hdisP2_O1
      hrNotMid hloNotMid hhiNotMid hownRKeys hownRDisMid hregDisMid hown'Keys hown'Old
      hnodeSib hbkt' hregCl6
      (fun a0 h0 => by cases h0; exact Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some hr2Rd))
      (fun a0 h0 => by
        rw [hpg2At.head] at h0
        cases ha2 : a2 with
        | nil => simp [Arena.front, ha2] at h0
        | cons x2 xs2 => simp [Arena.front, ha2] at h0; subst h0; exact hpg2At.keys ▸ by simp [ha2])
      (fun j row rd fk a0 hf => ?_)
    have hf10 : row (Fin.castAdd 2 (Fin.castAdd 4 fk)) = .ptr a0 := by
      have : Fin.castAdd 2 (Fin.castAdd 4 fk) = Fin.castAdd 6 fk := Fin.ext rfl
      rwa [this]
    rcases hpg2At.tree.closed09 j (hpg2At.keys ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
        row rd (Fin.castAdd 4 fk) a0 hf10 with h1 | h2 | ⟨e0, he0, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hpg2At.keys.symm ▸ h1))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ h2)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem addr (List.mem_toFinset.mpr (hchLive2 e0 he0)))
  have hnfMid : nonFleet ownedMid resSet slot = nonFleet owned1 resSet slot + pg2.keys.card := by
    unfold nonFleet ownedMid
    rw [Finmap.keys_union, Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hpg2DisFl,
      Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun x h1 h2 =>
        hdisP2_O1 x (Finmap.mem_keys.mp h1) (Finmap.mem_keys.mp (Finset.mem_sdiff.mp h2).1))]
    omega
  have hnf' : nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 10 := by
    have hcU := pageAt12_card_eq hpgAtU
    have hc1 := pageAt12_card_eq hpg1At
    have hc2 := pageAt12_card_eq hpg2At
    change pg1.keys.card + 5 = 8 * (pageItems st1.dir).length at hc1
    change pg2.keys.card + 5 = 8 * (pageItems st2.dir).length at hc2
    rw [← harU] at hcU; rw [← har1] at hc1; rw [← har2] at hc2
    dsimp only [st1, st2, resSet', slot'] at hc1 hc2 hnf4 ⊢
    omega
  have hown'OfO1 : ∀ j ∈ owned1.keys, owned'.lookup j = owned1.lookup j := fun j hj => by
    have h1 := hown'Old j (by rw [Finmap.keys_union]; exact Finset.mem_union_right _ hj)
    rw [h1, Finmap.lookup_union_right (fun hm0 => hdisP2_O1 j hm0 (Finmap.mem_keys.mp hj))]
  have hown'OfPg2 : ∀ j row, pg2.lookup j = some row → owned'.lookup j = some row := fun j row rd => by
    have hmem : j ∈ pg2 := Finmap.mem_of_lookup_eq_some rd
    have h1 := hown'Old j (by rw [Finmap.keys_union]; exact Finset.mem_union_left _ (Finmap.mem_keys.mpr hmem))
    rw [h1, Finmap.lookup_union_left hmem, rd]
  have hownUnchanged' : ∀ v ∈ liveNodes, v ≠ u →
      owned'.lookup (addr v) = owned.lookup (addr v) ∧
      owned'.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned'.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned'.lookup i = owned.lookup i := fun v hv hvu => by
    have h1 := hownUnchanged1 v hv hvu
    have hmO1 : ∀ a0 ∈ nodeOwnKeys addr loExt hiExt pgSlot1 v, a0 ∈ owned1.keys := fun a0 ha0 =>
      (Finset.mem_sdiff.mp (hst1.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha0⟩))))).1
    have hpgEqV : pgSlot1 v = pgSlot v := Function.update_of_ne hvu ..
    refine ⟨(hown'OfO1 _ (hmO1 _ (by simp [nodeOwnKeys]))).trans h1.1,
      (hown'OfO1 _ (hmO1 _ (by simp [nodeOwnKeys]))).trans h1.2.1,
      (hown'OfO1 _ (hmO1 _ (by simp [nodeOwnKeys]))).trans h1.2.2.1,
      fun i hi => (hown'OfO1 i (hmO1 i (Finset.mem_union_right _ (hpgEqV.symm ▸ hi)))).trans (h1.2.2.2 i hi)⟩
  have hneSibLive : ∀ v ∈ liveNodes, v ≠ sib := fun v hv eq => hsibNotLive (eq ▸ hv)
  have huNeSib : u ≠ sib := hneSibLive u huLive
  have hdisR_O' : restStkRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp hdisO'_BF).1
  have hdisE_O' : evRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO'_BF).2).1
  have hdisO'_F : owned'.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO'_BF).2).2
  have hs4HeapEq : s4.heap = restStkRows ∪ (evRows ∪ (owned' ∪ frame)) := by
    rw [hs4h]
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
  have hs4KeepS : ∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      s4.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have h1 : k.val ≤ 4 ∨ 9 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h2 : k ≠ 17 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h3 : 5 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact (hs4Keep k h1 h2).trans ((hs3Keep k h3).trans
      ((hs2Keep k (.inr ⟨h3, h2⟩)).trans (hs1Keep k (by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp))))
  have houtNd := List.nodup_cons.mp hm.outsideNd
  have huNotSibsUp : u ∉ focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++ up.outsideNodes :=
    houtNd.1
  have hndSibsUp := List.nodup_append.mp houtNd.2
  have hneU_up : ∀ v ∈ up.outsideNodes, v ≠ u := fun v hv eq => huNotSibsUp (List.mem_append_right _ (eq ▸ hv))
  have hneU_sib : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ∀ v ∈ treeNodes h ch.data, v ≠ u := fun f hf ch hch v hv eq =>
    huNotSibsUp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, eq ▸ hv⟩⟩))
  have hneU_g : ∀ v ∈ growthNodes h (.two a bChild), v ≠ u := fun v hv eq =>
    Finset.disjoint_left.mp hm.liveDisj (List.mem_toFinset.mpr huOut) (List.mem_toFinset.mpr (eq ▸ hv))
  have hlive_up : ∀ v ∈ up.outsideNodes, v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hv))))
  have hlive_sib : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ∀ v ∈ treeNodes h ch.data, v ∈ liveNodes := fun f hf ch hch v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, hv⟩⟩)))))
  have hlive_g : ∀ v ∈ growthNodes h (.two a bChild), v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hv))
  have hnodeU' : NodeAt12 c' addr' loExt' hiExt' tickets owned' u (.ptr r1) ar1W g st1.dir.low st1.dir.high := by
    have hlocU : c'.nodes.address (.head u) = c.nodes.address (.head u) :=
      hc'Stable none (.head u) ((hst1.liveHeads u).mpr huLive)
    obtain ⟨rRow, rd, r0, r3, r4, r5', r6', r7, r8, r9', r11⟩ := hnodeU1.hdr
    have hloM : loExt u ∈ owned1.keys := by obtain ⟨_, rd0, _⟩ := hnodeU1.loKey; exact Finmap.mem_of_lookup_eq_some rd0
    have hhiM : hiExt u ∈ owned1.keys := by obtain ⟨_, rd0, _⟩ := hnodeU1.hiKey; exact Finmap.mem_of_lookup_eq_some rd0
    refine ⟨⟨rRow, by rw [show addr' u = addr u from Function.update_of_ne huNeSib ..]; exact (hown'OfO1 _ (Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))).trans rd,
      r0, r3, r4, by simp [loExt', huNeSib, r5'], by simp [hiExt', huNeSib, r6'], r7,
      by rw [hlocU]; exact r8, r9', r11⟩,
      by simp only [loExt', Function.update_of_ne huNeSib]; exact hnodeU1.loKey.mono (hown'OfO1 _ hloM),
      by simp only [hiExt', Function.update_of_ne huNeSib]; exact hnodeU1.hiKey.mono (hown'OfO1 _ hhiM),
      by simp [loExt', hiExt', huNeSib, hnodeU1.loNeHi],
      by simp [loExt', addr', huNeSib, hnodeU1.loNeAddr],
      by simp [hiExt', addr', huNeSib, hnodeU1.hiNeAddr]⟩
  let extents' := RecordKeys.publish extents ws1
  have hb'Eq : b' = ⟨.two (u, st1) (sib, st2), ⟨u, sib, up.parentOf rootPar, st1.dir.high, st2.dir.low, h + 1⟩ :: evs, sib + 1⟩ := rfl
  have hpubEq : extents' = Function.update (Function.update extents sib (RecordKeys.self (h + 1) (sib, st2))) u
      (RecordKeys.self (h + 1) (u, st1)) := rfl
  have hancUp' : AscentNodesOk c' addr' loExt' hiExt' pgSlot' tag tickets owned' extents' up :=
    hancUp.mono
      (fun v hv => hc'Stable none (.head v) ((hst1.liveHeads v).mpr (hlive_up v hv)))
      (fun v hv => Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..)
      (Function.update_of_ne huNeSib ..)
      (fun v hv => Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..)
      (fun v hv => Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..)
      (fun v hv => (Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..).trans
        (Function.update_of_ne (hneU_up v hv) ..))
      (fun v hv => by rw [hpubEq, Function.update_of_ne (hneU_up v hv), Function.update_of_ne (hneSibLive v (hlive_up v hv))])
      (fun v hv => hownUnchanged' v (hlive_up v hv) (hneU_up v hv))
  have hastkUp' : AscentStack addr' pgSlot' tickets restStkRows (s4.reg (nR S 11)) up := by
    rw [hs4KeepS 11 (by simp)]
    exact hastkUp.congr_nodes
      (fun v hv => Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..)
      (Function.update_of_ne huNeSib ..)
      (fun v hv => (Function.update_of_ne (hneSibLive v (hlive_up v hv)) ..).trans
        (Function.update_of_ne (hneU_up v hv) ..))
  have hevQ4 : EventQueue c' loExt' hiExt' evRows false (s4.reg (nR S 16)) (s4.reg (nR S 14)) evs.reverse evAddrs := by
    rw [hs4KeepS 16 (by simp), hs4KeepS 14 (by simp)]
    refine hevQ.mono_dir (fun ev hev => ?_) (fun ev hev => ?_) (fun ev hev => ?_)
    · obtain ⟨ho, hs, hp, _, _, _, _⟩ := hevsOk ev hev
      have hpL : ev.parent ∈ liveNodes := hp.elim id (fun h => by cases h.1)
      exact ⟨hc'Stable none (.head ev.old) ((hst1.liveHeads _).mpr (hlive_g _ ho)),
        hc'Stable none (.head ev.sibling) ((hst1.liveHeads _).mpr (hlive_g _ hs)),
        fun _ => hc'Stable none (.head ev.parent) ((hst1.liveHeads _).mpr hpL)⟩
    · exact Function.update_of_ne (hneSibLive _ (hlive_g _ (hevsOk ev hev).1)) ..
    · exact Function.update_of_ne (hneSibLive _ (hlive_g _ (hevsOk ev hev).2.1)) ..
  let evNew : RecordKeys.Event := ⟨u, sib, up.parentOf rootPar, st1.dir.high, st2.dir.low, h + 1⟩
  obtain ⟨s5, evRows', pNew, w5, step5, hw5, hs5h, hdisR_E', hdisE'_O', hdisE'_F,
      hevKeys', hevNd', hevQ5, hs5Keep⟩ :=
    enqueueEvent_runs S (up := up) (evNew := evNew) (rootPar := rootPar) s4
      hs4HeapEq hdisR_E hdisR_O' hdisR_F hdisE_O' hdisE_F hevKeys hevNd hevQ4 hastkUp' hancUp'
      hnodeU' hnodeSib rfl rfl rfl
      (by simp [addr', hs4_6])
      (by rw [hs4KeepS 15 (by simp), r15]; simp [addr', huNeSib])
      ((hs4KeepS 19 (by simp)).trans r19)
  have hs5_15 : s5.reg (nR S 15) = .ptr (addr' u) := by
    rw [hs5Keep 15 (by simp), hs4KeepS 15 (by simp), r15]; simp [addr', huNeSib]
  have hs5_6 : s5.reg (nR S 6) = .ptr (addr' sib) := by
    rw [hs5Keep 6 (by simp), hs4_6]; simp [addr']
  let t := (s5.put (nR S 12) (.ptr (addr' u))).put (nR S 13) (.ptr (addr' sib))
  have hev6 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
        .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).exec s5 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs5_15, hs5_6, nR_eq_iff, t]
  have step6 := ((ops _).sound (nR S 17) hev6).1
  have hfull := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2
    (Routine.seq_runs (nR S 17) step3
    (Routine.seq_runs (nR S 17) run4
    (Routine.seq_runs (nR S 17) step5 step6))))
  have hfsVal := pageValidKeys_close_frames focus.path (.tip focus.entry) (hclose.symm ▸ hvalU)
  have hqVal : pageValidKeys tag q :=
    pageValidKeys_close focus.path _ (pageValidKeys_link (treeValidKeys_entry hvalA) (treeValidKeys_entry hvalB))
      (fun f hf => by cases f with | left r => exact hfsVal _ hf | right l => exact hfsVal _ hf)
  have hchTreeLift : ∀ ch ∈ pageItems q,
      ch.lo = (RecordKeys.entry h ch.data).lo ∧ ch.hi = (RecordKeys.entry h ch.data).hi ∧
      treePageLinked h ch.data ∧ treeValidKeys tag h ch.data ∧
      TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' extents' h ch.data := fun ch hch => by
    rcases List.mem_append.mp (hqPermItems.mem_iff.mp hch) with hSib | hAB
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib
      obtain ⟨h1, h2, h3, h4, htCh⟩ := hsibsU f hf ch hchF
      refine ⟨h1, h2, h3, h4, treeAt12_congr_full htCh
        (fun v hv => hc'Stable none (.head v) ((hst1.liveHeads v).mpr (hlive_sib f hf ch hchF v hv)))
        (fun v hv => Function.update_of_ne (hneSibLive v (hlive_sib f hf ch hchF v hv)) ..)
        (fun v hv => Function.update_of_ne (hneSibLive v (hlive_sib f hf ch hchF v hv)) ..)
        (fun v hv => Function.update_of_ne (hneSibLive v (hlive_sib f hf ch hchF v hv)) ..)
        (fun v hv => (Function.update_of_ne (hneSibLive v (hlive_sib f hf ch hchF v hv)) ..).trans
          (Function.update_of_ne (hneU_sib f hf ch hchF v hv) ..))
        (fun v hv => by rw [hpubEq, Function.update_of_ne (hneU_sib f hf ch hchF v hv),
            Function.update_of_ne (hneSibLive v (hlive_sib f hf ch hchF v hv))])
        (fun v hv => hownUnchanged' v (hlive_sib f hf ch hchF v hv) (hneU_sib f hf ch hchF v hv))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
      rcases hAB with rfl | rfl
      · refine ⟨by cases h <;> rfl, by cases h <;> rfl, by rw [entry_data_eq]; exact hlnkA,
          by rw [entry_data_eq]; exact hvalA, ?_⟩
        rw [entry_data_eq]
        exact treeAt12_congr_full htA
          (fun v hv => hc'Stable none (.head v) ((hst1.liveHeads v).mpr (hlive_g v (List.mem_append_left _ hv))))
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_left _ hv))) ..)
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_left _ hv))) ..)
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_left _ hv))) ..)
          (fun v hv => (Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_left _ hv))) ..).trans
            (Function.update_of_ne (hneU_g v (List.mem_append_left _ hv)) ..))
          (fun v hv => by rw [hpubEq, Function.update_of_ne (hneU_g v (List.mem_append_left _ hv)),
              Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_left _ hv)))])
          (fun v hv => hownUnchanged' v (hlive_g v (List.mem_append_left _ hv)) (hneU_g v (List.mem_append_left _ hv)))
      · refine ⟨by cases h <;> rfl, by cases h <;> rfl, by rw [entry_data_eq]; exact hlnkB,
          by rw [entry_data_eq]; exact hvalB, ?_⟩
        rw [entry_data_eq]
        exact treeAt12_congr_full htB
          (fun v hv => hc'Stable none (.head v) ((hst1.liveHeads v).mpr (hlive_g v (List.mem_append_right _ hv))))
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_right _ hv))) ..)
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_right _ hv))) ..)
          (fun v hv => Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_right _ hv))) ..)
          (fun v hv => (Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_right _ hv))) ..).trans
            (Function.update_of_ne (hneU_g v (List.mem_append_right _ hv)) ..))
          (fun v hv => by rw [hpubEq, Function.update_of_ne (hneU_g v (List.mem_append_right _ hv)),
              Function.update_of_ne (hneSibLive v (hlive_g v (List.mem_append_right _ hv)))])
          (fun v hv => hownUnchanged' v (hlive_g v (List.mem_append_right _ hv)) (hneU_g v (List.mem_append_right _ hv)))
  have hpg1At' : PageAt12 (fun ch => addr' (nodeId h ch)) tickets pg1 st1.dir r1 ar1W a1 :=
    pageAt12_congr_childAddr hpg1At (fun e0 he0 => (Function.update_of_ne (hneSibLive _ (hchLive1 e0 he0)) ..).symm)
  have hpg2At' : PageAt12 (fun ch => addr' (nodeId h ch)) tickets pg2 st2.dir r2 ar2W a2 :=
    pageAt12_congr_childAddr hpg2At (fun e0 he0 => (Function.update_of_ne (hneSibLive _ (hchLive2 e0 he0)) ..).symm)
  have htreeU' : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' extents' (h + 1) (u, st1) := by
    refine ⟨by simpa [pgSlot', pgSlot1, huNeSib, newSlot1] using hnodeU', har1,
      by rw [hpubEq, Function.update_self],
      by simp only [pgSlot', Function.update_of_ne huNeSib, pgSlot1, Function.update_self, newSlot1]; exact hpg1At',
      fun i row rd => by
        simp only [pgSlot', Function.update_of_ne huNeSib, pgSlot1, Function.update_self, newSlot1] at rd
        have h1 := hpg1Sub i row rd
        exact (hown'OfO1 i (Finmap.mem_of_lookup_eq_some h1)).trans h1,
      fun ch hch => by
        obtain ⟨h1, h2, _, _, h5⟩ := hchTreeLift ch (hst12App ▸ List.mem_append_left _ hch)
        exact ⟨h1, h2, h5⟩⟩
  have htreeSib' : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' extents' (h + 1) (sib, st2) := by
    refine ⟨by simpa [pgSlot', newSlot2] using hnodeSib, har2,
      by rw [hpubEq, Function.update_of_ne huNeSib.symm, Function.update_self],
      by simp only [pgSlot', Function.update_self, newSlot2]; exact hpg2At',
      fun i row rd => by
        simp only [pgSlot', Function.update_self, newSlot2] at rd
        exact hown'OfPg2 i row rd,
      fun ch hch => by
        obtain ⟨h1, h2, _, _, h5⟩ := hchTreeLift ch (hst12App ▸ List.mem_append_right _ hch)
        exact ⟨h1, h2, h5⟩⟩
  have hlnkU' : treePageLinked (h + 1) (u, st1) :=
    ⟨pageLinked_build _ _, fun ch hch => (hchTreeLift ch (hst12App ▸ List.mem_append_left _ hch)).2.2.1⟩
  have hlnkSib' : treePageLinked (h + 1) (sib, st2) :=
    ⟨pageLinked_build _ _, fun ch hch => (hchTreeLift ch (hst12App ▸ List.mem_append_right _ hch)).2.2.1⟩
  have hvalU' : treeValidKeys tag (h + 1) (u, st1) :=
    ⟨pageValidKeys_build _ _ (treeValidKeys_entry hvalA) (fun e0 he0 =>
        pageValidKeys_items hqVal e0 (hst12App ▸ List.mem_append_left _ (hst1Items.symm ▸ he0))),
      fun ch hch => (hchTreeLift ch (hst12App ▸ List.mem_append_left _ hch)).2.2.2.1⟩
  have hvalSib' : treeValidKeys tag (h + 1) (sib, st2) :=
    ⟨pageValidKeys_build _ _ (treeValidKeys_entry hvalB) (fun e0 he0 =>
        pageValidKeys_items hqVal e0 (hst12App ▸ List.mem_append_right _ (hst2Items.symm ▸ he0))),
      fun ch hch => (hchTreeLift ch (hst12App ▸ List.mem_append_right _ hch)).2.2.2.1⟩
  have hgrowPerm : (growthNodes (h + 1) b'.result).Perm
      (u :: sib :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++
        growthNodes h (.two a bChild))) := by
    rw [hb'Eq]; dsimp only [growthNodes, treeNodes]
    have hswap : (u :: (pageItems st1.dir).flatMap (fun c => treeNodes h c.data) ++
        sib :: (pageItems st2.dir).flatMap (fun c => treeNodes h c.data)).Perm
        (u :: sib :: ((pageItems st1.dir ++ pageItems st2.dir).flatMap (fun c => treeNodes h c.data))) := by
      rw [List.flatMap_append]
      exact List.Perm.cons u List.perm_middle
    have hpm : (pageItems st1.dir ++ pageItems st2.dir).Perm
        (focus.path.flatMap frameItems ++ [RecordKeys.entry h a, RecordKeys.entry h bChild]) := hst12App ▸ hqPermItems
    have hf := hpm.flatMap (f := fun c => treeNodes h c.data)
      (g := fun c => treeNodes h c.data) (fun _ _ => List.Perm.refl _)
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_assoc,
      entry_data_eq] at hf
    rw [List.flatMap_append] at hswap
    exact hswap.trans (List.Perm.cons u (List.Perm.cons sib hf))
  have hgrowthNd' : (growthNodes (h + 1) b'.result).Nodup := by
    rw [hgrowPerm.nodup_iff]
    refine List.nodup_cons.mpr ⟨fun hm0 => ?_, List.nodup_cons.mpr ⟨fun hm1 => ?_,
      List.nodup_append.mpr ⟨hndSibsUp.1, hm.growthNd, fun x hx1 y hy2 eq => ?_⟩⟩⟩
    · rcases List.mem_cons.mp hm0 with hEq | hSG
      · exact huNeSib hEq
      · rcases List.mem_append.mp hSG with h1 | h2
        · exact huNotSibsUp (List.mem_append_left _ h1)
        · exact hneU_g u h2 rfl
    · rcases List.mem_append.mp hm1 with h1 | h2
      · exact hsibNotLive (List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _
          (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ h1)))))
      · exact hsibNotLive (hlive_g sib h2)
    · exact Finset.disjoint_left.mp hm.liveDisj
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hx1)))
        (List.mem_toFinset.mpr (eq ▸ hy2))
  have hliveEq' : (sib :: liveNodes).toFinset = up.outsideNodes.toFinset ∪ (growthNodes (h + 1) b'.result).toFinset := by
    rw [List.toFinset_cons, hm.liveEq]
    ext v; simp only [Finset.mem_insert, Finset.mem_union, List.mem_toFinset, hgrowPerm.mem_iff,
      AscentPath.outsideNodes, List.mem_cons, List.mem_append]
    constructor
    · rintro (rfl | (((rfl | hS) | hU) | hG))
      · exact .inr (.inr (.inl rfl))
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inr (.inl hS)))
      · exact .inl hU
      · exact .inr (.inr (.inr (.inr hG)))
    · rintro (hU | rfl | rfl | hS | hG)
      · exact .inr (.inl (.inr hU))
      · exact .inr (.inl (.inl (.inl rfl)))
      · exact .inl rfl
      · exact .inr (.inl (.inl (.inr hS)))
      · exact .inr (.inr hG)
  have hliveDisj' : Disjoint up.outsideNodes.toFinset (growthNodes (h + 1) b'.result).toFinset := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hvU := List.mem_toFinset.mp hv1
    have hvG := hgrowPerm.mem_iff.mp (List.mem_toFinset.mp hv2)
    rcases List.mem_cons.mp hvG with rfl | h1
    · exact hneU_up v hvU rfl
    · rcases List.mem_cons.mp h1 with rfl | hSG
      · exact hsibNotLive (hlive_up sib hvU)
      · rcases List.mem_append.mp hSG with hS | hG
        · exact hndSibsUp.2.2 v hS v hvU rfl
        · exact Finset.disjoint_left.mp hm.liveDisj
            (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hvU)))
            (List.mem_toFinset.mpr hG)
  have hmid' : SafeMid S c' (Registry.Native.moreExtra e (.head sib))
      addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet' lineSet slot' (.ptr rSib) lineArW (sib :: nodeOrder) lineOrder db bounds
      (sib :: liveNodes) rootPar up b' extents' :=
    ⟨hst', by rw [hb'Eq]; exact ⟨hlnkU', hvalU', htreeU', hlnkSib', hvalSib', htreeSib'⟩,
      hancUp', List.nodup_cons.mpr ⟨hsibNotLive, hm.liveNd⟩, hliveEq', hliveDisj',
      hgrowthNd', hndSibsUp.2.1,
      fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hold
        · have hrl : rootPar < v := hm.rootParLt
          rw [hb'Eq]; exact ⟨by dsimp only; omega, by omega⟩
        · have hlf := hm.liveFresh v hold
          rw [hb'Eq]; exact ⟨by dsimp only [sib] at hlf ⊢; omega, hlf.2⟩,
      by have hrl : rootPar < fresh := hm.rootParLt; rw [hb'Eq]; dsimp only [sib]; omega⟩
  have hevsOk' : EventsOk (sib :: liveNodes) (growthNodes (h + 1) b'.result) rootPar (pathIsTop up)
      loExt' hiExt' tag tickets owned' b'.events.reverse := by
    rw [hb'Eq]; dsimp only; rw [List.reverse_cons]
    intro ev hev
    rcases List.mem_append.mp hev with hOld | hNew
    · obtain ⟨ho, hs, hp, vh, vl, kh, kl⟩ := hevsOk ev hOld
      have hpL : ev.parent ∈ liveNodes := hp.elim id (fun h => by cases h.1)
      refine ⟨hgrowPerm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ho))),
        hgrowPerm.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hs))),
        .inl (List.mem_cons_of_mem _ hpL), vh, vl, ?_, ?_⟩
      · simp only [hiExt', Function.update_of_ne (hneSibLive _ (hlive_g _ ho))]
        exact kh.mono (hownUnchanged' _ (hlive_g _ ho) (hneU_g _ ho)).2.2.1
      · simp only [loExt', Function.update_of_ne (hneSibLive _ (hlive_g _ hs))]
        exact kl.mono (hownUnchanged' _ (hlive_g _ hs) (hneU_g _ hs)).2.1
    · simp only [List.mem_singleton] at hNew; subst hNew
      refine ⟨hgrowPerm.mem_iff.mpr List.mem_cons_self,
        hgrowPerm.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self), ?_,
        pageValidKeys_high hvalU'.1, pageValidKeys_low hvalSib'.1, hnodeU'.hiKey, hnodeSib.loKey⟩
      cases up with
      | top => right; exact ⟨rfl, by simp, rfl⟩
      | step uPar _ _ _ _ _ => left; exact List.mem_cons_of_mem _ (hlive_up uPar List.mem_cons_self)
  have hs1Sz : s1.size = s.size := rfl
  have hs3Sz : s3.size = s.size := hs2Sz.trans hs1Sz
  have hs4Sz : s4.size ≤ s.size + S.spaceC + 9 := by
    have := run4.output_size; rw [hs3Sz] at this; exact this
  have hs5Sz : s5.size ≤ s.size + S.spaceC + 10 := by
    have := step5.output_size; omega
  have hcost1 : (ops [.assignment (.copy (embRep S (pR 0)) (nR S 0)),
           .assignment (.copy (embRep S (pR 2)) (nR S 1)),
           .assignment (.copy (embRep S (pR 1)) (nR S 7)),
           .assignment (.copy (embRep S (pR 3)) (nR S 8)),
           .read (nR S 15) 7 (nR S 12),
           .assignment (.constant 1 (nR S 2)),
           .assignment (.arithmetic .add (nR S 12) (nR S 2) (nR S 12)),
           .assignment (.arithmetic .sub (nR S 12) (nR S 9) (nR S 12)),
           .assignment (.copy (nR S 9) (nR S 2))] : Script (NavRegs S) 12).cost ≤ 18 := by simp [ops, Script.cost]
  have hcost3 : (ops [.read (nR S 7) 4 (nR S 0),
           .read (nR S 7) 5 (nR S 1),
           .assignment (.copy (nR S 7) (nR S 2)),
           .assignment (.copy (nR S 8) (nR S 3)),
           .assignment (.copy (nR S 12) (nR S 4))] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  have hcost6 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
           .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
  have htKeep : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      t.reg (nR S k) = s5.reg (nR S k) := fun k hk => by
    have h12 : k ≠ 12 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h13 : k ≠ 13 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    simp [t, Store.put, nR_eq_iff, h12, h13]
  have ht11 : t.reg (nR S 11) = s4.reg (nR S 11) := (htKeep 11 (by simp)).trans (hs5Keep 11 (by simp))
  refine ⟨t, c', Registry.Native.moreExtra e (.head sib), addr', loExt', hiExt', pgSlot', owned',
    evRows', evAddrs ++ [pNew], resSet', slot', .ptr rSib, sib :: nodeOrder, sib :: liveNodes, _,
    hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩),
    by omega, hs5h, hdisR_E', hdisR_O', hdisE'_O', hdisE'_F, hdisO'_F, hevKeys', hevNd',
    by rw [htKeep 16 (by simp), htKeep 14 (by simp), hb'Eq]; dsimp only; rw [List.reverse_cons]; exact hevQ5,
    hevsOk', hmid', hiso', fun he => moreExtra_nil he _, ht11.symm ▸ hastkUp', hnf', hcap4, hcred4,
    (htKeep 5 (by simp)).trans ((hs5Keep 5 (by simp)).trans hs4_5),
    by simp [t, Store.put, nR_eq_iff], by simp [t, Store.put, sib],
    fun k hk => (htKeep k (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)).trans
      ((hs5Keep k (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)).trans
        (hs4KeepS k (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp)))⟩

end DCH.Unified.Bootstrap.PolyNav
