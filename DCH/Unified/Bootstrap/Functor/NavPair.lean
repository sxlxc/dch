module

public import DCH.Unified.Bootstrap.Functor.NavExtent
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


theorem safe_putAscendTwoNoSplit_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned pg1 restStkRows
      evRows frame resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {rootPar h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)} {focus : RecordKeys.Page.Focus (RecordKeys.Tree h)}
    {hcur : focus.entry.data = cur} {hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir}
    {up : AscentPath (h + 1) (u, st) hRoot tRoot}
    {a bChild : RecordKeys.Tree h} {evs : List RecordKeys.Event} {fresh : ℕ} {extents : ℕ → RecordKeys.Site}
    {r1 : ℕ} {ar1W : Word} {a1 : List ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = pg1 ∪ (restStkRows ∪ (evRows ∪ (dropKeys owned (pgSlot u).rows.keys ∪ frame))))
    (hdisP1_R : pg1.Disjoint restStkRows) (hdisP1_E : pg1.Disjoint evRows)
    (hdisP1_Rest : pg1.Disjoint (dropKeys owned (pgSlot u).rows.keys)) (hdisP1_F : pg1.Disjoint frame)
    (hdisR_O : restStkRows.Disjoint owned) (hdisE_O : evRows.Disjoint owned) (hdisOF : owned.Disjoint frame)
    (hm : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (.step u st focus hcur hclose up) ⟨.two a bChild, evs, fresh⟩ extents)
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (hevsOk : EventsOk liveNodes (growthNodes h (.two a bChild)) rootPar false loExt hiExt tag tickets owned evs.reverse)
    (hpg1At : PageAt12 (fun ch => addr (nodeId h ch)) tickets pg1
      (RecordKeys.Page.build (RecordKeys.entry h a)
        (RecordKeys.Page.collect (RecordKeys.Page.close focus.path
          (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret []).ret).ret
      r1 ar1W a1)
    (re0 : s.reg (embRep S (pR 0)) = .ptr r1)
    (re2 : s.reg (embRep S (pR 2)) = ar1W)
    (r15 : s.reg (nR S 15) = .ptr (addr u)) :
    let q := (RecordKeys.Page.close focus.path
      (RecordKeys.Page.link (.tip (RecordKeys.entry h a)) (.tip (RecordKeys.entry h bChild)))).ret
    let st1 : RecordKeys.Store (RecordKeys.Tree h) :=
      ⟨st.arity + 1, (RecordKeys.Page.build (RecordKeys.entry h a) (RecordKeys.Page.collect q []).ret).ret⟩
    let b' : RecordKeys.Batch (h + 1) := RecordKeys.attach u (up.parentOf rootPar) ⟨.two a bChild, evs, fresh⟩ (.one st1)
    let ws1 := RecordKeys.writeRoots (h + 1) b'.result []
    ∃ (t : Store (NavRegs S) 12) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12) (work : ℕ),
      (putAscendTwoNoSplit S).Runs s t work s.size ∧
      work ≤ 80 ∧
      t.heap = restStkRows ∪ (evRows ∪ (owned' ∪ frame)) ∧
      restStkRows.Disjoint owned' ∧ evRows.Disjoint owned' ∧ owned'.Disjoint frame ∧
      SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
        up b' (RecordKeys.publish extents ws1) ∧
      PagesIsolated addr pgSlot' owned' resSet slot liveNodes ∧
      EventsOk liveNodes (growthNodes (h + 1) b'.result) rootPar false loExt hiExt tag tickets owned' b'.events.reverse ∧
      (∀ v ∈ up.outsideNodes, pgSlot' v = pgSlot v) ∧
      nonFleet owned' resSet slot = nonFleet owned resSet slot + 8 ∧
      t.reg (nR S 12) = .ptr (addr u) ∧ t.reg (nR S 13) = .nil ∧
      (∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
        t.reg (nR S k) = s.reg (nR S k)) := by
  intro q st1 b' ws1
  obtain ⟨hlnkA, hvalA, htA, hlnkB, hvalB, htB⟩ := hm.growthOk
  obtain ⟨hnU, harU, hextU, hlnkU, hvalU, hpgAtU, hpgSubU, hsibsU, hancUp⟩ := hm.ancOk
  have huOut : u ∈ (AscentPath.step u st focus hcur hclose up).outsideNodes := List.mem_cons_self
  have huLive : u ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr huOut))
  let pgU := (pgSlot u).rows
  let ownedRest := dropKeys owned pgU.keys
  let extFrame := restStkRows ∪ (evRows ∪ frame)
  have hrestSubOwn : ∀ x, x ∈ ownedRest → x ∈ owned := fun x hx =>
    Finmap.mem_keys.mp (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr hx)).1
  have hdisRestEF : ownedRest.Disjoint extFrame :=
    rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisR_O x h2 (hrestSubOwn x h1),
      rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisE_O x h2 (hrestSubOwn x h1),
        fun x h1 h2 => hdisOF x (hrestSubOwn x h1) h2⟩⟩
  have hdisP1EF : pg1.Disjoint extFrame :=
    rows_disj_union_right.mpr ⟨hdisP1_R, rows_disj_union_right.mpr ⟨hdisP1_E, hdisP1_F⟩⟩
  have hsHeapEq : s.heap = (pg1 ∪ ownedRest) ∪ extFrame := by
    rw [hheap]
    apply Finmap.ext_lookup; intro x
    by_cases h1 : x ∈ pg1
    · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl h1)), Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases hro : x ∈ ownedRest
      · have hnr : x ∉ restStkRows := fun m => hdisR_O x m (hrestSubOwn x hro)
        have hne : x ∉ evRows := fun m => hdisE_O x m (hrestSubOwn x hro)
        rw [Finmap.lookup_union_right hnr, Finmap.lookup_union_right hne, Finmap.lookup_union_left hro,
          Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hro)), Finmap.lookup_union_right h1]
      · have hno : x ∉ pg1 ∪ ownedRest := fun m => (Finmap.mem_union.mp m).elim h1 hro
        rw [Finmap.lookup_union_right hno]
        by_cases hr : x ∈ restStkRows
        · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
        · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
          by_cases he : x ∈ evRows
          · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
          · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he, Finmap.lookup_union_right hro]
  have hcollEq : (RecordKeys.Page.collect q []).ret = pageItems q := by simpa using collect_eq_pageItems q []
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
  have hqNe : (pageItems q) ≠ [] := by intro h0; rw [h0] at hqLen; simp at hqLen
  have hst1Items : pageItems st1.dir = pageItems q := by
    dsimp only [st1]; rw [hcollEq]; exact pageItems_build _ _ hqNe
  have har1 : st1.arity = (pageItems st1.dir).length := by rw [hst1Items, hqLen]
  have hchLive : ∀ e0 ∈ pageItems st1.dir, nodeId h e0.data ∈ liveNodes := fun e0 he0 => by
    rw [hst1Items] at he0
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
  obtain ⟨rUrow, hrURd, _, _, _, _, _, hrU7, _, _, _⟩ := hnU.hdr
  obtain ⟨_, _, _, hrestNode3, _, _, _, _⟩ := hm.inv.split_nodePage huLive hpgSubU
  have hrUInRest : addr u ∈ ownedRest := Finmap.mem_of_lookup_eq_some ((hrestNode3 u huLive).1.trans hrURd)
  have hrURdS : s.heap.lookup (addr u) = some rUrow := by
    have hnotP1 : addr u ∉ pg1 := fun m => hdisP1_Rest _ m hrUInRest
    rw [hsHeapEq, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hrUInRest)),
      Finmap.lookup_union_right hnotP1, (hrestNode3 u huLive).1, hrURd]
  let s1 := ((((s.put (nR S 0) (.ptr r1)).put (nR S 1) ar1W).put (nR S 2) (.scalar (st.arity : ℝ))).put
    (nR S 3) (.scalar 1)).put (nR S 2) (.scalar ((st.arity + 1 : ℕ) : ℝ))
  have hev1 : (ops [.assignment (.copy (embRep S (pR 0)) (nR S 0)),
           .assignment (.copy (embRep S (pR 2)) (nR S 1)),
           .read (nR S 15) 7 (nR S 2),
           .assignment (.constant 1 (nR S 3)),
           .assignment (.arithmetic .add (nR S 2) (nR S 3) (nR S 2))] : Script (NavRegs S) 12).exec s = some s1 := by
    have hneE : embRep S (pR 2) ≠ nR S 0 := (nR_ne_embRep S 0 (pR 2)).symm
    simp only [ops, Script.exec, Atom.exec, Assignment.eval, Arithmetic.eval, Store.put]
    simp [re0, re2, r15, hrURdS, hrU7, nR_eq_iff, hneE]
    cases s; simp only [s1, Store.put, PointerMachine.Store.mk.injEq, and_true]; funext k
    by_cases hk2 : k = nR S 2; · subst hk2; simp
    by_cases hk3 : k = nR S 3; · subst hk3; simp [nR_eq_iff]
    by_cases hk1 : k = nR S 1; · subst hk1; simp [nR_eq_iff]
    by_cases hk0 : k = nR S 0; · subst hk0; simp [nR_eq_iff]
    simp [hk2, hk3, hk1, hk0]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Keep : ∀ k : Fin 20, 4 ≤ k.val → s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have h0 : k ≠ 0 := fun e => by subst e; omega
    have h1 : k ≠ 1 := fun e => by subst e; omega
    have h2 : k ≠ 2 := fun e => by subst e; omega
    have h3 : k ≠ 3 := fun e => by subst e; omega
    simp [s1, Store.put, nR_eq_iff, h0, h1, h2, h3]
  obtain ⟨s2, owned', w2, step2, hw2, hs2h, hdisO'_EF, hs2Sz, _, hst', hiso', hnfEq,
      hnodeU', hpg1Sub, hownUnchanged, hs2Keep⟩ :=
    safe_updateUHeaderAndExt_runs S (arity1 := st.arity + 1) (p1 := st1.dir) (stOld := st) s1
      hm.inv hiso huLive hnU hpgSubU hsHeapEq hdisP1_Rest hdisP1EF hdisRestEF hpg1At hchLive
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put])
      ((hs1Keep 15 (by decide)).trans r15)
  have hs2_15 : s2.reg (nR S 15) = .ptr (addr u) :=
    (hs2Keep 15 (.inr ⟨by decide, by decide⟩)).trans ((hs1Keep 15 (by decide)).trans r15)
  let t := (s2.put (nR S 12) (.ptr (addr u))).put (nR S 13) .nil
  have hev3 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
        .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).exec s2 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_15, t]
  have step3 := ((ops _).sound (nR S 17) hev3).1
  have hfull := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) step2 step3)
  have hnf' : nonFleet owned' resSet slot = nonFleet owned resSet slot + 8 := by
    have hcOld := pageAt12_card_eq hpgAtU
    have hcNew := pageAt12_card_eq hpg1At
    change pg1.keys.card + 5 = 8 * (pageItems st1.dir).length at hcNew
    rw [← harU] at hcOld; rw [← har1] at hcNew; dsimp only [st1] at hcNew
    omega
  let newSlot : PageSlot := ⟨pg1, r1, ar1W, a1⟩
  let pgSlot' := Function.update pgSlot u newSlot
  let extents' := RecordKeys.publish extents ws1
  have hb'Eq : b' = ⟨.one (u, st1), evs, fresh⟩ := rfl
  have hpubEq : extents' = Function.update extents u (RecordKeys.self (h + 1) (u, st1)) := rfl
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
  have hfsVal := pageValidKeys_close_frames focus.path (.tip focus.entry) (hclose.symm ▸ hvalU)
  have hqVal : pageValidKeys tag q := by
    refine pageValidKeys_close focus.path _ ?_
      (fun f hf => by cases f with | left r => exact hfsVal _ hf | right l => exact hfsVal _ hf)
    exact pageValidKeys_link (treeValidKeys_entry hvalA) (treeValidKeys_entry hvalB)
  have htreeU' : TreeAt12 c addr loExt hiExt pgSlot' tickets owned' extents' (h + 1) (u, st1) := by
    refine ⟨by simpa [pgSlot', newSlot] using hnodeU', har1, by rw [hpubEq, Function.update_self],
      by simp only [pgSlot', Function.update_self, newSlot]; exact hpg1At,
      by intro i row rd; simp only [pgSlot', Function.update_self, newSlot] at rd; exact hpg1Sub i row rd,
      fun ch hch => ?_⟩
    rw [hst1Items] at hch
    rcases List.mem_append.mp (hqPermItems.mem_iff.mp hch) with hSib | hAB
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib
      obtain ⟨h1, h2, _, _, htCh⟩ := hsibsU f hf ch hchF
      exact ⟨h1, h2, treeAt12_congr_full htCh (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v hv => Function.update_of_ne (hneU_sib f hf ch hchF v hv) ..)
        (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_sib f hf ch hchF v hv) ..)
        (fun v hv => hownUnchanged v (hlive_sib f hf ch hchF v hv) (hneU_sib f hf ch hchF v hv))⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
      rcases hAB with rfl | rfl
      · refine ⟨by cases h <;> rfl, by cases h <;> rfl, ?_⟩
        rw [entry_data_eq]
        exact treeAt12_congr_full htA (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun v hv => Function.update_of_ne (hneU_g v (List.mem_append_left _ hv)) ..)
          (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_g v (List.mem_append_left _ hv)) ..)
          (fun v hv => hownUnchanged v (hlive_g v (List.mem_append_left _ hv)) (hneU_g v (List.mem_append_left _ hv)))
      · refine ⟨by cases h <;> rfl, by cases h <;> rfl, ?_⟩
        rw [entry_data_eq]
        exact treeAt12_congr_full htB (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
          (fun v hv => Function.update_of_ne (hneU_g v (List.mem_append_right _ hv)) ..)
          (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_g v (List.mem_append_right _ hv)) ..)
          (fun v hv => hownUnchanged v (hlive_g v (List.mem_append_right _ hv)) (hneU_g v (List.mem_append_right _ hv)))
  have hlnkU' : treePageLinked (h + 1) (u, st1) := by
    refine ⟨pageLinked_build _ _, fun ch hch => ?_⟩
    rw [hst1Items] at hch
    rcases List.mem_append.mp (hqPermItems.mem_iff.mp hch) with hSib | hAB
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib; exact (hsibsU f hf ch hchF).2.2.1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
      rcases hAB with rfl | rfl <;> rwa [entry_data_eq]
  have hvalU' : treeValidKeys tag (h + 1) (u, st1) := by
    refine ⟨?_, fun ch hch => ?_⟩
    · dsimp only [st1]; rw [hcollEq]
      exact pageValidKeys_build _ _ (treeValidKeys_entry hvalA) (fun e0 he0 => pageValidKeys_items hqVal e0 he0)
    · rw [hst1Items] at hch
      rcases List.mem_append.mp (hqPermItems.mem_iff.mp hch) with hSib | hAB
      · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib; exact (hsibsU f hf ch hchF).2.2.2.1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hAB
        rcases hAB with rfl | rfl <;> rwa [entry_data_eq]
  have hancUp' : AscentNodesOk c addr loExt hiExt pgSlot' tag tickets owned' extents' up :=
    hancUp.mono (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun v hv => Function.update_of_ne (hneU_up v hv) ..)
      (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_up v hv) ..)
      (fun v hv => hownUnchanged v (hlive_up v hv) (hneU_up v hv))
  have hqPermNodes : (treeNodes (h + 1) (u, st1)).Perm
      (u :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++
        growthNodes h (.two a bChild))) := by
    have hpm : (pageItems st1.dir).Perm (focus.path.flatMap frameItems ++ [RecordKeys.entry h a, RecordKeys.entry h bChild]) :=
      hst1Items ▸ hqPermItems
    have hf := hpm.flatMap (f := fun c => treeNodes h c.data)
      (g := fun c => treeNodes h c.data) (fun _ _ => List.Perm.refl _)
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_assoc,
      entry_data_eq] at hf
    exact List.Perm.cons u hf
  have hgrowthNd' : (growthNodes (h + 1) b'.result).Nodup := by
    rw [hb'Eq]; dsimp only [growthNodes]; rw [hqPermNodes.nodup_iff]
    refine List.nodup_cons.mpr ⟨fun hm0 => ?_, List.nodup_append.mpr ⟨hndSibsUp.1, hm.growthNd, fun x hx1 y hy2 eq => ?_⟩⟩
    · rcases List.mem_append.mp hm0 with h1 | h2
      · exact huNotSibsUp (List.mem_append_left _ h1)
      · exact hneU_g u h2 rfl
    · exact Finset.disjoint_left.mp hm.liveDisj
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hx1)))
        (List.mem_toFinset.mpr (eq ▸ hy2))
  have hliveEq' : liveNodes.toFinset = up.outsideNodes.toFinset ∪ (growthNodes (h + 1) b'.result).toFinset := by
    rw [hm.liveEq, hb'Eq]; dsimp only [growthNodes]
    ext v; simp only [Finset.mem_union, List.mem_toFinset, hqPermNodes.mem_iff, AscentPath.outsideNodes]
    constructor
    · rintro (hO | hG)
      · rcases List.mem_cons.mp hO with rfl | hSU
        · exact .inr List.mem_cons_self
        · rcases List.mem_append.mp hSU with hS | hU
          · exact .inr (List.mem_cons_of_mem _ (List.mem_append_left _ hS))
          · exact .inl hU
      · exact .inr (List.mem_cons_of_mem _ (List.mem_append_right _ hG))
    · rintro (hU | hUG)
      · exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ hU))
      · rcases List.mem_cons.mp hUG with rfl | hSG
        · exact .inl List.mem_cons_self
        · rcases List.mem_append.mp hSG with hS | hG
          · exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ hS))
          · exact .inr hG
  have hliveDisj' : Disjoint up.outsideNodes.toFinset (growthNodes (h + 1) b'.result).toFinset := by
    rw [hb'Eq, Finset.disjoint_left]; intro v hv1 hv2
    dsimp only [growthNodes] at hv2
    have hvU := List.mem_toFinset.mp hv1
    have hvG := hqPermNodes.mem_iff.mp (List.mem_toFinset.mp hv2)
    rcases List.mem_cons.mp hvG with rfl | hSG
    · exact hneU_up v hvU rfl
    · rcases List.mem_append.mp hSG with hS | hG
      · exact hndSibsUp.2.2 v hS v hvU rfl
      · exact Finset.disjoint_left.mp hm.liveDisj
          (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hvU)))
          (List.mem_toFinset.mpr hG)
  have hmid' : SafeMid S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      up b' extents' :=
    ⟨hst', by rw [hb'Eq]; exact ⟨hlnkU', hvalU', htreeU'⟩, hancUp', hm.liveNd, hliveEq', hliveDisj',
      hgrowthNd', hndSibsUp.2.1, hm.liveFresh, hm.rootParLt⟩
  have hevsOk' : EventsOk liveNodes (growthNodes (h + 1) b'.result) rootPar false loExt hiExt tag tickets owned' b'.events.reverse :=
    hevsOk.mono (fun _ h => h)
      (fun v hv => by rw [hb'Eq]; dsimp only [growthNodes]; exact hqPermNodes.mem_iff.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hv)))
      (fun _ _ => rfl) (fun _ _ => rfl)
      (fun v hv => (hownUnchanged v (hlive_g v hv) (hneU_g v hv)).2.2.1)
      (fun v hv => (hownUnchanged v (hlive_g v hv) (hneU_g v hv)).2.1)
  have hdisR_O' : restStkRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp hdisO'_EF).1
  have hdisE_O' : evRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO'_EF).2).1
  have hdisO'_F : owned'.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO'_EF).2).2
  have htHeap : t.heap = restStkRows ∪ (evRows ∪ (owned' ∪ frame)) := by
    change s2.heap = _; rw [hs2h]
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
  have hs1Sz : s1.size = s.size := rfl
  have hcost1 : (ops [.assignment (.copy (embRep S (pR 0)) (nR S 0)),
           .assignment (.copy (embRep S (pR 2)) (nR S 1)),
           .read (nR S 15) 7 (nR S 2),
           .assignment (.constant 1 (nR S 3)),
           .assignment (.arithmetic .add (nR S 2) (nR S 3) (nR S 2))] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  have hcost3 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
           .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
  refine ⟨t, pgSlot', owned', _,
    hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega⟩),
    by omega, htHeap, hdisR_O', hdisE_O', hdisO'_F, hmid', hiso', hevsOk',
    fun v hv => Function.update_of_ne (hneU_up v hv) .., hnf',
    by simp [t, Store.put, nR_eq_iff], by simp [t, Store.put], fun k hk => ?_⟩
  have hne : k ≠ 12 ∧ k ≠ 13 ∧ k ≠ 17 ∧ 5 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [t, Store.put, nR_eq_iff, hne.1, hne.2.1, hs2Keep k (.inr ⟨hne.2.2.2, hne.2.2.1⟩), hs1Keep k (by omega)]

end DCH.Unified.Bootstrap.PolyNav
