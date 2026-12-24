module

public import DCH.Unified.Bootstrap.PolyNavZipper
import Mathlib.Tactic

/-! Building-block routines for polymorphic 12-field B-tree insertion (`putEmpty`,
`putDescend`, `putLeaf`, `putAscendOne`, `putAscendTwo`) over `PolyNav.NavRep S`
and `PolyNavZipper.MidNavRep S`. -/

@[expose] public section
noncomputable section
namespace DCH.Unified.Bootstrap.PolyNavPutStep
open PointerMachine HeapFrame Parametric IntervalTree Kinetic Primal.Physical
open Cslib.Algorithms.Lean
open IntervalTree.Sentinels.Symbolic RecordKeys
open IntervalTree.Sentinels.Symbolic.RecordKeys.VerticalPathMachine (nodeId)
open DCH.IntervalTree.BTree (Growth)
open Merger.Physical.BridgeCode (Script Atom ops assign)
open DCH.Unified.Bootstrap.CostShadow
open DCH.Unified.Bootstrap.PolyFleet
open DCH.Unified.Bootstrap.PolyPage
open DCH.Unified.Bootstrap.PolyPageOps
open DCH.Unified.Bootstrap.PolyPageEdit
open DCH.Unified.Bootstrap.PolyPageRepair
open DCH.Unified.Bootstrap.PolyNav
open DCH.Unified.Bootstrap.PolyNavSplit
open DCH.Unified.Bootstrap.PolyNavAlloc
open DCH.Unified.Bootstrap.PolyNavZipper
open scoped Classical

/-! ### 1. Small Helper Lemmas -/

section Helpers
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

theorem moreExtra_nil {e : Registry.Native.Extra} (he : ∀ k ref i, e k ref i = .nil) (r : Incidence.Ref) :
    ∀ k ref i, Registry.Native.moreExtra e r k ref i = .nil := fun k ref i => by
  unfold Registry.Native.moreExtra
  by_cases h : ref = r
  · subst h; simp
  · rw [Function.update_of_ne h]; exact he k ref i

theorem nR_eq_iff (S : PhysSecondary hp X) (i j : Fin 20) : nR S i = nR S j ↔ i = j :=
  ⟨fun h => by have := congrArg Fin.val h; simp [nR] at this; exact Fin.ext this, fun h => h ▸ rfl⟩

theorem encode_lt_zero' (o : Ordering) :
    (Perturb.Sparse.Physical.encode o < (0 : ℝ)) ↔ o = .lt := by
  cases o <;> simp [Perturb.Sparse.Physical.encode]

theorem encode_gt_zero' (o : Ordering) :
    ((0 : ℝ) < Perturb.Sparse.Physical.encode o) ↔ o = .gt := by
  cases o <;> simp [Perturb.Sparse.Physical.encode]

theorem rows_disj_union_right {a b c : Rows 12} :
    a.Disjoint (b ∪ c) ↔ a.Disjoint b ∧ a.Disjoint c :=
  ⟨fun h => ⟨fun k ha hb => h k ha (Finmap.mem_union.mpr (.inl hb)),
             fun k ha hc => h k ha (Finmap.mem_union.mpr (.inr hc))⟩,
   fun ⟨h1, h2⟩ k ha hbc => (Finmap.mem_union.mp hbc).elim (h1 k ha) (h2 k ha)⟩

theorem rows_disj_union_left {a b c : Rows 12} :
    (a ∪ b).Disjoint c ↔ a.Disjoint c ∧ b.Disjoint c :=
  ⟨fun h => ⟨fun k ha hc => h k (Finmap.mem_union.mpr (.inl ha)) hc,
             fun k hb hc => h k (Finmap.mem_union.mpr (.inr hb)) hc⟩,
   fun ⟨h1, h2⟩ k hab hc => (Finmap.mem_union.mp hab).elim (fun ha => h1 k ha hc) (fun hb => h2 k hb hc)⟩

theorem union_comm_of_disj {a b : Rows 12} (h : a.Disjoint b) : a ∪ b = b ∪ a := by
  apply Finmap.ext_lookup; intro x
  by_cases ha : x ∈ a
  · have hnb : x ∉ b := fun hb => h x ha hb
    rw [Finmap.lookup_union_left ha, Finmap.lookup_union_right hnb]
  · rw [Finmap.lookup_union_right ha]
    by_cases hb : x ∈ b
    · rw [Finmap.lookup_union_left hb]
    · rw [Finmap.lookup_union_right hb, Finmap.lookup_eq_none.mpr ha, Finmap.lookup_eq_none.mpr hb]

/-- Lifting a `TreeAt12` across `allocDirNode` / extent updates that do not modify any node in `t`. -/
theorem treeAt12_congr_full
    {c c' : Registry.Native.Directory} {addr addr' loExt loExt' hiExt hiExt' : ℕ → ℕ}
    {pgSlot pgSlot' : ℕ → PageSlot} {tickets owned owned' : Rows 12}
    {extents extents' : ℕ → RecordKeys.Site} {h : ℕ} {t : RecordKeys.Tree h}
    (ht : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h t)
    (hc : ∀ v ∈ treeNodes h t, c'.nodes.address (.head v) = c.nodes.address (.head v))
    (haddr : ∀ v ∈ treeNodes h t, addr' v = addr v)
    (hlo : ∀ v ∈ treeNodes h t, loExt' v = loExt v)
    (hhi : ∀ v ∈ treeNodes h t, hiExt' v = hiExt v)
    (hpg : ∀ v ∈ treeNodes h t, pgSlot' v = pgSlot v)
    (hext : ∀ v ∈ treeNodes h t, extents' v = extents v)
    (hown : ∀ v ∈ treeNodes h t,
      owned'.lookup (addr v) = owned.lookup (addr v) ∧
      owned'.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned'.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned'.lookup i = owned.lookup i) :
    TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' extents' h t := by
  induction h with
  | zero =>
    obtain ⟨hn, hpg0, hext0⟩ := ht
    have hv : t.1 ∈ treeNodes 0 t := List.mem_cons_self
    obtain ⟨oA, oL, oH, _⟩ := hown t.1 hv
    obtain ⟨rw0, rd0, a0, a3, a4, a5, a6, a7, a8, a9, a11⟩ := hn.hdr
    refine ⟨⟨⟨rw0, by rw [haddr _ hv]; exact oA.trans rd0, a0, a3, a4,
        by rw [hlo _ hv]; exact a5, by rw [hhi _ hv]; exact a6, a7,
        by rw [hc _ hv]; exact a8, a9, a11⟩,
      by rw [hlo _ hv]; exact hn.loKey.mono oL,
      by rw [hhi _ hv]; exact hn.hiKey.mono oH,
      by rw [hlo _ hv, hhi _ hv]; exact hn.loNeHi,
      by rw [hlo _ hv, haddr _ hv]; exact hn.loNeAddr,
      by rw [hhi _ hv, haddr _ hv]; exact hn.hiNeAddr⟩,
      by rw [hpg _ hv]; exact hpg0,
      (hext _ hv).trans hext0⟩
  | succ k ih =>
    obtain ⟨hn, har, hext0, hpgAt, hpgSub, hch⟩ := ht
    have hv : t.1 ∈ treeNodes (k + 1) t := List.mem_cons_self
    obtain ⟨oA, oL, oH, oP⟩ := hown t.1 hv
    obtain ⟨rw0, rd0, a0, a3, a4, a5, a6, a7, a8, a9, a11⟩ := hn.hdr
    have hchSub : ∀ ch ∈ pageItems t.2.dir, ∀ w ∈ treeNodes k ch.data, w ∈ treeNodes (k + 1) t :=
      fun ch hchM w hw => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨ch, hchM, hw⟩)
    have hrm : ∀ s : RecordKeys.Tree k, nodeId k s ∈ treeNodes k s := fun s => by
      cases k <;> simp [nodeId, treeNodes]
    refine ⟨by
      rw [hpg _ hv]
      exact ⟨⟨rw0, by rw [haddr _ hv]; exact oA.trans rd0, a0, a3, a4,
          by rw [hlo _ hv]; exact a5, by rw [hhi _ hv]; exact a6, a7,
          by rw [hc _ hv]; exact a8, a9, a11⟩,
        by rw [hlo _ hv]; exact hn.loKey.mono oL,
        by rw [hhi _ hv]; exact hn.hiKey.mono oH,
        by rw [hlo _ hv, hhi _ hv]; exact hn.loNeHi,
        by rw [hlo _ hv, haddr _ hv]; exact hn.loNeAddr,
        by rw [hhi _ hv, haddr _ hv]; exact hn.hiNeAddr⟩,
      har, (hext _ hv).trans hext0,
      by rw [hpg _ hv]; exact pageAt12_congr_childAddr hpgAt (fun ch hchM => (haddr _ (hchSub ch hchM _ (hrm ch.data))).symm),
      by rw [hpg _ hv]; exact fun i row rd => (oP i (Finmap.mem_of_lookup_eq_some rd)).trans (hpgSub i row rd),
      fun ch hchM => by
        obtain ⟨h1, h2, h3⟩ := hch ch hchM
        exact ⟨h1, h2, ih h3 (fun w hw => hc w (hchSub ch hchM w hw))
          (fun w hw => haddr w (hchSub ch hchM w hw))
          (fun w hw => hlo w (hchSub ch hchM w hw))
          (fun w hw => hhi w (hchSub ch hchM w hw))
          (fun w hw => hpg w (hchSub ch hchM w hw))
          (fun w hw => hext w (hchSub ch hchM w hw))
          (fun w hw => hown w (hchSub ch hchM w hw))⟩⟩

theorem nodeId_mem_treeNodes : ∀ (h : ℕ) (t : RecordKeys.Tree h), nodeId h t ∈ treeNodes h t
  | 0, _ => List.mem_cons_self
  | _ + 1, _ => List.mem_cons_self

/-- Extract `NodeAt12` for the root node `nodeId h t` of any `TreeAt12`. -/
theorem treeAt12_root_node {c addr loExt hiExt pgSlot tickets owned extents h} {t : RecordKeys.Tree h}
    (ht : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h t) :
    ∃ dirW pgArW arity,
      NodeAt12 c addr loExt hiExt tickets owned (nodeId h t) dirW pgArW arity
        (RecordKeys.entry h t).lo (RecordKeys.entry h t).hi := by
  cases h with
  | zero => exact ⟨.nil, .nil, 0, ht.1⟩
  | succ h => exact ⟨.ptr (pgSlot t.1).root, (pgSlot t.1).arenaW, t.2.arity, ht.1⟩

/-- Helper: `copyKeyFields` updating an existing `loExt`/`hiExt` cell in-place inside `owned`,
producing exact `owned.insert aDst rowNew` and preserving `owned.keys`. -/
theorem copyKeyFields_inplace_runs (S : PhysSecondary hp X) (src dst : Fin 20)
    (hneST : src ≠ 17) (hneDT : dst ≠ 17)
    (s : Store (NavRegs S) 12) {tickets owned frame : Rows 12}
    {aSrc aDst : ℕ} {k kOld : RecordKeys.Key}
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hsrc : s.reg (nR S src) = .ptr aSrc) (hdst : s.reg (nR S dst) = .ptr aDst)
    (hkSrc : KeyOwned12 tickets owned aSrc k)
    (hkDstOld : KeyOwned12 tickets owned aDst kOld)
    (hneAD : aSrc ≠ aDst) :
    ∃ (t : Store (NavRegs S) 12) (rowNew : Fin 12 → Word),
      ((copyKeyFields S (nR S src) (nR S dst) (nR S 17)).code (nR S 17)).Runs s t 22 s.size ∧
      t.heap = (owned.insert aDst rowNew) ∪ frame ∧
      (owned.insert aDst rowNew).Disjoint frame ∧
      (owned.insert aDst rowNew).keys = owned.keys ∧
      KeyOwned12 tickets (owned.insert aDst rowNew) aDst k ∧
      (∀ f : Fin 12, f ≠ 0 → f ≠ 1 → f ≠ 2 → f ≠ 4 → f ≠ 5 →
        ∀ rOld, owned.lookup aDst = some rOld → rowNew f = rOld f) ∧
      (∀ k : Fin 20, k ≠ 17 → t.reg (nR S k) = s.reg (nR S k)) ∧
      (∀ r : Fin RepairRegs, t.reg (embRep S r) = s.reg (embRep S r)) := by
  obtain ⟨rOld, rdOld, _, d3, _, _, d6, d7, d8, d9, d11, _⟩ := hkDstOld
  have hdstIn : aDst ∈ owned := Finmap.mem_of_lookup_eq_some rdOld
  have hsrcIn : aSrc ∈ owned := by obtain ⟨r, rd, _⟩ := hkSrc; exact Finmap.mem_of_lookup_eq_some rd
  have hkSrcH : KeyOwned12 tickets s.heap aSrc k :=
    hkSrc.mono (by rw [hheap, Finmap.lookup_union_left hsrcIn])
  have hrdDstH : s.heap.lookup aDst = some rOld := by rw [hheap, Finmap.lookup_union_left hdstIn, rdOld]
  obtain ⟨rowNew, hev, hkoH, _, hkeep⟩ :=
    copyKeyFields_owned_exec S (nR S src) (nR S dst) (nR S 17)
      (nR_ne hneST) (nR_ne hneDT) s hsrc hdst hkSrcH hrdDstH d3 d6 d7 d8 d9 d11 hneAD
  have hstep := ((copyKeyFields S (nR S src) (nR S dst) (nR S 17)).sound (nR S 17) hev).1
  have hcost : (copyKeyFields S (nR S src) (nR S dst) (nR S 17)).cost ≤ 22 := by
    simp [copyKeyFields, ops, Script.cost]
  have hinsEq : s.heap.insert aDst rowNew = (owned.insert aDst rowNew) ∪ frame := by
    rw [hheap, insert_union_left]
  have hkeys : (owned.insert aDst rowNew).keys = owned.keys := by
    rw [rows_keys_insert, Finset.insert_eq_of_mem (Finmap.mem_keys.mpr hdstIn)]
  have hdis' : (owned.insert aDst rowNew).Disjoint frame := fun x h1 h2 =>
    hdisOF x (Finmap.mem_keys.mp (hkeys ▸ Finmap.mem_keys.mpr h1)) h2
  have hkoOwn : KeyOwned12 tickets (owned.insert aDst rowNew) aDst k := by
    refine hkoH.mono ?_
    rw [hinsEq, Finmap.lookup_union_left (Finmap.mem_insert.mpr (.inl rfl))]
  refine ⟨⟨Function.update s.reg (nR S 17) (rowNew 5), s.heap.insert aDst rowNew⟩, rowNew,
    hstep.mono hcost le_rfl, hinsEq, hdis', hkeys, hkoOwn,
    fun f f0 f1 f2 f4 f5 r0 rd0 => by
      have : r0 = rOld := Option.some.inj (rd0.symm.trans rdOld)
      subst this; exact hkeep f f0 f1 f2 f4 f5,
    fun j hj => Function.update_of_ne (nR_ne hj) ..,
    fun r => Function.update_of_ne (nR_ne_embRep S 17 r).symm ..⟩

end Helpers

/-! ### 2. `putEmpty S`: Insertion into an Empty Tree -/

section PutEmpty
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Allocate the initial leaf root when `m.tree.root = .empty`.
Inputs: `nR 5 = nodeArW`, `nR 9 = g`, `nR 10 = aKey`, `nR 15 = .nil`, `nR 18 = uFb`, `nR 19 = .nil`.
Outputs: `nR 5 = nodeArW'`, `nR 15 = .ptr rRoot`, `nR 16 = .nil`; preserves `nR 9, 10, 18, 19`. -/
def putEmpty (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (nR S 10) (nR S 0)),
           .assignment (.copy (nR S 10) (nR S 1)),
           .assignment (.clear (nR S 2)),
           .assignment (.clear (nR S 3)),
           .assignment (.constant 0 (nR S 4)),
           .assignment (.clear (nR S 16))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (allocDirNode S)
    ((assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).code (nR S 17)))

theorem putEmpty_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame resSet lineSet
      slot nodeArW lineArW nodeOrder lineOrder m g aKey}
    {x : RecordKeys.Key}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot .nil nodeArW lineArW nodeOrder lineOrder m)
    (hempty : m.tree.root = .empty)
    (hx : KeyOwned12 tickets frame aKey x)
    (vx : ∀ r ∈ x.origin, r.Valid tag)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r10 : s.reg (nR S 10) = .ptr aKey) :
    let z := RecordKeys.put g x m.tree
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (rootW' nodeArW' : Word)
      (nodeOrder' : List ℕ) (work : ℕ),
      (putEmpty S).Runs s t work (s.size + S.spaceC + 9) ∧
      work ≤ S.rate + 205 ∧
      t.heap = owned' ∪ frame ∧ owned'.Disjoint frame ∧
      NavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' rootW' nodeArW' lineArW nodeOrder' lineOrder
        { m with tree := z.ret.state } ∧
      rootPageLinked z.ret.state.root ∧
      (match z.ret.state.root with | .empty => True | .live h t0 => treeValidKeys tag h t0) ∧
      EventChain c' loExt' hiExt' ∅ (t.reg (nR S 16)) z.ret.events.reverse [] ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' (rootNodes z.ret.state.root) ∧
      ((∀ k ref i, e k ref i = .nil) → ∀ k ref i, e' k ref i = .nil) ∧
      nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 7 ∧
      fleetCap resSet' slot' = fleetCap resSet slot + S.spaceC ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧ t.reg (nR S 15) = rootW' ∧ t.reg (nR S 16) = .nil ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  let u := m.tree.fresh
  -- Step 1: prepare arguments for `allocDirNode S`
  let s1 := (((((s.put (nR S 0) (.ptr aKey)).put (nR S 1) (.ptr aKey)).put (nR S 2) .nil).put
    (nR S 3) .nil).put (nR S 4) (.scalar 0)).put (nR S 16) .nil
  have hev1 : (ops [.assignment (.copy (nR S 10) (nR S 0)),
           .assignment (.copy (nR S 10) (nR S 1)),
           .assignment (.clear (nR S 2)),
           .assignment (.clear (nR S 3)),
           .assignment (.constant 0 (nR S 4)),
           .assignment (.clear (nR S 16))] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r10,
      nR_ne (by decide : (10 : Fin 20) ≠ 0), s1]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Keep : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 →
      s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    rcases hk with rfl | rfl | rfl | rfl | rfl <;>
      simp [s1, Store.put, nR_eq_iff]
  -- Step 2: `allocDirNode S`
  have hrootEmpty : rootNodes m.tree.root = [] := by rw [hempty]; rfl
  have huFresh : Incidence.Ref.head u ∉ c.nodes.live := by
    rw [hn.liveHeads, hrootEmpty]; exact List.not_mem_nil
  have huEmpty : m.db.heaps u = SecondaryStore.empty hp.toVerticalHeap :=
    hn.freshEmpty u (by rw [hrootEmpty]; exact List.not_mem_nil)
  have hxS1 : KeyOwned12 tickets s1.heap aKey x := by
    have ⟨r0, rd0, _⟩ := hx
    refine hx.mono ?_
    change s.heap.lookup aKey = frame.lookup aKey
    rw [hheap, Finmap.lookup_union_right (fun hm => hdisOF aKey hm (Finmap.mem_of_lookup_eq_some rd0))]
  obtain ⟨s2, c', r, loE, hiE, aHdr, ownedR, regRows, owned', wA, runA, hwA, hs2h, hdis',
      hrNotO, hloNotO, hhiNotO, hrNeLo, hrNeHi, hloNeHi, hownRKeys, hownRDisO, haNeR, haNeLo, haNeHi,
      hregDisO, hregDisOR, hrNotReg, hloNotReg, hhiNotReg, hc'Live, hc'Stable, hregCells, hown'Keys,
      hown'Old, hnodeU, hr10, hbkt', hnf', hcap', hcred', hs2_5, hs2_6, _, _, hs2Keep, _⟩ :=
    allocDirNode_runs S (loExt := loExt) (hiExt := hiExt) (u := u) (arity := 0) (dirW := .nil) (pgArW := .nil) (nodeArW := nodeArW)
      s1 hheap hdisOF hn.bkt hn.ticketsSub hn.ticketsDisjFleet huFresh huEmpty hxS1 hxS1
      (fun _ h => by cases h) (fun _ h => by cases h)
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      ((hs1Keep 5 (.inl rfl)).trans r5)
  -- Step 3: `nR 15 := nR 6`
  let t := s2.put (nR S 15) (.ptr r)
  have hev3 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).exec s2 = some t := by
    simp [assign, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_6, t]
  have step3 := ((assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).sound (nR S 17) hev3).1
  have hfull := Routine.seq_runs (nR S 17) step1 (Routine.seq_runs (nR S 17) runA step3)
  -- Build `NavRep S` via `StructInv.add_node` (with `pgNew = ∅`)!
  let emptyPg : PageSlot := ⟨∅, 0, .nil, []⟩
  have hst0 := navRep_toStructInv hn
  have hEU : (∅ : Rows 12) ∪ owned = owned := Finmap.empty_union
  have hst1 := StructInv.add_node hst0 emptyPg rfl
    (by rw [hrootEmpty]; exact List.not_mem_nil)
    (by intro a ha; cases ha)
    (hEU.symm ▸ hrNotO) (hEU.symm ▸ hloNotO) (hEU.symm ▸ hhiNotO)
    hrNeLo hrNeHi hloNeHi hownRKeys (hEU.symm ▸ hownRDisO) haNeR haNeLo haNeHi
    (hEU.symm ▸ hregDisO) hregDisOR hrNotReg hloNotReg hhiNotReg
    hc'Live hc'Stable hregCells (hEU.symm ▸ hown'Keys)
    (fun j hj => by rw [hEU] at hj ⊢; exact hown'Old j hj) hr10 hbkt'
  have hzEq : RecordKeys.put g x m.tree =
      ⟨⟨⟨.live 0 (u, x), u + 1, Function.update m.tree.extents u (RecordKeys.self 0 (u, x))⟩, [], 8⟩, 8⟩ := by
    simp [RecordKeys.put, hempty, u]
  have hnav' : NavRep S c' (Registry.Native.moreExtra e (.head u))
      (Function.update addr u r) (Function.update loExt u loE) (Function.update hiExt u hiE)
      loBnd hiBnd tkAddr (Function.update pgSlot u emptyPg) point tag tickets owned'
      (insert r resSet) lineSet (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩)
      (.ptr r) (.ptr r) lineArW (u :: nodeOrder) lineOrder
      { m with tree := (RecordKeys.put g x m.tree).ret.state } := by
    rw [hzEq]; dsimp only
    refine hst1.toNavRep (m := { m with tree := ⟨.live 0 (u, x), u + 1, Function.update m.tree.extents u (RecordKeys.self 0 (u, x))⟩ })
      (by rw [hrootEmpty]; simp [rootNodes, treeNodes]) ?_
      (by simp [rootNodes, treeNodes])
      (by intro v hv; simp only [rootNodes, treeNodes, List.mem_singleton] at hv; subst hv; dsimp only [u]; omega)
    refine ⟨by simp [nodeId], hnodeU, by simp [emptyPg], by simp⟩
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size ≤ s.size + S.spaceC + 9 := by
    have := runA.output_size; rw [hs1Sz] at this; exact this
  have hcost1 : (ops [.assignment (.copy (nR S 10) (nR S 0)),
           .assignment (.copy (nR S 10) (nR S 1)),
           .assignment (.clear (nR S 2)),
           .assignment (.clear (nR S 3)),
           .assignment (.constant 0 (nR S 4)),
           .assignment (.clear (nR S 16))] : Script (NavRegs S) 12).cost ≤ 12 := by simp [ops, Script.cost]
  have hcost3 : (assign (.copy (nR S 6) (nR S 15)) : Script (NavRegs S) 12).cost ≤ 2 := by simp [assign, Script.cost]
  have ht16 : t.reg (nR S 16) = .nil := by
    rw [show t.reg (nR S 16) = s2.reg (nR S 16) from Function.update_of_ne (nR_ne (by decide : (16 : Fin 20) ≠ 15)) ..,
      hs2Keep 16 (by decide) (by decide)]
    simp [s1, Store.put]
  refine ⟨t, c', Registry.Native.moreExtra e (.head u),
    Function.update addr u r, Function.update loExt u loE, Function.update hiExt u hiE,
    Function.update pgSlot u emptyPg, owned', insert r resSet,
    Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩, .ptr r, .ptr r, u :: nodeOrder, _,
    hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨by omega, by omega, by omega⟩),
    by omega, hs2h, hdis', hnav',
    by rw [hzEq]; trivial,
    by rw [hzEq]; exact vx,
    by rw [hzEq]; exact ht16,
    by rw [hzEq]; intro v hv _ _ _ _ _ _ _ _ _; simp only [rootNodes, treeNodes, List.mem_singleton] at hv
       subst hv; simp [emptyPg],
    fun he => moreExtra_nil he _,
    hnf', hcap', hcred',
    (Function.update_of_ne (nR_ne (by decide : (5 : Fin 20) ≠ 15)) ..).trans hs2_5,
    Function.update_self .., ht16, fun k hk => ?_⟩
  have hne15 : k ≠ 15 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hge9 : k.val ≤ 4 ∨ 9 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  have hne17 : k ≠ 17 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
  exact (Function.update_of_ne (nR_ne hne15) ..).trans ((hs2Keep k hge9 hne17).trans
    (hs1Keep k (.inr hk)))

end PutEmpty

/-! ### 3. `putDescend S`: Top-Down Descent Building `AscentStack` -/

section PutDescend
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Initialize `treeStk = nR 11 := .nil`, read `nR 0 := curNode[0]`, set loop flag `nR 14`. -/
def putDescendInit (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.clear (nR S 11)),
           .read (nR S 15) 0 (nR S 0)] : Script (NavRegs S) 12).code (nR S 17))
    (setFlag S (nR S 0) (nR S 19) (nR S 14))

/-- One descent iteration: run `seekPage12` via `embPage S`, push tree-stack frame `sf`,
advance `nR 15 := childAddr`, refresh `nR 0` and loop flag `nR 14`. -/
def putDescendBody (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (nR S 0) (embPage S (pReg 0))),
           .assignment (.copy (nR S 10) (embPage S (pReg 1))),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program seekPage12 (embPage S))
  (.seq (nR S 17) (Barrier.allocReg (nR S 1))
  (.seq (nR S 17)
    ((ops [.write (nR S 1) 0 (nR S 15),
           .write (nR S 1) 1 (embPage S (pReg 0)),
           .write (nR S 1) 2 (embPage S (pReg 2)),
           .write (nR S 1) 3 (nR S 11),
           .assignment (.copy (nR S 1) (nR S 11)),
           .assignment (.copy (embPage S (pReg 3)) (nR S 15)),
           .read (nR S 15) 0 (nR S 0)] : Script (NavRegs S) 12).code (nR S 17))
    (setFlag S (nR S 0) (nR S 19) (nR S 14)))))

/-- Full descent from root (`nR 15`) to leaf, building `AscentStack` in `nR 11`
without mutating `owned` or `frame`! -/
def putDescend (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17) (putDescendInit S)
    (.repeatWhile (.equal (nR S 14) (nR S 19)) (nR S 17) (putDescendBody S))

/-- Loop-flag predicate for `putDescend`: `nR 0` holds the current node's page root (or `.nil`),
and `nR 14` is `.scalar 1` at leaves or `.nil` at internal nodes. -/
def descendReg014 (S : PhysSecondary hp X) (pgSlot : ℕ → PageSlot) (s : Store (NavRegs S) 12) :
    (h : ℕ) → RecordKeys.Tree h → Prop
  | 0, _ => s.reg (nR S 0) = .nil ∧ s.reg (nR S 14) = .scalar 1
  | _ + 1, ch => s.reg (nR S 0) = .ptr (pgSlot ch.1).root ∧ s.reg (nR S 14) = .nil

private theorem putDescendBody_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned stkRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {h hRoot : ℕ} {u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)} {tRoot : RecordKeys.Tree hRoot}
    {up : AscentPath (h + 1) (u, st) hRoot tRoot} {extents : ℕ → RecordKeys.Site}
    {x : RecordKeys.Key} {fb : RecordKeys.Row} {aKey uFb : ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = stkRows ∪ (owned ∪ frame))
    (hdisSO : stkRows.Disjoint owned) (hdisSF : stkRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hst : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    (huMem : u ∈ liveNodes)
    (ht : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents (h + 1) (u, st))
    (hlnk : treePageLinked (h + 1) (u, st))
    (hval : treeValidKeys tag (h + 1) (u, st))
    (hanc : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up)
    (hastk : AscentStack addr pgSlot tickets stkRows (s.reg (nR S 11)) up)
    (hx : KeyOwned12 tickets frame aKey x) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (hfb : PointAt12 frame uFb fb) (hfbV : fb.Valid tag)
    (r0 : s.reg (nR S 0) = .ptr (pgSlot u).root)
    (r10 : s.reg (nR S 10) = .ptr aKey)
    (r15 : s.reg (nR S 15) = .ptr (addr u))
    (r18 : s.reg (nR S 18) = .ptr uFb)
    (r19 : s.reg (nR S 19) = .nil) :
    let p := RecordKeys.Page.seek x st.dir []
    have hclose : (RecordKeys.Page.close p.ret.1.path (.tip p.ret.1.entry)).ret = st.dir :=
      page_close_seek x st.dir hlnk.1 []
    ∃ (t : Store (NavRegs S) 12) (stkRows' : Rows 12) (work : ℕ),
      (putDescendBody S).Runs s t work (s.size + p.ret.1.path.length + 1) ∧
      work ≤ (cmpClock12 + 60) * p.ret.2 + 30 ∧
      t.heap = stkRows' ∪ (owned ∪ frame) ∧
      stkRows'.Disjoint owned ∧ stkRows'.Disjoint frame ∧
      stkRows'.keys.card = stkRows.keys.card + p.ret.1.path.length + 1 ∧
      AscentStack addr pgSlot tickets stkRows' (t.reg (nR S 11))
        (.step u st p.ret.1 rfl hclose up) ∧
      AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents
        (.step u st p.ret.1 rfl hclose up) ∧
      treePageLinked h p.ret.1.entry.data ∧
      treeValidKeys tag h p.ret.1.entry.data ∧
      TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h p.ret.1.entry.data ∧
      t.reg (nR S 15) = .ptr (addr (nodeId h p.ret.1.entry.data)) ∧
      descendReg014 S pgSlot t h p.ret.1.entry.data ∧
      (∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  intro p hclose
  have ⟨_, _, _, hpgAt, hpgSub, _⟩ := ht
  obtain ⟨hanc', hlnkCh, hvalCh, htCh⟩ := treeAt12_step_descend ht hlnk hval hanc p.ret.1 hclose
  -- Step 1: load `embPage` inputs
  let s1 := (((s.put (embPage S (pReg 0)) (.ptr (pgSlot u).root)).put
    (embPage S (pReg 1)) (.ptr aKey)).put (embPage S (pReg 18)) (.ptr uFb)).put
    (embPage S (pReg 19)) .nil
  have hev1 : (ops [.assignment (.copy (nR S 0) (embPage S (pReg 0))),
           .assignment (.copy (nR S 10) (embPage S (pReg 1))),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r0, r10, r18, r19,
      nR_ne_embPage, s1]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1_nR : ∀ k : Fin 20, s1.reg (nR S k) = s.reg (nR S k) := fun k => by
    simp [s1, Store.put, nR_ne_embPage]
  -- Split `s1.heap = pgU ∪ framePg` for `seekPage12`
  obtain ⟨hownSplit, hdisPgRest, htkRest, _, _, _, _, _⟩ := hst.split_nodePage huMem hpgSub
  let pgU := (pgSlot u).rows
  let ownedRest := dropKeys owned pgU.keys
  let framePg := stkRows ∪ (ownedRest ∪ frame)
  have hdisPgStk : pgU.Disjoint stkRows := fun a h1 h2 =>
    hdisSO a h2 (Finmap.mem_of_lookup_eq_some (hpgSub a _ (Finmap.mem_iff.mp h1).choose_spec))
  have hdisPgFr : pgU.Disjoint frame := fun a h1 h2 =>
    hdisOF a (Finmap.mem_of_lookup_eq_some (hpgSub a _ (Finmap.mem_iff.mp h1).choose_spec)) h2
  have hdisPg_FP : pgU.Disjoint framePg :=
    rows_disj_union_right.mpr ⟨hdisPgStk, rows_disj_union_right.mpr ⟨hdisPgRest, hdisPgFr⟩⟩
  have hdisRestFr : ownedRest.Disjoint frame := fun a h1 h2 =>
    hdisOF a (Finmap.mem_keys.mp (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr h1)).1) h2
  have hdisStkRest : stkRows.Disjoint ownedRest := fun a h1 h2 =>
    hdisSO a h1 (Finmap.mem_keys.mp (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr h2)).1)
  have hs1HeapPg : s1.heap = pgU ∪ framePg := by
    change s.heap = _
    rw [hheap, hownSplit]
    apply Finmap.ext_lookup; intro a
    by_cases hp_ : a ∈ pgU
    · have hns : a ∉ stkRows := fun m => hdisPgStk a hp_ m
      rw [Finmap.lookup_union_right hns, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hp_)),
        Finmap.lookup_union_left hp_, Finmap.lookup_union_left hp_]
    · rw [Finmap.lookup_union_right hp_]
      by_cases hs_ : a ∈ stkRows
      · rw [Finmap.lookup_union_left hs_, Finmap.lookup_union_left hs_]
      · rw [Finmap.lookup_union_right hs_, Finmap.lookup_union_right hs_]
        by_cases hr_ : a ∈ ownedRest
        · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hr_)),
            Finmap.lookup_union_right hp_, Finmap.lookup_union_left hr_]
        · have hno : a ∉ pgU ∪ ownedRest := fun m => (Finmap.mem_union.mp m).elim hp_ hr_
          rw [Finmap.lookup_union_right hno, Finmap.lookup_union_right hr_]
  have htkFull : ∀ i r, tickets.lookup i = some r → (pgU ∪ framePg).lookup i = some r := by
    intro i r rd
    rw [← hs1HeapPg]
    have hio := hst.ticketsSub i r rd
    have hns : i ∉ stkRows := fun m => hdisSO i m (Finmap.mem_of_lookup_eq_some hio)
    change s.heap.lookup i = some r
    rw [hheap, Finmap.lookup_union_right hns, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hio), hio]
  have hxAt : KeyAt12 (pgU ∪ framePg) aKey x := by
    refine hx.toKeyAt12 (fun i r rd => ?_) htkFull
    rw [← hs1HeapPg]; change s.heap.lookup i = some r
    have hns : i ∉ stkRows := fun m => hdisSF i m (Finmap.mem_of_lookup_eq_some rd)
    have hno : i ∉ owned := fun m => hdisOF i m (Finmap.mem_of_lookup_eq_some rd)
    rw [hheap, Finmap.lookup_union_right hns, Finmap.lookup_union_right hno, rd]
  have hfbAt : PointAt12 (pgU ∪ framePg) uFb fb := by
    obtain ⟨r0, rd0, hfbRest⟩ := hfb
    refine ⟨r0, ?_, hfbRest⟩
    rw [← hs1HeapPg]; change s.heap.lookup uFb = some r0
    have hns : uFb ∉ stkRows := fun m => hdisSF uFb m (Finmap.mem_of_lookup_eq_some rd0)
    have hno : uFb ∉ owned := fun m => hdisOF uFb m (Finmap.mem_of_lookup_eq_some rd0)
    rw [hheap, Finmap.lookup_union_right hns, Finmap.lookup_union_right hno, rd0]
  -- Step 2: `seekPage12` via `embPage S`
  have hne0_1 : embPage S (pReg 0) ≠ embPage S (pReg 1) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne0_18 : embPage S (pReg 0) ≠ embPage S (pReg 18) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne0_19 : embPage S (pReg 0) ≠ embPage S (pReg 19) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne1_18 : embPage S (pReg 1) ≠ embPage S (pReg 18) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne1_19 : embPage S (pReg 1) ≠ embPage S (pReg 19) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne18_19 : embPage S (pReg 18) ≠ embPage S (pReg 19) := (embPage S).injective.ne (pReg_ne (by decide))
  obtain ⟨t2Sub, pgStkRows, pgStkAddrs, tipNd, tipSet, run2Sub, ht2h, hdisPS_Pg, hdisPS_FP,
      hpgStkKeys, ht2_0, ht2_2, ht2_3, htip, hpgStk, _⟩ :=
    seekPage12_runs x fb tag hfbV vx st.dir (pgSlot u).root (pgSlot u).arenaList.toFinset hval.1
      ⟨s1.reg ∘ embPage S, s1.heap⟩ hs1HeapPg hdisPg_FP htkFull hpgAt.tree hxAt hfbAt
      (by simp [s1, Store.put, hne0_19, hne0_18, hne0_1])
      (by simp [s1, Store.put, hne1_19, hne1_18])
      (by simp [s1, Store.put, hne18_19])
      (by simp [s1, Store.put])
  obtain ⟨s2, step2, hs2h, hs2Emb, hs2Out⟩ := regMap_emb_runs seekPage12 (embPage S) s1 run2Sub
  have hs2_nR : ∀ k : Fin 20, s2.reg (nR S k) = s.reg (nR S k) := fun k =>
    (hs2Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embPage S k j hj.symm)).trans (hs1_nR k)
  have hdisPS_Stk : pgStkRows.Disjoint stkRows := (rows_disj_union_right.mp hdisPS_FP).1
  have hdisPS_Rest : pgStkRows.Disjoint ownedRest := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisPS_FP).2).1
  have hdisPS_Fr : pgStkRows.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisPS_FP).2).2
  have hdisPS_Own : pgStkRows.Disjoint owned := by
    rw [hownSplit]; exact rows_disj_union_right.mpr ⟨hdisPS_Pg, hdisPS_Rest⟩
  have hs2HeapEq : s2.heap = (pgStkRows ∪ stkRows) ∪ (owned ∪ frame) := by
    rw [hs2h, ht2h, ← hs1HeapPg]; change pgStkRows ∪ s.heap = _
    rw [hheap, Finmap.union_assoc]
  -- Step 3: `Barrier.allocReg (nR S 1)` (`sf`)
  let sf := s2.heap.keys.sup Nat.succ
  have hsfFresh : sf ∉ s2.heap.keys := fun m => Nat.not_succ_le_self _ (Finset.le_sup (f := Nat.succ) m)
  let s3 : Store (NavRegs S) 12 := ⟨Function.update s2.reg (nR S 1) (.ptr sf), s2.heap.insert sf (fun _ => .nil)⟩
  have step3 : (Barrier.allocReg (nR S 1)).Runs s2 s3 1 (s2.size + 1) := Barrier.allocReg_runs s2 (nR S 1)
  have hsfNotPS : sf ∉ pgStkRows.keys := fun m =>
    hsfFresh (by rw [hs2HeapEq, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_left _ (Finset.mem_union_left _ m))
  have hsfNotStk : sf ∉ stkRows.keys := fun m =>
    hsfFresh (by rw [hs2HeapEq, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_left _ (Finset.mem_union_right _ m))
  have hsfNotOwn : sf ∉ owned.keys := fun m =>
    hsfFresh (by rw [hs2HeapEq, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_left _ m))
  have hsfNotFr : sf ∉ frame.keys := fun m =>
    hsfFresh (by rw [hs2HeapEq, Finmap.keys_union, Finmap.keys_union, Finmap.keys_union]; exact Finset.mem_union_right _ (Finset.mem_union_right _ m))
  -- Step 4: populate `sf[0..3]`, advance `nR 11`, `nR 15`, read child's `r[0]` into `nR 0`
  let sfRow : Fin 12 → Word :=
    Function.update (Function.update (Function.update (Function.update (fun _ => .nil)
      0 (.ptr (addr u))) 1 (.ptr tipNd)) 2 (t2Sub.reg (pReg 2))) 3 (s.reg (nR S 11))
  let stkRows' : Rows 12 := Finmap.singleton sf sfRow ∪ (pgStkRows ∪ stkRows)
  have hdisSf_Rest : (Finmap.singleton sf sfRow).Disjoint (pgStkRows ∪ stkRows) := fun a h1 h2 => by
    have heq : a = sf := Finset.mem_singleton.mp (Finmap.keys_singleton .. ▸ Finmap.mem_keys.mpr h1)
    subst heq
    exact (Finmap.mem_union.mp h2).elim (fun m => hsfNotPS (Finmap.mem_keys.mpr m))
      (fun m => hsfNotStk (Finmap.mem_keys.mpr m))
  have hdisStk'_Own : stkRows'.Disjoint owned :=
    rows_disj_union_left.mpr ⟨fun a h1 h2 => by
      have heq : a = sf := Finset.mem_singleton.mp (Finmap.keys_singleton .. ▸ Finmap.mem_keys.mpr h1)
      subst heq; exact hsfNotOwn (Finmap.mem_keys.mpr h2),
      rows_disj_union_left.mpr ⟨hdisPS_Own, hdisSO⟩⟩
  have hdisStk'_Fr : stkRows'.Disjoint frame :=
    rows_disj_union_left.mpr ⟨fun a h1 h2 => by
      have heq : a = sf := Finset.mem_singleton.mp (Finmap.keys_singleton .. ▸ Finmap.mem_keys.mpr h1)
      subst heq; exact hsfNotFr (Finmap.mem_keys.mpr h2),
      rows_disj_union_left.mpr ⟨hdisPS_Fr, hdisSF⟩⟩
  have hinsHeapEq : s2.heap.insert sf sfRow = stkRows' ∪ (owned ∪ frame) := by
    rw [hs2HeapEq]; apply Finmap.ext_lookup; intro a
    by_cases ha : a = sf
    · subst ha
      rw [Finmap.lookup_insert, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl (Finmap.mem_keys.mp (by simp)))),
        Finmap.lookup_union_left (Finmap.mem_keys.mp (by simp)), Finmap.lookup_singleton_eq]
    · rw [Finmap.lookup_insert_of_ne _ ha]
      have hna : a ∉ Finmap.singleton sf sfRow := fun m => by
        have hk : (Finmap.singleton sf sfRow : Rows 12).keys = {sf} := Finmap.keys_singleton ..
        exact ha (Finset.mem_singleton.mp (hk ▸ Finmap.mem_keys.mpr m))
      by_cases hm : a ∈ pgStkRows ∪ stkRows
      · rw [Finmap.lookup_union_left hm, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hm)),
          Finmap.lookup_union_right hna]
      · have hns' : a ∉ stkRows' := fun m => (Finmap.mem_union.mp m).elim hna hm
        rw [Finmap.lookup_union_right hm, Finmap.lookup_union_right hns']
  -- Lookup child header row in `owned` to get `childDirW`
  have hchildHdr : ∃ chRow chDirW,
      owned.lookup (addr (nodeId h p.ret.1.entry.data)) = some chRow ∧
      chRow 0 = chDirW ∧
      (match h, p.ret.1.entry.data with
       | 0, _ => chDirW = .nil
       | _ + 1, ch => chDirW = .ptr (pgSlot ch.1).root) := by
    cases h with
    | zero =>
      obtain ⟨r, rd, r0', _⟩ := htCh.1.hdr
      exact ⟨r, .nil, rd, r0', rfl⟩
    | succ k =>
      obtain ⟨r, rd, r0', _⟩ := htCh.1.hdr
      exact ⟨r, .ptr (pgSlot p.ret.1.entry.data.1).root, rd, r0', rfl⟩
  obtain ⟨chRow, chDirW, hchRd, hch0, hchSpec⟩ := hchildHdr
  have hchRdIns : (s2.heap.insert sf sfRow).lookup (addr (nodeId h p.ret.1.entry.data)) = some chRow := by
    rw [hinsHeapEq, Finmap.lookup_union_right (fun m => hdisStk'_Own _ m (Finmap.mem_of_lookup_eq_some hchRd)),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hchRd), hchRd]
  let s4 : Store (NavRegs S) 12 :=
    (((s3.put (nR S 11) (.ptr sf)).put (nR S 15) (.ptr (addr (nodeId h p.ret.1.entry.data)))).put
      (nR S 0) chDirW) |> fun st0 => ⟨st0.reg, s2.heap.insert sf sfRow⟩
  have hs3_1 : s3.reg (nR S 1) = .ptr sf := Function.update_self ..
  have hs3_15 : s3.reg (nR S 15) = .ptr (addr u) := (Function.update_of_ne (nR_ne (by decide : (15 : Fin 20) ≠ 1)) ..).trans ((hs2_nR 15).trans r15)
  have hs3_11 : s3.reg (nR S 11) = s.reg (nR S 11) := (Function.update_of_ne (nR_ne (by decide : (11 : Fin 20) ≠ 1)) ..).trans (hs2_nR 11)
  have hs3_e0 : s3.reg (embPage S (pReg 0)) = .ptr tipNd :=
    (Function.update_of_ne (nR_ne_embPage S 1 _).symm ..).trans ((hs2Emb (pReg 0)).trans ht2_0)
  have hs3_e2 : s3.reg (embPage S (pReg 2)) = t2Sub.reg (pReg 2) :=
    (Function.update_of_ne (nR_ne_embPage S 1 _).symm ..).trans (hs2Emb (pReg 2))
  have hs3_e3 : s3.reg (embPage S (pReg 3)) = .ptr (addr (nodeId h p.ret.1.entry.data)) :=
    (Function.update_of_ne (nR_ne_embPage S 1 _).symm ..).trans ((hs2Emb (pReg 3)).trans ht2_3)
  have hs3_sf : s3.heap.lookup sf = some (fun _ => .nil) := Finmap.lookup_insert ..
  have hev4 : (ops [.write (nR S 1) 0 (nR S 15),
           .write (nR S 1) 1 (embPage S (pReg 0)),
           .write (nR S 1) 2 (embPage S (pReg 2)),
           .write (nR S 1) 3 (nR S 11),
           .assignment (.copy (nR S 1) (nR S 11)),
           .assignment (.copy (embPage S (pReg 3)) (nR S 15)),
           .read (nR S 15) 0 (nR S 0)] : Script (NavRegs S) 12).exec s3 = some s4 := by
    simp only [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
      hs3_1, hs3_15, hs3_11, hs3_e0, hs3_e2, hs3_e3, hs3_sf,
      Finmap.lookup_insert,
      Function.update_of_ne (nR_ne_embPage S 11 _).symm,
      Function.update_self, Option.bind_some, Pure.pure, Bind.bind]
    have hins3 :
        ((((s3.heap.insert sf (Function.update (fun _ : Fin 12 => Word.nil) 0 (.ptr (addr u)))).insert
          sf (Function.update (Function.update (fun _ : Fin 12 => Word.nil) 0 (.ptr (addr u))) 1 (.ptr tipNd))).insert
          sf (Function.update (Function.update (Function.update (fun _ : Fin 12 => Word.nil) 0 (.ptr (addr u))) 1 (.ptr tipNd)) 2 (t2Sub.reg (pReg 2)))).insert
          sf (Function.update (Function.update (Function.update (Function.update (fun _ : Fin 12 => Word.nil) 0 (.ptr (addr u))) 1 (.ptr tipNd)) 2 (t2Sub.reg (pReg 2))) 3 (s.reg (nR S 11)))) =
        s2.heap.insert sf sfRow := by
      simp only [s3, Finmap.insert_insert]; rfl
    rw [hins3, hchRdIns]
    simp only [Option.bind_some, hch0]
    rfl
  have step4 := ((ops _).sound (nR S 17) hev4).1
  -- Step 5: `setFlag S (nR S 0) (nR S 19) (nR S 14)`
  have hs4_19 : s4.reg (nR S 19) = .nil := by
    simp [s4, s3, Store.put, nR_eq_iff, hs2_nR 19, r19]
  have step5 := setFlag_runs S (nR S 0) (nR S 19) (nR S 14) s4 hs4_19
  let t := s4.put (nR S 14) (if s4.reg (nR S 0) = .nil then .scalar 1 else .nil)
  have hfull := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2
    (Routine.seq_runs (nR S 17) step3
    (Routine.seq_runs (nR S 17) step4 step5)))
  -- Sizes & costs
  have hs1Sz : s1.size = s.size := rfl
  have hsub1Sz : (Store.mk (s1.reg ∘ embPage S) s1.heap).size = s.size := rfl
  have hs2Sz : s2.size ≤ s.size + p.ret.1.path.length := by
    have := step2.output_size; dsimp only [p] at this ⊢; exact this
  have hs3Sz : s3.size = s2.size + 1 := by
    change (s2.heap.insert sf _).keys.card = s2.heap.keys.card + 1
    rw [rows_keys_insert, Finset.card_insert_of_notMem hsfFresh]
  have hs4Sz : s4.size = s3.size := by
    change (s2.heap.insert sf sfRow).keys.card = (s2.heap.insert sf _).keys.card
    rw [rows_keys_insert, rows_keys_insert]
  have hstkCard : stkRows'.keys.card = stkRows.keys.card + p.ret.1.path.length + 1 := by
    rw [rows_union_card hdisSf_Rest, rows_union_card hdisPS_Stk, Finmap.keys_singleton, Finset.card_singleton,
      hpgStkKeys, List.toFinset_card_of_nodup hpgStk.meta_.1, hpgStk.meta_.2.1]
    dsimp only [p]; omega
  have hcost1 : (ops [.assignment (.copy (nR S 0) (embPage S (pReg 0))),
           .assignment (.copy (nR S 10) (embPage S (pReg 1))),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).cost ≤ 8 := by
    simp [ops, Script.cost]
  have hcost4 : (ops [.write (nR S 1) 0 (nR S 15),
           .write (nR S 1) 1 (embPage S (pReg 0)),
           .write (nR S 1) 2 (embPage S (pReg 2)),
           .write (nR S 1) 3 (nR S 11),
           .assignment (.copy (nR S 1) (nR S 11)),
           .assignment (.copy (embPage S (pReg 3)) (nR S 15)),
           .read (nR S 15) 0 (nR S 0)] : Script (NavRegs S) 12).cost ≤ 14 := by
    simp [ops, Script.cost]
  have ht_11 : t.reg (nR S 11) = .ptr sf := by
    simp [t, s4, Store.put, nR_eq_iff]
  have ht_0 : t.reg (nR S 0) = chDirW := by
    simp [t, s4, Store.put, nR_eq_iff]
  have ht_14 : t.reg (nR S 14) = if chDirW = .nil then .scalar 1 else .nil := by
    simp [t, s4, Store.put]
  refine ⟨t, stkRows', _,
    hfull.mono le_rfl (by simp only [max_le_iff]; rw [hsub1Sz]; dsimp only [p] at hs2Sz ⊢; exact ⟨by omega, by omega, by omega, by omega, by omega⟩),
    by dsimp only [p]; omega, hinsHeapEq, hdisStk'_Own, hdisStk'_Fr, hstkCard,
    ht_11.symm ▸ AscentStack.step ⟨by simp [sfRow], by simp [sfRow], by simp [sfRow], by simp [sfRow]⟩
      hsfNotPS hsfNotStk hdisPS_Stk hpgStkKeys htip hpgStk hastk,
    hanc', hlnkCh, hvalCh, htCh,
    by simp [t, s4, Store.put, nR_eq_iff],
    ?_, fun k hk => ?_⟩
  · cases h with
    | zero =>
      dsimp only [descendReg014] at hchSpec ⊢; rw [hchSpec] at ht_0 ht_14; exact ⟨ht_0, by simpa using ht_14⟩
    | succ k =>
      dsimp only [descendReg014] at hchSpec ⊢; rw [hchSpec] at ht_0 ht_14; exact ⟨ht_0, by simpa using ht_14⟩
  · have hne14 : k ≠ 14 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
    have hne0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
    have hne15 : k ≠ 15 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
    have hne11 : k ≠ 11 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
    have hne1 : k ≠ 1 := by rcases hk with rfl | rfl | rfl | rfl | rfl <;> decide
    simp [t, s4, s3, Store.put, nR_ne hne14, nR_ne hne0, nR_ne hne15, nR_ne hne11, nR_ne hne1, hs2_nR k]

/-- Every `AscentStack` supported by `AscentNodesOk` uses at most `nonFleet` total cells! -/
theorem ascentStack_card_le_nonFleet {S : PhysSecondary hp X}
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned resSet lineSet slot
      nodeArW lineArW nodeOrder lineOrder db bounds liveNodes extents}
    {h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {up : AscentPath h cur hRoot tRoot} {stkRows : Rows 12} {stkW : Word}
    (hst : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    (hsub : ∀ u ∈ up.outsideNodes, u ∈ liveNodes)
    (hnd : up.outsideNodes.Nodup)
    (hanc : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up)
    (hastk : AscentStack addr pgSlot tickets stkRows stkW up) :
    stkRows.keys.card ≤ nonFleet owned resSet slot := by
  have hsum : stkRows.keys.card ≤ ∑ u ∈ up.outsideNodes.toFinset, (pgSlot u).rows.keys.card := by
    induction hastk with
    | top => simp [AscentPath.outsideNodes]
    | @step h0 hRoot0 cur0 tRoot0 u st focus hcur hclose up0 sf tipNd tipSet sfRow
        pgStkRows restStkRows pgStkW prevSfW pgStkAddrs
        _ hsfDisPg hsfDisRest hdisPgRest hpgStkKeys htip hpgStk _ ih =>
      obtain ⟨_, _, _, _, _, hpgAt, _, _, hanc0⟩ := hanc
      simp only [AscentPath.outsideNodes, List.cons_append] at hnd hsub ⊢
      obtain ⟨huNotRest, hrestNd⟩ := List.nodup_cons.mp hnd
      have hupNd : up0.outsideNodes.Nodup := (List.nodup_append.mp hrestNd).2.1
      have hih := ih (fun v hv => hsub v (List.mem_cons_of_mem _ (List.mem_append_right _ hv))) hupNd hanc0
      have hdis1 : (Finmap.singleton sf sfRow).Disjoint (pgStkRows ∪ restStkRows) := fun x hx1 hx2 => by
        have hxeq : x = sf := Finset.mem_singleton.mp (Finmap.keys_singleton .. ▸ Finmap.mem_keys.mpr hx1)
        subst hxeq
        exact (Finmap.mem_union.mp hx2).elim
          (fun hm => hsfDisPg (Finmap.mem_keys.mpr hm))
          (fun hm => hsfDisRest (Finmap.mem_keys.mpr hm))
      have hcardStk : (Finmap.singleton sf sfRow ∪ (pgStkRows ∪ restStkRows)).keys.card =
          1 + pgStkAddrs.length + restStkRows.keys.card := by
        rw [rows_union_card hdis1, rows_union_card hdisPgRest, Finmap.keys_singleton, Finset.card_singleton,
          hpgStkKeys, List.toFinset_card_of_nodup hpgStk.meta_.1]
        omega
      have hlenLe : 1 + pgStkAddrs.length ≤ (pgSlot u).rows.keys.card := by
        have h1 := seekStack_len_le_card hpgStk
        have h2 : pgStkAddrs.length = focus.path.length := hpgStk.meta_.2.1
        have h3 : 1 ≤ tipSet.card := Finset.card_pos.mpr ⟨tipNd, htip.root_mem⟩
        rw [hpgAt.keys]; omega
      have huNotUp : u ∉ up0.outsideNodes.toFinset := fun hm =>
        huNotRest (List.mem_append_right _ (List.mem_toFinset.mp hm))
      have hsubSet : insert u up0.outsideNodes.toFinset ⊆
          (u :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h0 c.data)) ++
            up0.outsideNodes)).toFinset := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxUp
        · exact List.mem_toFinset.mpr List.mem_cons_self
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_toFinset.mp hxUp)))
      have hsumLe := Finset.sum_le_sum_of_subset (f := fun v => (pgSlot v).rows.keys.card) hsubSet
      rw [Finset.sum_insert huNotUp] at hsumLe
      omega
  have hdis : Set.PairwiseDisjoint (↑up.outsideNodes.toFinset : Set ℕ) (fun u => (pgSlot u).rows.keys) := by
    intro u hu v hv hne
    exact (hst.nodeOwnDisj u (hsub u (List.mem_toFinset.mp hu)) v (hsub v (List.mem_toFinset.mp hv)) hne).mono
      Finset.subset_union_right Finset.subset_union_right
  refine hsum.trans ?_
  rw [← Finset.card_biUnion hdis, nonFleet, hst.ownedPartition]
  refine Finset.card_le_card fun x hx => ?_
  obtain ⟨u, hu, hxU⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr (hsub u (List.mem_toFinset.mp hu)),
      Finset.mem_union_right _ hxU⟩)))

private theorem putDescendLoop_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {hRoot : ℕ} {tRoot : RecordKeys.Tree hRoot} {extents : ℕ → RecordKeys.Site}
    {x : RecordKeys.Key} {fb : RecordKeys.Row} {aKey uFb : ℕ}
    (hst : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes)
    (hdisOF : owned.Disjoint frame)
    (hrootSub : ∀ u ∈ treeNodes hRoot tRoot, u ∈ liveNodes)
    (hrootNd : (treeNodes hRoot tRoot).Nodup)
    (hx : KeyOwned12 tickets frame aKey x) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (hfb : PointAt12 frame uFb fb) (hfbV : fb.Valid tag) :
    ∀ (h : ℕ) (cur : RecordKeys.Tree h) (hlnk : treePageLinked h cur)
      (up : AscentPath h cur hRoot tRoot) (stkRows : Rows 12) (s : Store (NavRegs S) 12),
      s.heap = stkRows ∪ (owned ∪ frame) →
      stkRows.Disjoint owned → stkRows.Disjoint frame →
      TreeAt12 c addr loExt hiExt pgSlot tickets owned extents h cur →
      treeValidKeys tag h cur →
      AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up →
      AscentStack addr pgSlot tickets stkRows (s.reg (nR S 11)) up →
      s.reg (nR S 10) = .ptr aKey →
      s.reg (nR S 15) = .ptr (addr (nodeId h cur)) →
      descendReg014 S pgSlot s h cur →
      s.reg (nR S 18) = .ptr uFb →
      s.reg (nR S 19) = .nil →
      let d := up.descend x hlnk
      ∃ (t : Store (NavRegs S) 12) (stkRows' : Rows 12) (work : ℕ),
        (Routine.repeatWhile (.equal (nR S 14) (nR S 19)) (nR S 17) (putDescendBody S)).Runs s t work
          (frame.keys.card + 2 * nonFleet owned resSet slot + fleetCap resSet slot + 2) ∧
        work ≤ (cmpClock12 + 100) * d.2.2 + 2 ∧
        t.heap = stkRows' ∪ (owned ∪ frame) ∧
        stkRows'.Disjoint owned ∧ stkRows'.Disjoint frame ∧
        AscentStack addr pgSlot tickets stkRows' (t.reg (nR S 11)) d.2.1 ∧
        AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents d.2.1 ∧
        TreeAt12 c addr loExt hiExt pgSlot tickets owned extents 0 d.1 ∧
        treeValidKeys tag 0 d.1 ∧
        t.reg (nR S 15) = .ptr (addr d.1.1) ∧
        (∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  have hszBound : ∀ {h : ℕ} {cur : RecordKeys.Tree h} {up : AscentPath h cur hRoot tRoot}
      {stkRows : Rows 12} {s : Store (NavRegs S) 12},
      s.heap = stkRows ∪ (owned ∪ frame) → stkRows.Disjoint owned → stkRows.Disjoint frame →
      AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents up →
      AscentStack addr pgSlot tickets stkRows (s.reg (nR S 11)) up →
      s.size ≤ frame.keys.card + 2 * nonFleet owned resSet slot + fleetCap resSet slot := by
    intro h cur up stkRows s hheap hdisSO hdisSF hanc hastk
    have hndOut : up.outsideNodes.Nodup := (List.nodup_append.mp (up.nodup_outside_and_cur hrootNd)).1
    have hsubOut : ∀ v ∈ up.outsideNodes, v ∈ liveNodes := fun v hv =>
      hrootSub v ((up.mem_outside_or_cur v).mpr (.inl hv))
    have hstkLe := ascentStack_card_le_nonFleet hst hsubOut hndOut hanc hastk
    have hownLe := hst.bkt.owned_card_le
    change s.heap.keys.card ≤ _
    rw [hheap, rows_union_card (rows_disj_union_right.mpr ⟨hdisSO, hdisSF⟩), rows_union_card hdisOF]
    omega
  intro h
  induction h with
  | zero =>
    intro cur hlnk up stkRows s hheap hdisSO hdisSF ht hval hanc hastk r10 r15 r014 r18 r19
    have hstop : (Comparison.equal (nR S 14) (nR S 19)).target s = some false := by
      simp [Comparison.target, r014.2, r19]
    have hsSz := hszBound hheap hdisSO hdisSF hanc hastk
    refine ⟨s, stkRows, 1, (Routine.while_done (reg := nR S 17) hstop).mono le_rfl (by omega),
      by simp [AscentPath.descend], hheap, hdisSO, hdisSF, hastk, hanc, ht, hval, r15, fun _ _ => rfl⟩
  | succ h ih =>
    intro cur hlnk up stkRows s hheap hdisSO hdisSF ht hval hanc hastk r10 r15 r014 r18 r19
    rcases cur with ⟨u, st⟩
    have hgo : (Comparison.equal (nR S 14) (nR S 19)).target s = some true := by
      simp [Comparison.target, r014.2, r19]
    have huRoot : u ∈ treeNodes hRoot tRoot :=
      (up.mem_outside_or_cur u).mpr (.inr List.mem_cons_self)
    obtain ⟨s1, stkRows1, wBody, runBody, hwBody, hs1h, hdis1O, hdis1F, hstepCard, hastk1, hanc1,
        hlnkCh, hvalCh, htCh, hs1_15, hs1_014, hs1Keep⟩ :=
      putDescendBody_runs S s hheap hdisSO hdisSF hdisOF hst (hrootSub u huRoot)
        ht hlnk hval hanc hastk hx vx hfb hfbV r014.1 r10 r15 r18 r19
    obtain ⟨t, stkRows', wRest, runRest, hwRest, hth, hdis'O, hdis'F, hastk', hanc', htLeaf, hvalLeaf, ht15, htKeep⟩ :=
      ih _ hlnkCh _ stkRows1 s1 hs1h hdis1O hdis1F htCh hvalCh hanc1 hastk1
        ((hs1Keep 10 (.inr (.inr (.inl rfl)))).trans r10) hs1_15 hs1_014
        ((hs1Keep 18 (.inr (.inr (.inr (.inl rfl))))).trans r18)
        ((hs1Keep 19 (.inr (.inr (.inr (.inr rfl))))).trans r19)
    have htot := Routine.while_step hgo runBody runRest
    let hp := RecordKeys.Page.seek x st.dir []
    have hp1 : 1 ≤ hp.ret.2 := page_seek_ret2_pos x st.dir []
    have hpLe : hp.ret.2 ≤ hp.time := page_seek_ret2_le_time x st.dir []
    have hs1SzLe := hszBound hs1h hdis1O hdis1F hanc1 hastk1
    have hsSzLe : s.size + hp.ret.1.path.length + 1 ≤
        frame.keys.card + 2 * nonFleet owned resSet slot + fleetCap resSet slot + 2 := by
      have hs1Eq : s1.size = s.size + hp.ret.1.path.length + 1 := by
        change s1.heap.keys.card = s.heap.keys.card + _ + 1
        rw [hs1h, hheap, rows_union_card (rows_disj_union_right.mpr ⟨hdis1O, hdis1F⟩),
          rows_union_card (rows_disj_union_right.mpr ⟨hdisSO, hdisSF⟩), hstepCard]
        dsimp only [hp]; omega
      omega
    refine ⟨t, stkRows', _,
      htot.mono le_rfl (by simp only [max_le_iff]; dsimp only [hp] at hsSzLe ⊢; exact ⟨⟨by omega, by omega⟩, ⟨by omega, le_rfl⟩⟩),
      ?_, hth, hdis'O, hdis'F, hastk', hanc', htLeaf, hvalLeaf, ht15,
      fun k hk => (htKeep k hk).trans (hs1Keep k hk)⟩
    dsimp only [AscentPath.descend]
    have hmul : (cmpClock12 + 60) * hp.ret.2 + 30 + 2 ≤ (cmpClock12 + 100) * hp.time := by
      have : 40 * 1 ≤ 40 * hp.ret.2 := Nat.mul_le_mul_left 40 hp1
      have : (cmpClock12 + 100) * hp.ret.2 ≤ (cmpClock12 + 100) * hp.time := Nat.mul_le_mul_left _ hpLe
      rw [Nat.add_mul] at this ⊢; omega
    dsimp only [hp] at hmul
    rw [Nat.mul_add]
    omega

theorem putDescend_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned frame
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m hRoot tRoot aKey uFb}
    {x : RecordKeys.Key} {fb : RecordKeys.Row}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = owned ∪ frame) (hdisOF : owned.Disjoint frame)
    (hn : NavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot rootW nodeArW lineArW nodeOrder lineOrder m)
    (hlive : m.tree.root = .live hRoot tRoot)
    (hlnk : treePageLinked hRoot tRoot) (hval : treeValidKeys tag hRoot tRoot)
    (hx : KeyOwned12 tickets frame aKey x) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (hfb : PointAt12 frame uFb fb) (hfbV : fb.Valid tag)
    (r10 : s.reg (nR S 10) = .ptr aKey)
    (r15 : s.reg (nR S 15) = rootW)
    (r18 : s.reg (nR S 18) = .ptr uFb)
    (r19 : s.reg (nR S 19) = .nil) :
    let d := (AscentPath.top (t := tRoot)).descend x hlnk
    ∃ (t : Store (NavRegs S) 12) (stkRows : Rows 12) (work : ℕ),
      (putDescend S).Runs s t work
        (frame.keys.card + 2 * nonFleet owned resSet slot + fleetCap resSet slot + 2) ∧
      work ≤ (cmpClock12 + 100) * d.2.2 + 12 ∧
      t.heap = stkRows ∪ (owned ∪ frame) ∧
      stkRows.Disjoint owned ∧ stkRows.Disjoint frame ∧
      AscentStack addr pgSlot tickets stkRows (t.reg (nR S 11)) d.2.1 ∧
      AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned m.tree.extents d.2.1 ∧
      TreeAt12 c addr loExt hiExt pgSlot tickets owned m.tree.extents 0 d.1 ∧
      treeValidKeys tag 0 d.1 ∧
      t.reg (nR S 15) = .ptr (addr d.1.1) ∧
      (∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  have hrtAt := hn.tree
  rw [hlive] at hrtAt
  obtain ⟨hrootW, htRoot⟩ := hrtAt
  have hrootHdr : ∃ rRow rDirW,
      owned.lookup (addr (nodeId hRoot tRoot)) = some rRow ∧
      rRow 0 = rDirW ∧
      (match hRoot, tRoot with
       | 0, _ => rDirW = .nil
       | _ + 1, ch => rDirW = .ptr (pgSlot ch.1).root) := by
    cases hRoot with
    | zero => obtain ⟨r, rd, r0', _⟩ := htRoot.1.hdr; exact ⟨r, .nil, rd, r0', rfl⟩
    | succ k => obtain ⟨r, rd, r0', _⟩ := htRoot.1.hdr; exact ⟨r, .ptr (pgSlot tRoot.1).root, rd, r0', rfl⟩
  obtain ⟨rRow, rDirW, hrRd, hr0, hrSpec⟩ := hrootHdr
  have hrRdS : s.heap.lookup (addr (nodeId hRoot tRoot)) = some rRow := by
    rw [hheap, Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hrRd), hrRd]
  let s1 := (s.put (nR S 11) .nil).put (nR S 0) rDirW
  have hev1 : (ops [.assignment (.clear (nR S 11)), .read (nR S 15) 0 (nR S 0)] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r15, hrootW, hrRdS, hr0,
      nR_ne (by decide : (15 : Fin 20) ≠ 11), s1]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1_19 : s1.reg (nR S 19) = .nil := by
    simp [s1, Store.put, nR_eq_iff, r19]
  have hs1_0 : s1.reg (nR S 0) = rDirW := by simp [s1, Store.put]
  have step2 := setFlag_runs S (nR S 0) (nR S 19) (nR S 14) s1 hs1_19
  rw [hs1_0] at step2
  let s2 := s1.put (nR S 14) (if rDirW = .nil then .scalar 1 else .nil)
  have hst := navRep_toStructInv hn
  have hrootNodesEq : rootNodes m.tree.root = treeNodes hRoot tRoot := by rw [hlive]; rfl
  have hs2Heap : s2.heap = ∅ ∪ (owned ∪ frame) := by simp [s2, s1, Store.put, hheap]
  have hs2Keep : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 15 ∨ k = 18 ∨ k = 19 →
      s2.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [s2, s1, Store.put, nR_eq_iff]
  have hs2_014 : descendReg014 S pgSlot s2 hRoot tRoot := by
    have h0 : s2.reg (nR S 0) = rDirW := by simp [s2, s1, Store.put, nR_eq_iff]
    have h14 : s2.reg (nR S 14) = if rDirW = .nil then .scalar 1 else .nil := by simp [s2, Store.put]
    cases hRoot with
    | zero => dsimp only [descendReg014] at hrSpec ⊢; rw [hrSpec] at h0 h14; exact ⟨h0, by simpa using h14⟩
    | succ k => dsimp only [descendReg014] at hrSpec ⊢; rw [hrSpec] at h0 h14; exact ⟨h0, by simpa using h14⟩
  obtain ⟨t, stkRows, wL, runL, hwL, hth, hdisSO, hdisSF, hastk, hanc, htLeaf, hvalLeaf, ht15, htKeep⟩ :=
    putDescendLoop_runs S hst hdisOF (fun u hu => hrootNodesEq ▸ hu) (hrootNodesEq ▸ hn.nodesNd)
      hx vx hfb hfbV hRoot tRoot hlnk .top ∅ s2 hs2Heap
      (by intro a ha; cases ha) (by intro a ha; cases ha) htRoot hval trivial
      (by
        have h11 : s2.reg (nR S 11) = .nil := by simp [s2, s1, Store.put, nR_eq_iff]
        rw [h11]; exact .top)
      ((hs2Keep 10 (.inr (.inr (.inl rfl)))).trans r10)
      ((hs2Keep 15 (.inr (.inr (.inr (.inl rfl))))).trans (r15.trans hrootW))
      hs2_014
      ((hs2Keep 18 (.inr (.inr (.inr (.inr (.inl rfl)))))).trans r18)
      ((hs2Keep 19 (.inr (.inr (.inr (.inr (.inr rfl)))))).trans r19)
  have htot := Routine.seq_runs (nR S 17) (Routine.seq_runs (nR S 17) step1 step2) runL
  have hs0Sz : s.size ≤ frame.keys.card + 2 * nonFleet owned resSet slot + fleetCap resSet slot + 2 := by
    change s.heap.keys.card ≤ _
    rw [hheap, rows_union_card hdisOF]; have := hn.bkt.owned_card_le; omega
  have hs1Sz : s1.size = s.size := rfl
  have hcost1 : (ops [.assignment (.clear (nR S 11)), .read (nR S 15) 0 (nR S 0)] : Script (NavRegs S) 12).cost ≤ 4 := by
    simp [ops, Script.cost]
  refine ⟨t, stkRows, _,
    htot.mono le_rfl (by simp only [max_le_iff]; exact ⟨⟨by omega, by omega⟩, le_rfl⟩),
    by omega, hth, hdisSO, hdisSF, hastk, hanc, htLeaf, hvalLeaf, ht15,
    fun k hk => (htKeep k hk).trans (hs2Keep k (by rcases hk with rfl | rfl | rfl | rfl | rfl <;> simp))⟩

end PutDescend

/-! ### 4. `putLeaf S`: Leaf Comparison & Optional Fresh Leaf Allocation -/

section PutLeaf
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

/-- Allocate a fresh leaf node storing key `nR 10` (`x`) via `allocDirNode S`. -/
def putLeafAlloc (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (nR S 10) (nR S 0)),
           .assignment (.copy (nR S 10) (nR S 1)),
           .assignment (.clear (nR S 2)),
           .assignment (.clear (nR S 3)),
           .assignment (.constant 0 (nR S 4))] : Script (NavRegs S) 12).code (nR S 17))
    (allocDirNode S)

/-- Compare `x` (`nR 10`) against leaf key (`nR 15[5]`), initialize `evHead = nR 16 := .nil`
and `evTail = nR 14 := .nil`, and set `(resA = nR 12, resB = nR 13)` matching `RecordKeys.initial`. -/
def putLeaf (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (nR S 10) (embPage S (pReg 0))),
           .read (nR S 15) 5 (embPage S (pReg 1)),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19))),
           .assignment (.clear (nR S 14)),
           .assignment (.clear (nR S 16)),
           .assignment (.constant 0 (nR S 0))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program (runCmpKK 0 1) (embPage S))
    (.branch (.less (embPage S (pReg 15)) (nR S 0))
      (.seq (nR S 17) (putLeafAlloc S)
        ((ops [.assignment (.copy (nR S 6) (nR S 12)),
               .assignment (.copy (nR S 15) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17)))
      (.branch (.less (nR S 0) (embPage S (pReg 15)))
        (.seq (nR S 17) (putLeafAlloc S)
          ((ops [.assignment (.copy (nR S 15) (nR S 12)),
                 .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17)))
        ((ops [.assignment (.copy (nR S 15) (nR S 12)),
               .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).code (nR S 17)))))

/-- Shared helper for the `.lt` and `.gt` allocation branches of `putLeaf`. -/
private theorem putLeaf_alloc_branch (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned stkRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds extents}
    {hRoot rootPar : ℕ} {leaf : RecordKeys.Tree 0} {tRoot : RecordKeys.Tree hRoot}
    {path : AscentPath 0 leaf hRoot tRoot} {x : RecordKeys.Key} {aKey : ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = stkRows ∪ (owned ∪ frame))
    (hdisSO : stkRows.Disjoint owned) (hdisSF : stkRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hst : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds (treeNodes hRoot tRoot))
    (hiso : PagesIsolated addr pgSlot owned resSet slot (treeNodes hRoot tRoot))
    (hrootNd : (treeNodes hRoot tRoot).Nodup)
    (hrootFresh : ∀ u ∈ treeNodes hRoot tRoot, u < rootPar)
    (htLeaf : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents 0 leaf)
    (hvalLeaf : treeValidKeys tag 0 leaf)
    (hanc : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents path)
    (hastk : AscentStack addr pgSlot tickets stkRows (s.reg (nR S 11)) path)
    (hx : KeyOwned12 tickets frame aKey x) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r10 : s.reg (nR S 10) = .ptr aKey)
    (r15 : s.reg (nR S 15) = .ptr (addr leaf.1))
    (r14 : s.reg (nR S 14) = .nil) (r16 : s.reg (nR S 16) = .nil)
    (isLt : Bool) :
    let uNew := rootPar + 1
    let res : Growth (RecordKeys.Tree 0) := if isLt then .two (uNew, x) leaf else .two leaf (uNew, x)
    let b : RecordKeys.Batch 0 := ⟨res, [], uNew + 1⟩
    let ws : List RecordKeys.Site := RecordKeys.writeRoots 0 res []
    let prog : Routine (NavRegs S) 12 :=
      .seq (nR S 17) (putLeafAlloc S)
        (if isLt then
          (ops [.assignment (.copy (nR S 6) (nR S 12)),
                .assignment (.copy (nR S 15) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17)
        else
          (ops [.assignment (.copy (nR S 15) (nR S 12)),
                .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17))
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (nodeArW' : Word)
      (nodeOrder' liveNodes' : List ℕ) (work : ℕ),
      prog.Runs s t work (s.size + S.spaceC + 9) ∧
      work ≤ S.rate + 205 ∧
      t.heap = stkRows ∪ (owned' ∪ frame) ∧
      stkRows.Disjoint owned' ∧ owned'.Disjoint frame ∧
      MidNavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' nodeArW' lineArW nodeOrder' lineOrder db bounds liveNodes' rootPar
        path b (RecordKeys.publish extents ws) ∧
      AscentStack addr' pgSlot' tickets stkRows (t.reg (nR S 11)) path ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' liveNodes' ∧
      ((∀ k ref i, e k ref i = .nil) → ∀ k ref i, e' k ref i = .nil) ∧
      nonFleet owned' resSet' slot' = nonFleet owned resSet slot + 7 ∧
      fleetCap resSet' slot' = fleetCap resSet slot + S.spaceC ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧
      t.reg (nR S 11) = s.reg (nR S 11) ∧
      (match isLt with
       | true => t.reg (nR S 12) = .ptr (addr' uNew) ∧ t.reg (nR S 13) = .ptr (addr' leaf.1)
       | false => t.reg (nR S 12) = .ptr (addr' leaf.1) ∧ t.reg (nR S 13) = .ptr (addr' uNew)) ∧
      t.reg (nR S 14) = .nil ∧ t.reg (nR S 16) = .nil ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  intro uNew res b ws prog
  -- Reassociate `s.heap = owned ∪ (stkRows ∪ frame)` for `allocDirNode S`
  let frameExt := stkRows ∪ frame
  have hdisO_FE : owned.Disjoint frameExt := rows_disj_union_right.mpr ⟨rows_disj_symm hdisSO, hdisOF⟩
  have hsHeapO : s.heap = owned ∪ frameExt := by
    rw [hheap, ← Finmap.union_assoc, union_comm_of_disj hdisSO, Finmap.union_assoc]
  -- Step 1: prep `nR 0..4`
  let s1 := ((((s.put (nR S 0) (.ptr aKey)).put (nR S 1) (.ptr aKey)).put (nR S 2) .nil).put
    (nR S 3) .nil).put (nR S 4) (.scalar 0)
  have hev1 : (ops [.assignment (.copy (nR S 10) (nR S 0)),
           .assignment (.copy (nR S 10) (nR S 1)),
           .assignment (.clear (nR S 2)),
           .assignment (.clear (nR S 3)),
           .assignment (.constant 0 (nR S 4))] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r10, nR_eq_iff, s1]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Keep : ∀ k : Fin 20, 5 ≤ k.val → s1.reg (nR S k) = s.reg (nR S k) := fun k hk => by
    have h0 : k ≠ 0 := fun e => by subst e; omega
    have h1 : k ≠ 1 := fun e => by subst e; omega
    have h2 : k ≠ 2 := fun e => by subst e; omega
    have h3 : k ≠ 3 := fun e => by subst e; omega
    have h4 : k ≠ 4 := fun e => by subst e; omega
    simp [s1, Store.put, nR_eq_iff, h0, h1, h2, h3, h4]
  -- Step 2: `allocDirNode S` for `uNew = rootPar + 1`
  have huNotRoot : uNew ∉ treeNodes hRoot tRoot := fun hm => by
    have := hrootFresh uNew hm; dsimp only [uNew] at this; omega
  have huFresh : Incidence.Ref.head uNew ∉ c.nodes.live := fun hm => huNotRoot ((hst.liveHeads uNew).mp hm)
  have huEmpty : db.heaps uNew = SecondaryStore.empty hp.toVerticalHeap := hst.freshEmpty uNew huNotRoot
  have hxS1 : KeyOwned12 tickets s1.heap aKey x := by
    have ⟨r0, rd0, _⟩ := hx
    refine hx.mono ?_
    change s.heap.lookup aKey = frame.lookup aKey
    have hns : aKey ∉ stkRows := fun m => hdisSF aKey m (Finmap.mem_of_lookup_eq_some rd0)
    have hno : aKey ∉ owned := fun m => hdisOF aKey m (Finmap.mem_of_lookup_eq_some rd0)
    rw [hheap, Finmap.lookup_union_right hns, Finmap.lookup_union_right hno]
  obtain ⟨s2, c', r, loE, hiE, aHdr, ownedR, regRows, owned', wA, runA, hwA, hs2h, hdisO'_FE,
      hrNotO, hloNotO, hhiNotO, hrNeLo, hrNeHi, hloNeHi, hownRKeys, hownRDisO, haNeR, haNeLo, haNeHi,
      hregDisO, hregDisOR, hrNotReg, hloNotReg, hhiNotReg, hc'Live, hc'Stable, hregCells, hown'Keys,
      hown'Old, hnodeU, hr10, hbkt', hnf', hcap', hcred', hs2_5, hs2_6, _, _, hs2Keep, hregCl6⟩ :=
    allocDirNode_runs S (loExt := loExt) (hiExt := hiExt) (u := uNew) (arity := 0)
      (dirW := .nil) (pgArW := .nil) (nodeArW := nodeArW)
      s1 hsHeapO hdisO_FE hst.bkt hst.ticketsSub hst.ticketsDisjFleet huFresh huEmpty hxS1 hxS1
      (fun _ h => by cases h) (fun _ h => by cases h)
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put, nR_eq_iff])
      (by simp [s1, Store.put])
      ((hs1Keep 5 (by decide)).trans r5)
  have hdisS_O' : stkRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp hdisO'_FE).1
  have hdisO'_F : owned'.Disjoint frame := (rows_disj_union_right.mp hdisO'_FE).2
  have hs2HeapEq : s2.heap = stkRows ∪ (owned' ∪ frame) := by
    rw [hs2h, ← Finmap.union_assoc, union_comm_of_disj (rows_disj_symm hdisS_O'), Finmap.union_assoc]
  -- Step 3: set `nR 12, nR 13`
  let t : Store (NavRegs S) 12 :=
    if isLt then (s2.put (nR S 12) (.ptr r)).put (nR S 13) (.ptr (addr leaf.1))
    else (s2.put (nR S 12) (.ptr (addr leaf.1))).put (nR S 13) (.ptr r)
  have hs2_15 : s2.reg (nR S 15) = .ptr (addr leaf.1) :=
    (hs2Keep 15 (by decide) (by decide)).trans ((hs1Keep 15 (by decide)).trans r15)
  have hstep3 : (if isLt then
          (ops [.assignment (.copy (nR S 6) (nR S 12)),
                .assignment (.copy (nR S 15) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17)
        else
          (ops [.assignment (.copy (nR S 15) (nR S 12)),
                .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).code (nR S 17)).Runs s2 t 4 s2.size := by
    cases isLt with
    | true =>
      have hev : (ops [.assignment (.copy (nR S 6) (nR S 12)),
            .assignment (.copy (nR S 15) (nR S 13))] : Script (NavRegs S) 12).exec s2 = some t := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_6, hs2_15, nR_eq_iff, t]
      exact ((ops _).sound (nR S 17) hev).1.mono (by simp [ops, Script.cost]) le_rfl
    | false =>
      have hev : (ops [.assignment (.copy (nR S 15) (nR S 12)),
            .assignment (.copy (nR S 6) (nR S 13))] : Script (NavRegs S) 12).exec s2 = some t := by
        simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs2_6, hs2_15, nR_eq_iff, t]
      exact ((ops _).sound (nR S 17) hev).1.mono (by simp [ops, Script.cost]) le_rfl
  have hfull : prog.Runs s t _ _ :=
    Routine.seq_runs (nR S 17) (Routine.seq_runs (nR S 17) step1 runA) hstep3
  -- Build `StructInv` and `MidNavRep`
  let emptyPg : PageSlot := ⟨∅, 0, .nil, []⟩
  have hEU : (∅ : Rows 12) ∪ owned = owned := Finmap.empty_union
  have hst1 := StructInv.add_node hst emptyPg rfl huNotRoot
    (by intro a ha; cases ha)
    (hEU.symm ▸ hrNotO) (hEU.symm ▸ hloNotO) (hEU.symm ▸ hhiNotO)
    hrNeLo hrNeHi hloNeHi hownRKeys (hEU.symm ▸ hownRDisO) haNeR haNeLo haNeHi
    (hEU.symm ▸ hregDisO) hregDisOR hrNotReg hloNotReg hhiNotReg
    hc'Live hc'Stable hregCells (hEU.symm ▸ hown'Keys)
    (fun j hj => by rw [hEU] at hj ⊢; exact hown'Old j hj) hr10 hbkt'
  let addr' := Function.update addr uNew r
  let loExt' := Function.update loExt uNew loE
  let hiExt' := Function.update hiExt uNew hiE
  let pgSlot' := Function.update pgSlot uNew emptyPg
  -- Check `publish extents ws = Function.update extents uNew (self 0 (uNew, x))`
  have hleafInRoot : leaf.1 ∈ treeNodes hRoot tRoot :=
    (path.mem_outside_or_cur leaf.1).mpr (.inr List.mem_cons_self)
  have hleafNeNew : leaf.1 ≠ uNew := fun eq => huNotRoot (eq ▸ hleafInRoot)
  have hpubEq : RecordKeys.publish extents ws = Function.update extents uNew (RecordKeys.self 0 (uNew, x)) := by
    funext v
    cases isLt with
    | true =>
      simp only [ws, res, ite_true, RecordKeys.writeRoots, RecordKeys.publish, RecordKeys.self]
      by_cases hvu : v = uNew
      · subst hvu; simp
      · rw [Function.update_of_ne hvu, Function.update_of_ne hvu]
        by_cases hvl : v = leaf.1
        · subst hvl; rw [Function.update_self, htLeaf.2.2]; rfl
        · rw [Function.update_of_ne hvl]
    | false =>
      simp only [ws, res, Bool.false_eq_true, ite_false, RecordKeys.writeRoots, RecordKeys.publish, RecordKeys.self]
      by_cases hvl : v = leaf.1
      · subst hvl
        rw [Function.update_self, Function.update_of_ne hleafNeNew, htLeaf.2.2]; rfl
      · rw [Function.update_of_ne hvl]
  -- Lift `AscentStack`, `AscentNodesOk`, and `htLeaf` across `allocDirNode`
  have hneNewOfRoot : ∀ v ∈ treeNodes hRoot tRoot, v ≠ uNew := fun v hv eq => huNotRoot (eq ▸ hv)
  have hneNewOut : ∀ v ∈ path.outsideNodes, v ≠ uNew := fun v hv =>
    hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inl hv))
  have holdStructSub : ∀ v ∈ treeNodes hRoot tRoot,
      addr v ∈ owned.keys ∧ loExt v ∈ owned.keys ∧ hiExt v ∈ owned.keys := fun v hv => by
    have hm : nodeOwnKeys addr loExt hiExt pgSlot v ⊆ owned.keys := fun a ha =>
      (Finset.mem_sdiff.mp (hst.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha⟩))))).1
    exact ⟨hm (by simp [nodeOwnKeys]), hm (by simp [nodeOwnKeys]), hm (by simp [nodeOwnKeys])⟩
  have hownOldNode : ∀ v ∈ treeNodes hRoot tRoot,
      owned'.lookup (addr v) = owned.lookup (addr v) ∧
      owned'.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned'.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned'.lookup i = owned.lookup i := fun v hv => by
    obtain ⟨h1, h2, h3⟩ := holdStructSub v hv
    refine ⟨hown'Old _ h1, hown'Old _ h2, hown'Old _ h3, fun i hi => ?_⟩
    have hiIn : i ∈ owned.keys :=
      (Finset.mem_sdiff.mp (hst.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, Finset.mem_union_right _ hi⟩))))).1
    exact hown'Old i hiIn
  have htLeaf' : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' (RecordKeys.publish extents ws) 0 leaf :=
    treeAt12_congr_full htLeaf
      (fun v hv => by
        have hvR := (path.mem_outside_or_cur v).mpr (.inr hv)
        exact hc'Stable none (.head v) ((hst.liveHeads v).mpr hvR))
      (fun v hv => Function.update_of_ne (hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inr hv))) ..)
      (fun v hv => Function.update_of_ne (hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inr hv))) ..)
      (fun v hv => Function.update_of_ne (hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inr hv))) ..)
      (fun v hv => Function.update_of_ne (hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inr hv))) ..)
      (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneNewOfRoot v ((path.mem_outside_or_cur v).mpr (.inr hv))) ..)
      (fun v hv => hownOldNode v ((path.mem_outside_or_cur v).mpr (.inr hv)))
  have htNew : TreeAt12 c' addr' loExt' hiExt' pgSlot' tickets owned' (RecordKeys.publish extents ws) 0 (uNew, x) :=
    ⟨hnodeU, by simp [pgSlot', emptyPg], by rw [hpubEq]; simp [RecordKeys.self]⟩
  have hanc' : AscentNodesOk c' addr' loExt' hiExt' pgSlot' tag tickets owned' (RecordKeys.publish extents ws) path :=
    hanc.mono
      (fun v hv => hc'Stable none (.head v) ((hst.liveHeads v).mpr ((path.mem_outside_or_cur v).mpr (.inl hv))))
      (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
      (Function.update_of_ne hleafNeNew ..)
      (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
      (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
      (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
      (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneNewOut v hv) ..)
      (fun v hv => hownOldNode v ((path.mem_outside_or_cur v).mpr (.inl hv)))
  have hastk' : AscentStack addr' pgSlot' tickets stkRows (s.reg (nR S 11)) path :=
    hastk.congr_nodes (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
      (Function.update_of_ne hleafNeNew ..) (fun v hv => Function.update_of_ne (hneNewOut v hv) ..)
  have hndPair := List.nodup_append.mp (path.nodup_outside_and_cur hrootNd)
  have hgrowthOk : GrowthTreeOk c' addr' loExt' hiExt' pgSlot' tag tickets owned' (RecordKeys.publish extents ws) 0 b.result := by
    cases isLt with
    | true => exact ⟨trivial, vx, htNew, trivial, hvalLeaf, htLeaf'⟩
    | false => exact ⟨trivial, hvalLeaf, htLeaf', trivial, vx, htNew⟩
  have hliveEq : (uNew :: treeNodes hRoot tRoot).toFinset =
      path.outsideNodes.toFinset ∪ (growthNodes 0 b.result).toFinset := by
    have hperm : (treeNodes hRoot tRoot).toFinset = path.outsideNodes.toFinset ∪ {leaf.1} := by
      ext v; rw [List.mem_toFinset, path.mem_outside_or_cur, Finset.mem_union, List.mem_toFinset, Finset.mem_singleton]
      simp [treeNodes]
    rw [List.toFinset_cons, hperm]
    cases isLt with
    | true =>
      ext v; simp only [b, res, ite_true, growthNodes, treeNodes, List.cons_append, List.nil_append,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
        Finset.notMem_empty, or_false]
      constructor
      · rintro (rfl | hOut | rfl)
        · exact .inr (.inl rfl)
        · exact .inl hOut
        · exact .inr (.inr rfl)
      · rintro (hOut | rfl | rfl)
        · exact .inr (.inl hOut)
        · exact .inl rfl
        · exact .inr (.inr rfl)
    | false =>
      ext v; simp only [b, res, Bool.false_eq_true, ite_false, growthNodes, treeNodes, List.cons_append, List.nil_append,
        List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.mem_union, Finset.mem_singleton,
        Finset.notMem_empty, or_false]
      constructor
      · rintro (rfl | hOut | rfl)
        · exact .inr (.inr rfl)
        · exact .inl hOut
        · exact .inr (.inl rfl)
      · rintro (hOut | rfl | rfl)
        · exact .inr (.inl hOut)
        · exact .inr (.inr rfl)
        · exact .inl rfl
  have hliveDisj : Disjoint path.outsideNodes.toFinset (growthNodes 0 b.result).toFinset := by
    rw [Finset.disjoint_left]; intro v hv1 hv2
    have hvOut : v ∈ path.outsideNodes := List.mem_toFinset.mp hv1
    have hvNeNew : v ≠ uNew := hneNewOut v hvOut
    have hvNeLeaf : v ≠ leaf.1 := fun eq => hndPair.2.2 v hvOut leaf.1 List.mem_cons_self eq
    cases isLt <;>
      (simp only [b, res, growthNodes, treeNodes, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
        Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false, ite_true, Bool.false_eq_true, ite_false] at hv2;
       rcases hv2 with rfl | rfl <;> contradiction)
  have hgrowthNd : (growthNodes 0 b.result).Nodup := by
    cases isLt <;> simp [b, res, growthNodes, treeNodes, hleafNeNew, hleafNeNew.symm]
  have hmid : MidNavRep S c' (Registry.Native.moreExtra e (.head uNew))
      addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      (insert r resSet) lineSet (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩)
      (.ptr r) lineArW (uNew :: nodeOrder) lineOrder db bounds (uNew :: treeNodes hRoot tRoot) rootPar
      path b (RecordKeys.publish extents ws) :=
    ⟨hst1, hgrowthOk, hanc', List.nodup_cons.mpr ⟨huNotRoot, hrootNd⟩, hliveEq, hliveDisj,
      hgrowthNd, hndPair.1,
      fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hold
        · exact ⟨by dsimp only [b, uNew]; omega, by dsimp only [uNew]; omega⟩
        · have := hrootFresh v hold; exact ⟨by dsimp only [b, uNew]; omega, by omega⟩,
      by dsimp only [b, uNew]; omega⟩
  -- Sizes, registers, and costs
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size ≤ s.size + S.spaceC + 9 := by
    have := runA.output_size; rw [hs1Sz] at this; exact this
  have hcost1 : (ops [.assignment (.copy (nR S 10) (nR S 0)),
           .assignment (.copy (nR S 10) (nR S 1)),
           .assignment (.clear (nR S 2)),
           .assignment (.clear (nR S 3)),
           .assignment (.constant 0 (nR S 4))] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  have htKeepAll : ∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
      t.reg (nR S k) = s2.reg (nR S k) := fun k hk => by
    have h12 : k ≠ 12 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have h13 : k ≠ 13 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    cases isLt <;> simp [t, Store.put, nR_eq_iff, h12, h13]
  have ht11 : t.reg (nR S 11) = s.reg (nR S 11) :=
    (htKeepAll 11 (by simp)).trans ((hs2Keep 11 (by decide) (by decide)).trans (hs1Keep 11 (by decide)))
  have ht14 : t.reg (nR S 14) = .nil :=
    (htKeepAll 14 (by simp)).trans ((hs2Keep 14 (by decide) (by decide)).trans ((hs1Keep 14 (by decide)).trans r14))
  have ht16 : t.reg (nR S 16) = .nil :=
    (htKeepAll 16 (by simp)).trans ((hs2Keep 16 (by decide) (by decide)).trans ((hs1Keep 16 (by decide)).trans r16))
  have htHeapEq : t.heap = stkRows ∪ (owned' ∪ frame) := by cases isLt <;> exact hs2HeapEq
  have hiso' : PagesIsolated addr' pgSlot' owned' (insert r resSet)
      (Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩) (uNew :: treeNodes hRoot tRoot) :=
    PagesIsolated.of_add_node emptyPg rfl hst hiso huNotRoot (by intro a ha; cases ha)
      (hEU.symm ▸ hrNotO) (hEU.symm ▸ hloNotO) (hEU.symm ▸ hhiNotO)
      hownRKeys (hEU.symm ▸ hownRDisO) (hEU.symm ▸ hregDisO) (hEU.symm ▸ hown'Keys)
      (fun j hj => by rw [hEU] at hj ⊢; exact hown'Old j hj) hnodeU hbkt' hregCl6
      (fun _ h => by cases h) (fun _ h => by cases h) (fun _ _ rd => by cases rd)
  refine ⟨t, c', Registry.Native.moreExtra e (.head uNew), addr', loExt', hiExt', pgSlot', owned',
    insert r resSet, Function.update slot r ⟨aHdr, S.emptyState, ownedR⟩, .ptr r,
    uNew :: nodeOrder, uNew :: treeNodes hRoot tRoot, _,
    hfull.mono le_rfl (by simp only [max_le_iff]; exact ⟨⟨by omega, by omega⟩, by omega⟩),
    by omega, htHeapEq, hdisS_O', hdisO'_F, hmid, ht11.symm ▸ hastk', hiso',
    fun he => moreExtra_nil he _,
    hnf', hcap', hcred', (htKeepAll 5 (by simp)).trans hs2_5, ht11, ?_, ht14, ht16, fun k hk => ?_⟩
  · cases isLt with
    | true =>
      exact ⟨by simp [t, Store.put, nR_eq_iff, addr'],
             by simp [t, Store.put, addr', Function.update_of_ne hleafNeNew]⟩
    | false =>
      exact ⟨by simp [t, Store.put, nR_eq_iff, addr', Function.update_of_ne hleafNeNew],
             by simp [t, Store.put, addr']⟩
  · have hge9 : k.val ≤ 4 ∨ 9 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hne17 : k ≠ 17 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have hge5 : 5 ≤ k.val := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    exact (htKeepAll k (by rcases hk with rfl | rfl | rfl | rfl <;> simp)).trans
      ((hs2Keep k hge9 hne17).trans (hs1Keep k hge5))

theorem putLeaf_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned stkRows frame
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds extents}
    {hRoot rootPar : ℕ} {leaf : RecordKeys.Tree 0} {tRoot : RecordKeys.Tree hRoot}
    {path : AscentPath 0 leaf hRoot tRoot} {x : RecordKeys.Key} {fb : RecordKeys.Row} {aKey uFb : ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = stkRows ∪ (owned ∪ frame))
    (hdisSO : stkRows.Disjoint owned) (hdisSF : stkRows.Disjoint frame) (hdisOF : owned.Disjoint frame)
    (hst : StructInv S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds (treeNodes hRoot tRoot))
    (hiso : PagesIsolated addr pgSlot owned resSet slot (treeNodes hRoot tRoot))
    (hrootNd : (treeNodes hRoot tRoot).Nodup)
    (hrootFresh : ∀ u ∈ treeNodes hRoot tRoot, u < rootPar)
    (htLeaf : TreeAt12 c addr loExt hiExt pgSlot tickets owned extents 0 leaf)
    (hvalLeaf : treeValidKeys tag 0 leaf)
    (hanc : AscentNodesOk c addr loExt hiExt pgSlot tag tickets owned extents path)
    (hastk : AscentStack addr pgSlot tickets stkRows (s.reg (nR S 11)) path)
    (hx : KeyOwned12 tickets frame aKey x) (vx : ∀ r ∈ x.origin, r.Valid tag)
    (hfb : PointAt12 frame uFb fb) (hfbV : fb.Valid tag)
    (r5 : s.reg (nR S 5) = nodeArW)
    (r10 : s.reg (nR S 10) = .ptr aKey)
    (r15 : s.reg (nR S 15) = .ptr (addr leaf.1))
    (r18 : s.reg (nR S 18) = .ptr uFb)
    (r19 : s.reg (nR S 19) = .nil) :
    let cmp := RecordKeys.test (.key x) (.key leaf.2)
    let lg0 := RecordKeys.initial x leaf (rootPar + 1) cmp.ret
    ∃ (t : Store (NavRegs S) 12) (c' : Registry.Native.Directory) (e' : Registry.Native.Extra)
      (addr' loExt' hiExt' : ℕ → ℕ) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12)
      (resSet' : Finset ℕ) (slot' : ℕ → Slot S) (nodeArW' : Word)
      (nodeOrder' liveNodes' : List ℕ) (work : ℕ),
      (putLeaf S).Runs s t work (s.size + S.spaceC + 9) ∧
      work ≤ S.rate + cmpClock12 + 250 ∧
      t.heap = stkRows ∪ (owned' ∪ frame) ∧
      stkRows.Disjoint owned' ∧ owned'.Disjoint frame ∧
      MidNavRep S c' e' addr' loExt' hiExt' loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet' lineSet slot' nodeArW' lineArW nodeOrder' lineOrder db bounds liveNodes' rootPar
        path lg0.batch (RecordKeys.publish extents lg0.writes) ∧
      AscentStack addr' pgSlot' tickets stkRows (t.reg (nR S 11)) path ∧
      EventQueue c' loExt' hiExt' ∅ false (t.reg (nR S 16)) (t.reg (nR S 14)) [] [] ∧
      PagesIsolated addr' pgSlot' owned' resSet' slot' liveNodes' ∧
      ((∀ k ref i, e k ref i = .nil) → ∀ k ref i, e' k ref i = .nil) ∧
      nonFleet owned resSet slot ≤ nonFleet owned' resSet' slot' ∧
      fleetCap resSet slot ≤ fleetCap resSet' slot' ∧
      fleetCredit resSet' slot' = fleetCredit resSet slot ∧
      t.reg (nR S 5) = nodeArW' ∧
      t.reg (nR S 11) = s.reg (nR S 11) ∧
      (match lg0.batch.result with
       | .one a => t.reg (nR S 12) = .ptr (addr' a.1) ∧ t.reg (nR S 13) = .nil
       | .two a b2 => t.reg (nR S 12) = .ptr (addr' a.1) ∧ t.reg (nR S 13) = .ptr (addr' b2.1)) ∧
      t.reg (nR S 14) = .nil ∧ t.reg (nR S 16) = .nil ∧
      (∀ k : Fin 20, k = 9 ∨ k = 10 ∨ k = 18 ∨ k = 19 → t.reg (nR S k) = s.reg (nR S k)) := by
  -- Step 1: prepare `runCmpKK` and clear `nR 14, 16`, set `nR 0 := 0`
  obtain ⟨lRow, hlRd, _, _, _, hl5, _, _, _, _, _⟩ := htLeaf.1.hdr
  have hlRdS : s.heap.lookup (addr leaf.1) = some lRow := by
    rw [hheap, Finmap.lookup_union_right (fun m => hdisSO _ m (Finmap.mem_of_lookup_eq_some hlRd)),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hlRd), hlRd]
  let s1 := ((((((s.put (embPage S (pReg 0)) (.ptr aKey)).put
    (embPage S (pReg 1)) (.ptr (loExt leaf.1))).put
    (embPage S (pReg 18)) (.ptr uFb)).put
    (embPage S (pReg 19)) .nil).put (nR S 14) .nil).put (nR S 16) .nil).put (nR S 0) (.scalar 0)
  have hev1 : (ops [.assignment (.copy (nR S 10) (embPage S (pReg 0))),
           .read (nR S 15) 5 (embPage S (pReg 1)),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19))),
           .assignment (.clear (nR S 14)),
           .assignment (.clear (nR S 16)),
           .assignment (.constant 0 (nR S 0))] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r10, r15, hlRdS, hl5, r18, r19,
      nR_ne_embPage, s1]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1Keep : ∀ k : Fin 20, k ≠ 0 → k ≠ 14 → k ≠ 16 → s1.reg (nR S k) = s.reg (nR S k) := fun k h0 h14 h16 => by
    simp [s1, Store.put, nR_eq_iff, nR_ne_embPage, h0, h14, h16]
  -- Step 2: `runCmpKK 0 1` via `embPage S`
  have htkS : ∀ i r, tickets.lookup i = some r → s1.heap.lookup i = some r := fun i r rd => by
    change s.heap.lookup i = some r
    have hio := hst.ticketsSub i r rd
    rw [hheap, Finmap.lookup_union_right (fun m => hdisSO _ m (Finmap.mem_of_lookup_eq_some hio)),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hio), hio]
  have hxAt : KeyAt12 s1.heap aKey x := hx.toKeyAt12 (fun i r rd => by
    change s.heap.lookup i = some r
    rw [hheap, Finmap.lookup_union_right (fun m => hdisSF _ m (Finmap.mem_of_lookup_eq_some rd)),
      Finmap.lookup_union_right (fun m => hdisOF _ m (Finmap.mem_of_lookup_eq_some rd)), rd]) htkS
  have hlAt : KeyAt12 s1.heap (loExt leaf.1) leaf.2 := htLeaf.1.loKey.toKeyAt12 (fun i r rd => by
    change s.heap.lookup i = some r
    rw [hheap, Finmap.lookup_union_right (fun m => hdisSO _ m (Finmap.mem_of_lookup_eq_some rd)),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some rd), rd]) htkS
  have hfbAt : PointAt12 s1.heap uFb fb := by
    obtain ⟨r0, rd0, hrest⟩ := hfb
    refine ⟨r0, ?_, hrest⟩
    change s.heap.lookup uFb = some r0
    rw [hheap, Finmap.lookup_union_right (fun m => hdisSF _ m (Finmap.mem_of_lookup_eq_some rd0)),
      Finmap.lookup_union_right (fun m => hdisOF _ m (Finmap.mem_of_lookup_eq_some rd0)), rd0]
  have hne0_1 : embPage S (pReg 0) ≠ embPage S (pReg 1) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne0_18 : embPage S (pReg 0) ≠ embPage S (pReg 18) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne0_19 : embPage S (pReg 0) ≠ embPage S (pReg 19) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne1_18 : embPage S (pReg 1) ≠ embPage S (pReg 18) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne1_19 : embPage S (pReg 1) ≠ embPage S (pReg 19) := (embPage S).injective.ne (pReg_ne (by decide))
  have hne18_19 : embPage S (pReg 18) ≠ embPage S (pReg 19) := (embPage S).injective.ne (pReg_ne (by decide))
  obtain ⟨t2Sub, run2Sub, ht2h, ht2_15, _⟩ :=
    runCmpKK_runs 0 1 ⟨s1.reg ∘ embPage S, s1.heap⟩ x leaf.2 fb tag hfbV vx hvalLeaf hxAt hlAt hfbAt
      (by simp [s1, Store.put, (nR_ne_embPage S _ _).symm, hne0_19, hne0_18, hne0_1])
      (by simp [s1, Store.put, (nR_ne_embPage S _ _).symm, hne1_19, hne1_18])
      (by simp [s1, Store.put, (nR_ne_embPage S _ _).symm, hne18_19])
  obtain ⟨s2, step2, hs2h, hs2Emb, hs2Out⟩ := regMap_emb_runs (runCmpKK 0 1) (embPage S) s1 run2Sub
  have hs2Heap : s2.heap = stkRows ∪ (owned ∪ frame) := hs2h.trans (ht2h.trans hheap)
  have hs2_nR : ∀ k : Fin 20, s2.reg (nR S k) = s1.reg (nR S k) := fun k =>
    hs2Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embPage S k j hj.symm)
  have hs2_0 : s2.reg (nR S 0) = .scalar 0 := (hs2_nR 0).trans (by simp [s1, Store.put])
  have hs2_14 : s2.reg (nR S 14) = .nil := (hs2_nR 14).trans (by simp [s1, Store.put, nR_eq_iff])
  have hs2_16 : s2.reg (nR S 16) = .nil := (hs2_nR 16).trans (by simp [s1, Store.put, nR_eq_iff])
  have hs2_e15 : s2.reg (embPage S (pReg 15)) = .scalar (Perturb.Sparse.Physical.encode (RecordKeys.test (.key x) (.key leaf.2)).ret) :=
    (hs2Emb (pReg 15)).trans ht2_15
  have hs2KeepS : ∀ k : Fin 20, k ≠ 0 → k ≠ 14 → k ≠ 16 → s2.reg (nR S k) = s.reg (nR S k) := fun k h0 h14 h16 =>
    (hs2_nR k).trans (hs1Keep k h0 h14 h16)
  have hs1Sz : s1.size = s.size := rfl
  have hs2Sz : s2.size = s.size := congrArg (fun h : Rows 12 => h.keys.card) (hs2h.trans ht2h)
  have hsub1Sz : (Store.mk (s1.reg ∘ embPage S) s1.heap).size = s.size := rfl
  have hcost1 : (ops [.assignment (.copy (nR S 10) (embPage S (pReg 0))),
           .read (nR S 15) 5 (embPage S (pReg 1)),
           .assignment (.copy (nR S 18) (embPage S (pReg 18))),
           .assignment (.copy (nR S 19) (embPage S (pReg 19))),
           .assignment (.clear (nR S 14)),
           .assignment (.clear (nR S 16)),
           .assignment (.constant 0 (nR S 0))] : Script (NavRegs S) 12).cost ≤ 14 := by simp [ops, Script.cost]
  -- Case split on `cmp.ret : Ordering`
  cases hcmp : (RecordKeys.test (.key x) (.key leaf.2)).ret with
  | lt =>
    have hbr : (Comparison.less (embPage S (pReg 15)) (nR S 0)).target s2 = some true := by
      simp [Comparison.target, hs2_e15, hs2_0, hcmp, Perturb.Sparse.Physical.encode]
    obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', resSet', slot', nodeArW',
        nodeOrder', liveNodes', wB, runB, hwB, hth, hdisSO', hdisOF', hmid, hastk', hiso', heNil', hnf', hcap', hcred',
        ht5, ht11, ht1213, ht14, ht16, htKeep⟩ :=
      putLeaf_alloc_branch S s2 hs2Heap hdisSO hdisSF hdisOF hst hiso hrootNd hrootFresh
        htLeaf hvalLeaf hanc ((hs2KeepS 11 (by decide) (by decide) (by decide)).symm ▸ hastk)
        hx vx ((hs2KeepS 5 (by decide) (by decide) (by decide)).trans r5)
        ((hs2KeepS 10 (by decide) (by decide) (by decide)).trans r10)
        ((hs2KeepS 15 (by decide) (by decide) (by decide)).trans r15) hs2_14 hs2_16 true
    have htot : (putLeaf S).Runs s t _ _ := Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2 (Routine.branch_runs hbr runB))
    refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', resSet', slot', nodeArW',
      nodeOrder', liveNodes', _,
      htot.mono le_rfl (by simp only [max_le_iff]; rw [hsub1Sz, hs2Sz]; exact ⟨by omega, by omega, by omega, by omega⟩),
      by omega, hth, hdisSO', hdisOF',
      by simpa [RecordKeys.initial, hcmp] using hmid,
      hastk', ht16.symm ▸ ht14.symm ▸ EventQueue.empty, hiso', heNil',
      by omega, by omega, hcred', ht5,
      ht11.trans (hs2KeepS 11 (by decide) (by decide) (by decide)),
      by simpa [RecordKeys.initial, hcmp] using ht1213, ht14, ht16,
      fun k hk => (htKeep k hk).trans (hs2KeepS k
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide))⟩
  | gt =>
    have hbr1 : (Comparison.less (embPage S (pReg 15)) (nR S 0)).target s2 = some false := by
      simp [Comparison.target, hs2_e15, hs2_0, hcmp, Perturb.Sparse.Physical.encode]
    have hbr2 : (Comparison.less (nR S 0) (embPage S (pReg 15))).target s2 = some true := by
      simp [Comparison.target, hs2_e15, hs2_0, hcmp, Perturb.Sparse.Physical.encode]
    obtain ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', resSet', slot', nodeArW',
        nodeOrder', liveNodes', wB, runB, hwB, hth, hdisSO', hdisOF', hmid, hastk', hiso', heNil', hnf', hcap', hcred',
        ht5, ht11, ht1213, ht14, ht16, htKeep⟩ :=
      putLeaf_alloc_branch S s2 hs2Heap hdisSO hdisSF hdisOF hst hiso hrootNd hrootFresh
        htLeaf hvalLeaf hanc ((hs2KeepS 11 (by decide) (by decide) (by decide)).symm ▸ hastk)
        hx vx ((hs2KeepS 5 (by decide) (by decide) (by decide)).trans r5)
        ((hs2KeepS 10 (by decide) (by decide) (by decide)).trans r10)
        ((hs2KeepS 15 (by decide) (by decide) (by decide)).trans r15) hs2_14 hs2_16 false
    have htot : (putLeaf S).Runs s t _ _ := Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2 (Routine.branch_runs hbr1 (Routine.branch_runs hbr2 runB)))
    refine ⟨t, c', e', addr', loExt', hiExt', pgSlot', owned', resSet', slot', nodeArW',
      nodeOrder', liveNodes', _,
      htot.mono le_rfl (by simp only [max_le_iff]; rw [hsub1Sz, hs2Sz]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩),
      by omega, hth, hdisSO', hdisOF',
      by simpa [RecordKeys.initial, hcmp] using hmid,
      hastk', ht16.symm ▸ ht14.symm ▸ EventQueue.empty, hiso', heNil',
      by omega, by omega, hcred', ht5,
      ht11.trans (hs2KeepS 11 (by decide) (by decide) (by decide)),
      by simpa [RecordKeys.initial, hcmp] using ht1213, ht14, ht16,
      fun k hk => (htKeep k hk).trans (hs2KeepS k
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide)
        (by rcases hk with rfl | rfl | rfl | rfl <;> decide))⟩
  | eq =>
    have hbr1 : (Comparison.less (embPage S (pReg 15)) (nR S 0)).target s2 = some false := by
      simp [Comparison.target, hs2_e15, hs2_0, hcmp, Perturb.Sparse.Physical.encode]
    have hbr2 : (Comparison.less (nR S 0) (embPage S (pReg 15))).target s2 = some false := by
      simp [Comparison.target, hs2_e15, hs2_0, hcmp, Perturb.Sparse.Physical.encode]
    let t := (s2.put (nR S 12) (.ptr (addr leaf.1))).put (nR S 13) .nil
    have hevEq : (ops [.assignment (.copy (nR S 15) (nR S 12)),
          .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).exec s2 = some t := by
      simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put,
        (hs2KeepS 15 (by decide) (by decide) (by decide)).trans r15, t]
    have hcostEq : (ops [.assignment (.copy (nR S 15) (nR S 12)),
          .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
    have runEq := ((ops _).sound (nR S 17) hevEq).1
    have htot : (putLeaf S).Runs s t _ _ := Routine.seq_runs (nR S 17) step1
      (Routine.seq_runs (nR S 17) step2 (Routine.branch_runs hbr1 (Routine.branch_runs hbr2 runEq)))
    have hpubId : RecordKeys.publish extents [RecordKeys.self 0 leaf] = extents := by
      funext v; simp only [RecordKeys.publish, RecordKeys.self]
      by_cases hv : v = leaf.1
      · subst hv; rw [Function.update_self, htLeaf.2.2]; rfl
      · rw [Function.update_of_ne hv]
    have hndPair := List.nodup_append.mp (path.nodup_outside_and_cur hrootNd)
    have hliveEq : (treeNodes hRoot tRoot).toFinset = path.outsideNodes.toFinset ∪ (growthNodes 0 (.one leaf)).toFinset := by
      ext v; rw [List.mem_toFinset, path.mem_outside_or_cur, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]; rfl
    have hliveDisj : Disjoint path.outsideNodes.toFinset (growthNodes 0 (.one leaf)).toFinset := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact hndPair.2.2 v (List.mem_toFinset.mp hv1) v (List.mem_toFinset.mp hv2) rfl
    have hmid : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
        resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds (treeNodes hRoot tRoot) rootPar
        path ⟨.one leaf, [], rootPar + 1⟩ extents :=
      ⟨hst, ⟨trivial, hvalLeaf, htLeaf⟩, hanc, hrootNd, hliveEq, hliveDisj, hndPair.2.1, hndPair.1,
        fun v hv => ⟨by have := hrootFresh v hv; dsimp; omega, by have := hrootFresh v hv; dsimp; omega⟩, by dsimp; omega⟩
    have ht11 : t.reg (nR S 11) = s.reg (nR S 11) := by
      simp [t, Store.put, nR_eq_iff, hs2KeepS 11 (by decide) (by decide) (by decide)]
    have ht14 : t.reg (nR S 14) = .nil := by simp [t, Store.put, nR_eq_iff, hs2_14]
    have ht16 : t.reg (nR S 16) = .nil := by simp [t, Store.put, nR_eq_iff, hs2_16]
    refine ⟨t, c, e, addr, loExt, hiExt, pgSlot, owned, resSet, slot, nodeArW, nodeOrder, treeNodes hRoot tRoot, _,
      htot.mono le_rfl (by simp only [max_le_iff]; rw [hsub1Sz, hs2Sz]; exact ⟨by omega, by omega, by omega, by omega, by omega⟩),
      by omega, hs2Heap, hdisSO, hdisOF,
      by simpa [RecordKeys.initial, hcmp, RecordKeys.writeRoots, hpubId] using hmid,
      ht11.symm ▸ hastk, ht16.symm ▸ ht14.symm ▸ EventQueue.empty, hiso, id,
      le_rfl, le_rfl, rfl,
      by simp [t, Store.put, nR_eq_iff, (hs2KeepS 5 (by decide) (by decide) (by decide)).trans r5],
      ht11, by simp [RecordKeys.initial, hcmp, t, Store.put, nR_eq_iff], ht14, ht16, fun k hk => ?_⟩
    have h12 : k ≠ 12 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have h13 : k ≠ 13 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have h0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have h14 : k ≠ 14 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    have h16 : k ≠ 16 := by rcases hk with rfl | rfl | rfl | rfl <;> decide
    simp [t, Store.put, nR_eq_iff, h12, h13, hs2KeepS k h0 h14 h16]

end PutLeaf

/-! ### 5. `putAscendOne S`: In-Place Single-Child Ascent Step -/

section PutAscendOne
variable {V : Type} {D : ℕ → ℕ} {hp : Parametric.Heap V D} {X : ChartIndex.Index hp}

theorem entry_data_eq (h : ℕ) (a : RecordKeys.Tree h) : (RecordKeys.entry h a).data = a := by
  cases h <;> rfl

theorem pageLinked_close_frames {α : Type*} (fs : List (RecordKeys.Page.Frame α)) (p : RecordKeys.Page α)
    (hcl : pageLinked (RecordKeys.Page.close fs p).ret) :
    ∀ f ∈ fs, match f with | .left r => pageLinked r | .right l => pageLinked l := by
  induction fs generalizing p with
  | nil => intro _ h; cases h
  | cons f rest ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · have hsub : pageLinked (match g with | .left r => RecordKeys.Page.link p r | .right l => RecordKeys.Page.link l p) := by
        clear ih
        have aux2 : ∀ (gs : List (RecordKeys.Page.Frame α)) (p0 : RecordKeys.Page α),
            pageLinked (RecordKeys.Page.close gs p0).ret → pageLinked p0 := by
          intro gs; induction gs with
          | nil => intro _ h; exact h
          | cons g0 rs ih2 =>
            intro p0 h; have h1 := ih2 _ h
            cases g0 with | left _ => exact h1.2.2.2.2.1 | right _ => exact h1.2.2.2.2.2
        cases g with
        | left r => exact aux2 rest (RecordKeys.Page.link p r) hcl
        | right l => exact aux2 rest (RecordKeys.Page.link l p) hcl
      cases g with
      | left r => exact hsub.2.2.2.2.2
      | right l => exact hsub.2.2.2.2.1
    · cases f with
      | left r => exact ih (RecordKeys.Page.link p r) hcl g hrest
      | right l => exact ih (RecordKeys.Page.link l p) hcl g hrest

theorem pageValidKeys_close_frames {α : Type*} {tag : Point → ℕ}
    (fs : List (RecordKeys.Page.Frame α)) (p : RecordKeys.Page α)
    (hcl : pageValidKeys tag (RecordKeys.Page.close fs p).ret) :
    ∀ f ∈ fs, match f with | .left r => pageValidKeys tag r | .right l => pageValidKeys tag l := by
  induction fs generalizing p with
  | nil => intro _ h; cases h
  | cons f rest ih =>
    intro g hg
    rcases List.mem_cons.mp hg with rfl | hrest
    · have hsub : pageValidKeys tag (match g with | .left r => RecordKeys.Page.link p r | .right l => RecordKeys.Page.link l p) := by
        clear ih
        have aux2 : ∀ (gs : List (RecordKeys.Page.Frame α)) (p0 : RecordKeys.Page α),
            pageValidKeys tag (RecordKeys.Page.close gs p0).ret → pageValidKeys tag p0 := by
          intro gs; induction gs with
          | nil => intro _ h; exact h
          | cons g0 rs ih2 =>
            intro p0 h; have h1 := ih2 _ h
            cases g0 with | left _ => exact h1.2.2.2.2.1 | right _ => exact h1.2.2.2.2.2
        cases g with
        | left r => exact aux2 rest (RecordKeys.Page.link p r) hcl
        | right l => exact aux2 rest (RecordKeys.Page.link l p) hcl
      cases g with
      | left r => exact hsub.2.2.2.2.2
      | right l => exact hsub.2.2.2.2.1
    · cases f with
      | left r => exact ih (RecordKeys.Page.link p r) hcl g hrest
      | right l => exact ih (RecordKeys.Page.link l p) hcl g hrest

/-- In-place ascent step when `b.result = .one a` (`nR 13 = .nil`):
runs `closeInPlace12` via `embPage S` (freeing 100% of `pgStkRows` and updating `pgU` in place),
updates `loExt u` and `hiExt u` in place via `copyKeyFields`, and sets `nR 12 := nR 15`, `nR 13 := .nil`.
Inputs: `nR 0 = tipNd`, `nR 1 = pgStkW`, `nR 12 = addr (nodeId h a)`, `nR 13 = .nil`,
`nR 15 = addr u`, `nR 19 = .nil`. Preserves `nR 5, 9, 10, 11, 14, 16, 18, 19`. -/
def putAscendOne (S : PhysSecondary hp X) : Routine (NavRegs S) 12 :=
  .seq (nR S 17)
    ((ops [.assignment (.copy (nR S 0) (embPage S (pReg 0))),
           .assignment (.copy (nR S 1) (embPage S (pReg 2))),
           .assignment (.copy (nR S 12) (embPage S (pReg 3))),
           .read (nR S 12) 5 (embPage S (pReg 4)),
           .read (nR S 12) 6 (embPage S (pReg 5)),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) (RegisterMap.program closeInPlace12 (embPage S))
  (.seq (nR S 17)
    ((ops [.read (nR S 15) 0 (nR S 0),
           .read (nR S 0) 4 (nR S 1),
           .read (nR S 0) 5 (nR S 2),
           .read (nR S 15) 5 (nR S 3),
           .read (nR S 15) 6 (nR S 4)] : Script (NavRegs S) 12).code (nR S 17))
  (.seq (nR S 17) ((copyKeyFields S (nR S 1) (nR S 3) (nR S 17)).code (nR S 17))
  (.seq (nR S 17) ((copyKeyFields S (nR S 2) (nR S 4) (nR S 17)).code (nR S 17))
    ((ops [.assignment (.copy (nR S 15) (nR S 12)),
           .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).code (nR S 17))))))

theorem putAscendOne_runs (S : PhysSecondary hp X)
    {c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned pgStkRows restStkRows
      evRows frame resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes}
    {rootPar g h hRoot : ℕ} {cur : RecordKeys.Tree h} {tRoot : RecordKeys.Tree hRoot}
    {u : ℕ} {st : RecordKeys.Store (RecordKeys.Tree h)} {focus : RecordKeys.Page.Focus (RecordKeys.Tree h)}
    {hcur : focus.entry.data = cur} {hclose : (RecordKeys.Page.close focus.path (.tip focus.entry)).ret = st.dir}
    {up : AscentPath (h + 1) (u, st) hRoot tRoot}
    {a : RecordKeys.Tree h} {evs : List RecordKeys.Event} {fresh : ℕ} {extents : ℕ → RecordKeys.Site}
    {tipNd : ℕ} {tipSet : Finset ℕ} {pgStkW : Word} {pgStkAddrs : List ℕ}
    (s : Store (NavRegs S) 12)
    (hheap : s.heap = pgStkRows ∪ (restStkRows ∪ (evRows ∪ (owned ∪ frame))))
    (hdisPS_R : pgStkRows.Disjoint restStkRows) (hdisPS_E : pgStkRows.Disjoint evRows)
    (hdisPS_O : pgStkRows.Disjoint owned) (hdisPS_F : pgStkRows.Disjoint frame)
    (hdisR_O : restStkRows.Disjoint owned)
    (hdisE_O : evRows.Disjoint owned) (hdisOF : owned.Disjoint frame)
    (hpgStkKeys : pgStkRows.keys = pgStkAddrs.toFinset)
    (htip : PageTree (fun ch => addr (nodeId h ch)) tickets (pgSlot u).rows (.tip focus.entry) tipNd tipSet)
    (hpgStk : SeekStack (fun ch => addr (nodeId h ch)) tickets (pgSlot u).rows pgStkRows
      tipNd tipSet (.tip focus.entry) pgStkW pgStkAddrs focus.path (pgSlot u).root (pgSlot u).arenaList.toFinset)
    (hm : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot point tag tickets owned
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      (.step u st focus hcur hclose up) ⟨.one a, evs, fresh⟩ extents)
    (hiso : PagesIsolated addr pgSlot owned resSet slot liveNodes)
    (r0 : s.reg (nR S 0) = .ptr tipNd)
    (r1 : s.reg (nR S 1) = pgStkW)
    (r12 : s.reg (nR S 12) = .ptr (addr (nodeId h a)))
    (r15 : s.reg (nR S 15) = .ptr (addr u))
    (r19 : s.reg (nR S 19) = .nil) :
    let rep := st.repair g focus (.one (RecordKeys.entry h a))
    let b' := RecordKeys.attach u (up.parentOf rootPar) ⟨.one a, evs, fresh⟩ rep.ret
    let ws1 := RecordKeys.writeRoots (h + 1) b'.result []
    ∃ (t : Store (NavRegs S) 12) (pgSlot' : ℕ → PageSlot) (owned' : Rows 12) (work : ℕ),
      (putAscendOne S).Runs s t work s.size ∧
      work ≤ 202 * focus.path.length + 140 ∧
      t.heap = restStkRows ∪ (evRows ∪ (owned' ∪ frame)) ∧
      restStkRows.Disjoint owned' ∧ evRows.Disjoint owned' ∧ owned'.Disjoint frame ∧
      MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
        resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
        up b' (RecordKeys.publish extents ws1) ∧
      (∀ v ∈ up.outsideNodes, pgSlot' v = pgSlot v) ∧
      (∀ v ∈ liveNodes, v ≠ u → owned'.lookup (loExt v) = owned.lookup (loExt v) ∧ owned'.lookup (hiExt v) = owned.lookup (hiExt v)) ∧
      PagesIsolated addr pgSlot' owned' resSet slot liveNodes ∧
      nonFleet owned' resSet slot = nonFleet owned resSet slot ∧
      t.reg (nR S 12) = .ptr (addr u) ∧ t.reg (nR S 13) = .nil ∧
      (∀ k : Fin 20, k = 5 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 14 ∨ k = 16 ∨ k = 18 ∨ k = 19 →
        t.reg (nR S k) = s.reg (nR S k)) := by
  intro rep b' ws1
  -- Extract `u` and `a` data
  obtain ⟨hlnkA, hvalA, htA⟩ := hm.growthOk
  obtain ⟨hnU, harU, hextU, hlnkU, hvalU, hpgAtU, hpgSubU, hsibsU, hancUp⟩ := hm.ancOk
  have huOut : u ∈ (AscentPath.step u st focus hcur hclose up).outsideNodes := List.mem_cons_self
  have huLive : u ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr huOut))
  have haLive : nodeId h a ∈ liveNodes := List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_right _
    (List.mem_toFinset.mpr (nodeId_mem_treeNodes h a)))
  obtain ⟨_, _, _, hnA⟩ := treeAt12_root_node htA
  obtain ⟨aRow, haRd, _, _, _, ha5, ha6, _, _, _, _⟩ := hnA.hdr
  have haRdS : s.heap.lookup (addr (nodeId h a)) = some aRow := by
    have hmem : addr (nodeId h a) ∈ owned := Finmap.mem_of_lookup_eq_some haRd
    rw [hheap, Finmap.lookup_union_right (fun m => hdisPS_O _ m hmem),
      Finmap.lookup_union_right (fun m => hdisR_O _ m hmem),
      Finmap.lookup_union_right (fun m => hdisE_O _ m hmem),
      Finmap.lookup_union_left hmem, haRd]
  -- Step 1: prepare `embPage` registers for `closeInPlace12`
  let s1 := (((((s.put (embPage S (pReg 0)) (.ptr tipNd)).put
    (embPage S (pReg 2)) pgStkW).put
    (embPage S (pReg 3)) (.ptr (addr (nodeId h a)))).put
    (embPage S (pReg 4)) (.ptr (loExt (nodeId h a)))).put
    (embPage S (pReg 5)) (.ptr (hiExt (nodeId h a)))).put
    (embPage S (pReg 19)) .nil
  have hev1 : (ops [.assignment (.copy (nR S 0) (embPage S (pReg 0))),
           .assignment (.copy (nR S 1) (embPage S (pReg 2))),
           .assignment (.copy (nR S 12) (embPage S (pReg 3))),
           .read (nR S 12) 5 (embPage S (pReg 4)),
           .read (nR S 12) 6 (embPage S (pReg 5)),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).exec s = some s1 := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, r0, r1, r12, haRdS, ha5, ha6, r19,
      nR_ne_embPage, s1]
  have step1 := ((ops _).sound (nR S 17) hev1).1
  have hs1_nR : ∀ k : Fin 20, s1.reg (nR S k) = s.reg (nR S k) := fun k => by
    simp [s1, Store.put, nR_ne_embPage]
  -- Split `owned = pgU ∪ ownedRest` and form `framePg = restStkRows ∪ (evRows ∪ (ownedRest ∪ frame))`
  obtain ⟨hownSplit, hdisPgRest, htkRest, hrestNode3, _, _, _, _⟩ :=
    hm.inv.split_nodePage huLive hpgSubU
  let pgU := (pgSlot u).rows
  let ownedRest := dropKeys owned pgU.keys
  let framePg := restStkRows ∪ (evRows ∪ (ownedRest ∪ frame))
  have hpgSubOwn : ∀ x, x ∈ pgU → x ∈ owned := fun x hx =>
    Finmap.mem_of_lookup_eq_some (hpgSubU x _ (Finmap.mem_iff.mp hx).choose_spec)
  have hrestSubOwn : ∀ x, x ∈ ownedRest → x ∈ owned := fun x hx =>
    Finmap.mem_keys.mp (Finset.mem_sdiff.mp (dropKeys_keys owned pgU.keys ▸ Finmap.mem_keys.mpr hx)).1
  have hdisPS_Pg : pgStkRows.Disjoint pgU := fun x h1 h2 => hdisPS_O x h1 (hpgSubOwn x h2)
  have hdisPS_FP : pgStkRows.Disjoint framePg :=
    rows_disj_union_right.mpr ⟨hdisPS_R, rows_disj_union_right.mpr ⟨hdisPS_E,
      rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisPS_O x h1 (hrestSubOwn x h2), hdisPS_F⟩⟩⟩
  have hdisPg_FP : pgU.Disjoint framePg :=
    rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisR_O x h2 (hpgSubOwn x h1),
      rows_disj_union_right.mpr ⟨fun x h1 h2 => hdisE_O x h2 (hpgSubOwn x h1),
        rows_disj_union_right.mpr ⟨hdisPgRest, fun x h1 h2 => hdisOF x (hpgSubOwn x h1) h2⟩⟩⟩
  have hs1HeapPg : s1.heap = pgStkRows ∪ (pgU ∪ framePg) := by
    change s.heap = _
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
            · rw [Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hro)),
                Finmap.lookup_union_right hpg, Finmap.lookup_union_left hro]
            · have hno : x ∉ pgU ∪ ownedRest := fun m => (Finmap.mem_union.mp m).elim hpg hro
              rw [Finmap.lookup_union_right hno, Finmap.lookup_union_right hro]
  have htkFP : ∀ i r, tickets.lookup i = some r → framePg.lookup i = some r := fun i r rd => by
    have h1 := htkRest i r rd
    have hiO : i ∈ owned := hrestSubOwn i (Finmap.mem_of_lookup_eq_some h1)
    rw [Finmap.lookup_union_right (fun m => hdisR_O i m hiO),
      Finmap.lookup_union_right (fun m => hdisE_O i m hiO),
      Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some h1), h1]
  have hloA_FP : KeyOwned12 tickets framePg (loExt (nodeId h a)) (RecordKeys.entry h a).lo := by
    obtain ⟨_, hloRest, _⟩ := hrestNode3 (nodeId h a) haLive
    have hmem : loExt (nodeId h a) ∈ ownedRest := by
      obtain ⟨r, rd, _⟩ := hnA.loKey; exact Finmap.mem_of_lookup_eq_some (hloRest.trans rd)
    have hiO := hrestSubOwn _ hmem
    exact (hnA.loKey.mono hloRest).mono (by
      rw [Finmap.lookup_union_right (fun m => hdisR_O _ m hiO),
        Finmap.lookup_union_right (fun m => hdisE_O _ m hiO), Finmap.lookup_union_left hmem])
  have hhiA_FP : KeyOwned12 tickets framePg (hiExt (nodeId h a)) (RecordKeys.entry h a).hi := by
    obtain ⟨_, _, hhiRest⟩ := hrestNode3 (nodeId h a) haLive
    have hmem : hiExt (nodeId h a) ∈ ownedRest := by
      obtain ⟨r, rd, _⟩ := hnA.hiKey; exact Finmap.mem_of_lookup_eq_some (hhiRest.trans rd)
    have hiO := hrestSubOwn _ hmem
    exact (hnA.hiKey.mono hhiRest).mono (by
      rw [Finmap.lookup_union_right (fun m => hdisR_O _ m hiO),
        Finmap.lookup_union_right (fun m => hdisE_O _ m hiO), Finmap.lookup_union_left hmem])
  -- Step 2: `closeInPlace12` via `embPage S`
  have heNe : ∀ i j : Fin 20, i ≠ j → embPage S (pReg i) ≠ embPage S (pReg j) := fun _ _ h =>
    (embPage S).injective.ne (pReg_ne h)
  obtain ⟨t2Sub, pgU', run2Sub, ht2h, hdisP'_FP, hpg'Keys, hpg'At⟩ :=
    closeInPlace12_runs (eNew := RecordKeys.entry h a) ⟨s1.reg ∘ embPage S, s1.heap⟩
      hs1HeapPg hdisPS_Pg hdisPS_FP hdisPg_FP hpgStkKeys
      hpgAtU.keys hpgAtU.nodup hpgAtU.spine hpgAtU.head htkFP htip hpgStk hloA_FP hhiA_FP
      (by simp [s1, Store.put, heNe (0 : Fin 20) 19 (by decide), heNe 0 5 (by decide), heNe 0 4 (by decide), heNe 0 3 (by decide), heNe 0 2 (by decide)])
      (by simp [s1, Store.put, heNe (2 : Fin 20) 19 (by decide), heNe 2 5 (by decide), heNe 2 4 (by decide), heNe 2 3 (by decide)])
      (by simp [s1, Store.put, heNe (3 : Fin 20) 19 (by decide), heNe 3 5 (by decide), heNe 3 4 (by decide), entry_data_eq])
      (by simp [s1, Store.put, heNe (4 : Fin 20) 19 (by decide), heNe 4 5 (by decide)])
      (by simp [s1, Store.put, heNe (5 : Fin 20) 19 (by decide)])
      (by simp [s1, Store.put])
  obtain ⟨s2, step2, hs2h, _, hs2Out⟩ := regMap_emb_runs closeInPlace12 (embPage S) s1 run2Sub
  have hs2_nR : ∀ k : Fin 20, s2.reg (nR S k) = s.reg (nR S k) := fun k =>
    (hs2Out (nR S k) (fun ⟨j, hj⟩ => nR_ne_embPage S k j hj.symm)).trans (hs1_nR k)
  let owned1 : Rows 12 := pgU' ∪ ownedRest
  have hdisP'_R : pgU'.Disjoint restStkRows := (rows_disj_union_right.mp hdisP'_FP).1
  have hdisP'_E : pgU'.Disjoint evRows := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP'_FP).2).1
  have hdisP'_Rest : pgU'.Disjoint ownedRest :=
    (rows_disj_union_right.mp (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP'_FP).2).2).1
  have hdisP'_F : pgU'.Disjoint frame :=
    (rows_disj_union_right.mp (rows_disj_union_right.mp (rows_disj_union_right.mp hdisP'_FP).2).2).2
  have hdisO1_R : restStkRows.Disjoint owned1 :=
    rows_disj_union_right.mpr ⟨rows_disj_symm hdisP'_R, fun x h1 h2 => hdisR_O x h1 (hrestSubOwn x h2)⟩
  have hdisO1_E : evRows.Disjoint owned1 :=
    rows_disj_union_right.mpr ⟨rows_disj_symm hdisP'_E, fun x h1 h2 => hdisE_O x h1 (hrestSubOwn x h2)⟩
  have hdisO1_F : owned1.Disjoint frame :=
    rows_disj_union_left.mpr ⟨hdisP'_F, fun x h1 h2 => hdisOF x (hrestSubOwn x h1) h2⟩
  have hs2HeapEq : s2.heap = restStkRows ∪ (evRows ∪ (owned1 ∪ frame)) := by
    rw [hs2h, ht2h]
    apply Finmap.ext_lookup; intro x
    by_cases hpg : x ∈ pgU'
    · have hnr : x ∉ restStkRows := fun m => hdisP'_R x hpg m
      have hne : x ∉ evRows := fun m => hdisP'_E x hpg m
      rw [Finmap.lookup_union_left hpg, Finmap.lookup_union_right hnr, Finmap.lookup_union_right hne,
        Finmap.lookup_union_left (Finmap.mem_union.mpr (.inl hpg)), Finmap.lookup_union_left hpg]
    · rw [Finmap.lookup_union_right hpg]
      by_cases hr : x ∈ restStkRows
      · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
      · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
        by_cases he : x ∈ evRows
        · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
        · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he]
          by_cases hro : x ∈ ownedRest
          · rw [Finmap.lookup_union_left hro, Finmap.lookup_union_left (Finmap.mem_union.mpr (.inr hro)),
              Finmap.lookup_union_right hpg]
          · have hno : x ∉ owned1 := fun m => (Finmap.mem_union.mp m).elim hpg hro
            rw [Finmap.lookup_union_right hro, Finmap.lookup_union_right hno]
  -- Step 3: read `rootNd = rU[0]`, `loA = rootNd[4]`, `hiA = rootNd[5]`, `loExt u = rU[5]`, `hiExt u = rU[6]`
  let q := (RecordKeys.Page.close focus.path (.tip (RecordKeys.entry h a))).ret
  obtain ⟨rUrow, hrURd, hrU0, hrU3, hrU4, hrU5, hrU6, hrU7, hrU8, hrU9, hrU11⟩ := hnU.hdr
  obtain ⟨hrestA_u, hrestLo_u, hrestHi_u⟩ := hrestNode3 u huLive
  have hrURdO1 : owned1.lookup (addr u) = some rUrow := by
    have hnot : addr u ∉ pgU' := fun m => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ Finmap.mem_keys.mpr m)
    rw [Finmap.lookup_union_right hnot, hrestA_u, hrURd]
  obtain ⟨pgRootRow, loA, hiA, hpgRootRd, hpgR4, hpgR5, _, _, hkoLoQ, hkoHiQ⟩ := hpg'At.tree.extrema
  have hpgRootO1 : owned1.lookup (pgSlot u).root = some pgRootRow :=
    (Finmap.lookup_union_left (Finmap.mem_of_lookup_eq_some hpgRootRd)).trans hpgRootRd
  have hO1InS2 : ∀ x r, owned1.lookup x = some r → s2.heap.lookup x = some r := fun x r rd => by
    have hm1 := Finmap.mem_of_lookup_eq_some rd
    rw [hs2HeapEq, Finmap.lookup_union_right (fun m => hdisO1_R x m hm1),
      Finmap.lookup_union_right (fun m => hdisO1_E x m hm1), Finmap.lookup_union_left hm1, rd]
  let s3 := ((((s2.put (nR S 0) (.ptr (pgSlot u).root)).put (nR S 1) (.ptr loA)).put
    (nR S 2) (.ptr hiA)).put (nR S 3) (.ptr (loExt u))).put (nR S 4) (.ptr (hiExt u))
  have hev3 : (ops [.read (nR S 15) 0 (nR S 0),
           .read (nR S 0) 4 (nR S 1),
           .read (nR S 0) 5 (nR S 2),
           .read (nR S 15) 5 (nR S 3),
           .read (nR S 15) 6 (nR S 4)] : Script (NavRegs S) 12).exec s2 = some s3 := by
    simp [ops, Script.exec, Atom.exec, Store.put, (hs2_nR 15).trans r15, hO1InS2 _ _ hrURdO1,
      hrU0, hO1InS2 _ _ hpgRootO1, hpgR4, hpgR5, hrU5, hrU6, nR_eq_iff, s3]
  have step3 := ((ops _).sound (nR S 17) hev3).1
  -- Steps 4 & 5: overwrite `loExt u ← loA` and `hiExt u ← hiA` in `owned1`
  let frameExt := restStkRows ∪ (evRows ∪ frame)
  have hdisO1_FE : owned1.Disjoint frameExt :=
    rows_disj_union_right.mpr ⟨rows_disj_symm hdisO1_R, rows_disj_union_right.mpr ⟨rows_disj_symm hdisO1_E, hdisO1_F⟩⟩
  have hs3HeapO1 : s3.heap = owned1 ∪ frameExt := by
    change s2.heap = _; rw [hs2HeapEq]
    apply Finmap.ext_lookup; intro x
    by_cases h1 : x ∈ owned1
    · rw [Finmap.lookup_union_left h1, Finmap.lookup_union_right (fun m => hdisO1_R x m h1),
        Finmap.lookup_union_right (fun m => hdisO1_E x m h1), Finmap.lookup_union_left h1]
    · rw [Finmap.lookup_union_right h1]
      by_cases hr : x ∈ restStkRows
      · rw [Finmap.lookup_union_left hr, Finmap.lookup_union_left hr]
      · rw [Finmap.lookup_union_right hr, Finmap.lookup_union_right hr]
        by_cases he : x ∈ evRows
        · rw [Finmap.lookup_union_left he, Finmap.lookup_union_left he]
        · rw [Finmap.lookup_union_right he, Finmap.lookup_union_right he, Finmap.lookup_union_right h1]
  have hloA_O1 : KeyOwned12 tickets owned1 loA q.low :=
    hkoLoQ.mono (Finmap.lookup_union_left (by obtain ⟨_, rd, _⟩ := hkoLoQ; exact Finmap.mem_of_lookup_eq_some rd))
  have hhiA_O1 : KeyOwned12 tickets owned1 hiA q.high :=
    hkoHiQ.mono (Finmap.lookup_union_left (by obtain ⟨_, rd, _⟩ := hkoHiQ; exact Finmap.mem_of_lookup_eq_some rd))
  have hloU_O1 : KeyOwned12 tickets owned1 (loExt u) st.dir.low := by
    have hnot : loExt u ∉ pgU' := fun m => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ Finmap.mem_keys.mpr m)
    exact hnU.loKey.mono ((Finmap.lookup_union_right hnot).trans hrestLo_u)
  have hhiU_O1 : KeyOwned12 tickets owned1 (hiExt u) st.dir.high := by
    have hnot : hiExt u ∉ pgU' := fun m => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ Finmap.mem_keys.mpr m)
    exact hnU.hiKey.mono ((Finmap.lookup_union_right hnot).trans hrestHi_u)
  have hloANeLoU : loA ≠ loExt u := fun eq => by
    obtain ⟨_, rd, _⟩ := hkoLoQ
    exact Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  have hhiANeHiU : hiA ≠ hiExt u := fun eq => by
    obtain ⟨_, rd, _⟩ := hkoHiQ
    exact Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  have hhiANeLoU : hiA ≠ loExt u := fun eq => by
    obtain ⟨_, rd, _⟩ := hkoHiQ
    exact Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ eq ▸ Finmap.mem_keys.mpr (Finmap.mem_of_lookup_eq_some rd))
  obtain ⟨s4, rowLoNew, step4, hs4h, hdisO2_FE, hO2Keys, hloU_O2, _, hs4Keep, _⟩ :=
    copyKeyFields_inplace_runs S 1 3 (by decide) (by decide) s3 hs3HeapO1 hdisO1_FE
      (by simp [s3, Store.put, nR_eq_iff]) (by simp [s3, Store.put, nR_eq_iff]) hloA_O1 hloU_O1 hloANeLoU
  let owned2 := owned1.insert (loExt u) rowLoNew
  obtain ⟨s5, rowHiNew, step5, hs5h, hdisO3_FE, hO3Keys, hhiU_O3, _, hs5Keep, _⟩ :=
    copyKeyFields_inplace_runs S 2 4 (by decide) (by decide) s4 hs4h hdisO2_FE
      ((hs4Keep 2 (by decide)).trans (by simp [s3, Store.put, nR_eq_iff]))
      ((hs4Keep 4 (by decide)).trans (by simp [s3, Store.put]))
      (hhiA_O1.mono (Finmap.lookup_insert_of_ne _ hhiANeLoU))
      (hhiU_O1.mono (Finmap.lookup_insert_of_ne _ hnU.loNeHi.symm))
      hhiANeHiU
  let owned' := owned2.insert (hiExt u) rowHiNew
  -- Step 6: `nR 12 := nR 15`, `nR 13 := .nil`
  have hs5_15 : s5.reg (nR S 15) = .ptr (addr u) :=
    (hs5Keep 15 (by decide)).trans ((hs4Keep 15 (by decide)).trans
      (by simp [s3, Store.put, nR_eq_iff, (hs2_nR 15).trans r15]))
  let t := (s5.put (nR S 12) (.ptr (addr u))).put (nR S 13) .nil
  have hev6 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
        .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).exec s5 = some t := by
    simp [ops, Script.exec, Atom.exec, Assignment.eval, Store.put, hs5_15, t]
  have step6 := ((ops _).sound (nR S 17) hev6).1
  have hfull := Routine.seq_runs (nR S 17) step1
    (Routine.seq_runs (nR S 17) step2
    (Routine.seq_runs (nR S 17) step3
    (Routine.seq_runs (nR S 17) step4
    (Routine.seq_runs (nR S 17) step5 step6))))
  -- Re-establish `StructInv` via `StructInv.replace_node`!
  let newSlot : PageSlot := ⟨pgU', (pgSlot u).root, (pgSlot u).arenaW, (pgSlot u).arenaList⟩
  have hpgOldSub : pgU.keys ⊆ owned.keys := fun x hx =>
    Finmap.mem_of_lookup_eq_some (hpgSubU x _ (Finmap.mem_iff.mp (Finmap.mem_keys.mp hx)).choose_spec)
  have hO1Keys : owned1.keys = pgU'.keys ∪ (owned.keys \ pgU.keys) := by
    simp only [owned1, Finmap.keys_union, ownedRest, dropKeys_keys]
  have hO'Keys : owned'.keys = newSlot.rows.keys ∪ (owned.keys \ pgU.keys) :=
    hO3Keys.trans (hO2Keys.trans hO1Keys)
  have hO'KeysEq : owned'.keys = owned.keys := by
    rw [hO'Keys]; simp only [newSlot, hpg'Keys]
    ext x; simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (h | ⟨h, _⟩); exact hpgOldSub h; exact h
    · intro h; by_cases hp : x ∈ pgU.keys; exact .inl hp; exact .inr ⟨h, hp⟩
  have hout' : ∀ x ∈ owned.keys \ pgU.keys, x ≠ addr u → x ≠ loExt u → x ≠ hiExt u →
      owned'.lookup x = owned.lookup x := fun x hx _ hneLo hneHi => by
    have hnotPg : x ∉ pgU.keys := (Finset.mem_sdiff.mp hx).2
    have hnotPg' : x ∉ pgU' := fun m => hnotPg (hpg'Keys ▸ Finmap.mem_keys.mpr m)
    simp only [owned', owned2, owned1]
    rw [Finmap.lookup_insert_of_ne _ hneHi, Finmap.lookup_insert_of_ne _ hneLo,
      Finmap.lookup_union_right hnotPg', dropKeys_lookup, ite_eq_right hnotPg]
  have hkeepR : ∀ rRow, owned.lookup (addr u) = some rRow →
      ∃ rRow', owned'.lookup (addr u) = some rRow' ∧ rRow' 1 = rRow 1 ∧ rRow' 2 = rRow 2 ∧ rRow' 10 = rRow 10 := by
    intro rRow rd
    refine ⟨rRow, ?_, rfl, rfl, rfl⟩
    have hnotPg : addr u ∉ pgU.keys := fun m => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) m
    have hnotPg' : addr u ∉ pgU' := fun m => hnotPg (hpg'Keys ▸ Finmap.mem_keys.mpr m)
    simp only [owned', owned2, owned1]
    rw [Finmap.lookup_insert_of_ne _ hnU.hiNeAddr.symm, Finmap.lookup_insert_of_ne _ hnU.loNeAddr.symm,
      Finmap.lookup_union_right hnotPg', dropKeys_lookup, ite_eq_right hnotPg, rd]
  have hclosed' : ∀ j row, owned'.lookup j = some row → j ∉ fleetKeys resSet slot →
      ∀ f : Fin 6, ∀ a0, row (Fin.castAdd 6 f) = .ptr a0 →
        a0 ∈ owned'.keys \ fleetKeys resSet slot ∨ (∃ s0 ∈ resSet, a0 = (slot s0).header) := by
    intro j row rd hjNF f a0 hf
    have htkInNF : tickets.keys ⊆ owned'.keys \ fleetKeys resSet slot := by
      rw [hO'KeysEq, hm.inv.ownedPartition]; exact Finset.subset_union_left
    by_cases hjHi : j = hiExt u
    · subst j
      exact .inl (htkInNF (hhiU_O3.ptrs row rd (Fin.castAdd 4 f) a0 (by exact hf)))
    · by_cases hjLo : j = loExt u
      · subst j
        have hloU_O3 : KeyOwned12 tickets owned' (loExt u) q.low :=
          hloU_O2.mono (Finmap.lookup_insert_of_ne _ hnU.loNeHi)
        exact .inl (htkInNF (hloU_O3.ptrs row rd (Fin.castAdd 4 f) a0 (by exact hf)))
      · by_cases hjPg : j ∈ pgU'
        · have rdPg : pgU'.lookup j = some row := by
            simp only [owned', owned2, owned1] at rd
            rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo, Finmap.lookup_union_left hjPg] at rd
          have hpgDisFl : Disjoint pgU'.keys (fleetKeys resSet slot) := by
            rw [hpg'Keys]
            exact hm.inv.structDisjFleet.mono_left (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨u, List.mem_toFinset.mpr huLive, Finset.mem_union_right _ hx⟩)))
          have hchIn : ∀ e0 ∈ pageItems q, addr (nodeId h e0.data) ∈ owned.keys \ fleetKeys resSet slot := by
            intro e0 he0
            have hperm := (pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))).mem_iff.mp he0
            have hvLive : nodeId h e0.data ∈ liveNodes := by
              rw [← List.mem_toFinset, hm.liveEq, Finset.mem_union]
              rcases List.mem_append.mp hperm with hSib | hA
              · left; obtain ⟨fr, hfr, heFr⟩ := List.mem_flatMap.mp hSib
                exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_flatMap.mpr ⟨fr, hfr, List.mem_flatMap.mpr ⟨e0, heFr, nodeId_mem_treeNodes h e0.data⟩⟩)))
              · right; simp only [pageItems, List.mem_singleton] at hA; subst hA
                rw [entry_data_eq]; exact List.mem_toFinset.mpr (nodeId_mem_treeNodes h a)
            rw [hm.inv.ownedPartition]
            exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_biUnion.mpr ⟨nodeId h e0.data, List.mem_toFinset.mpr hvLive, by simp [nodeOwnKeys]⟩)))
          have hcl := pageAt12_closed6 hpg'At (hO'KeysEq ▸ htkInNF) hchIn hpgDisFl j row rdPg f a0 hf
          left; rwa [Finmap.keys_union, hpg'Keys, Finset.union_eq_right.mpr hpgOldSub, ← hO'KeysEq] at hcl
        · have rdOld : owned.lookup j = some row := by
            have hnotPg : j ∉ pgU.keys := fun m => hjPg (Finmap.mem_keys.mp (hpg'Keys.symm ▸ m))
            simp only [owned', owned2, owned1] at rd
            rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo,
              Finmap.lookup_union_right hjPg, dropKeys_lookup, ite_eq_right hnotPg] at rd
          rw [hO'KeysEq]
          exact hm.inv.bkt.closedNonFleet6 j row rdOld hjNF f a0 hf
  obtain ⟨hst', hnfEq⟩ := hm.inv.replace_node huLive newSlot hpgOldSub
    (by rw [Finset.disjoint_left]; intro x hx1 hx2; exact (Finset.mem_sdiff.mp hx2).2 (hpg'Keys ▸ hx1))
    hO'Keys hout' hkeepR hclosed'
  have hnf' : nonFleet owned' resSet slot = nonFleet owned resSet slot := by
    have : newSlot.rows.keys.card = (pgSlot u).rows.keys.card := by simp [newSlot, hpg'Keys, pgU]
    omega
  -- Build `MidNavRep` at `up`, `b'`, `extents' = Function.update extents u (self (h+1) (u, ⟨st.arity, q⟩))`
  let st1 : RecordKeys.Store (RecordKeys.Tree h) := ⟨st.arity, q⟩
  let pgSlot' := Function.update pgSlot u newSlot
  let extents' := RecordKeys.publish extents ws1
  have hb'Eq : b' = ⟨.one (u, st1), evs, fresh⟩ := rfl
  have hpubEq : extents' = Function.update extents u (RecordKeys.self (h + 1) (u, st1)) := rfl
  have hownUnchangedOutside : ∀ v ∈ liveNodes, v ≠ u →
      owned'.lookup (addr v) = owned.lookup (addr v) ∧
      owned'.lookup (loExt v) = owned.lookup (loExt v) ∧
      owned'.lookup (hiExt v) = owned.lookup (hiExt v) ∧
      ∀ i ∈ (pgSlot v).rows.keys, owned'.lookup i = owned.lookup i := fun v hv hvu => by
    have hdisOwn := hm.inv.nodeOwnDisj v hv u huLive hvu
    have hmemO : ∀ a0 ∈ nodeOwnKeys addr loExt hiExt pgSlot v, a0 ∈ owned.keys \ pgU.keys := fun a0 ha0 =>
      Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hm.inv.ownedPartition.symm ▸ Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, ha0⟩))))).1,
        fun hpg => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_right _ hpg)⟩
    have hne3 : ∀ a0 ∈ nodeOwnKeys addr loExt hiExt pgSlot v, a0 ≠ addr u ∧ a0 ≠ loExt u ∧ a0 ≠ hiExt u := fun a0 ha0 =>
      ⟨fun e => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_left _ (e ▸ by simp)),
       fun e => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_left _ (e ▸ by simp)),
       fun e => Finset.disjoint_left.mp hdisOwn ha0 (Finset.mem_union_left _ (e ▸ by simp))⟩
    refine ⟨hout' _ (hmemO _ (by simp [nodeOwnKeys])) (hne3 _ (by simp [nodeOwnKeys])).1
        (hne3 _ (by simp [nodeOwnKeys])).2.1 (hne3 _ (by simp [nodeOwnKeys])).2.2,
      hout' _ (hmemO _ (by simp [nodeOwnKeys])) (hne3 _ (by simp [nodeOwnKeys])).1
        (hne3 _ (by simp [nodeOwnKeys])).2.1 (hne3 _ (by simp [nodeOwnKeys])).2.2,
      hout' _ (hmemO _ (by simp [nodeOwnKeys])) (hne3 _ (by simp [nodeOwnKeys])).1
        (hne3 _ (by simp [nodeOwnKeys])).2.1 (hne3 _ (by simp [nodeOwnKeys])).2.2,
      fun i hi => hout' i (hmemO i (Finset.mem_union_right _ hi)) (hne3 i (Finset.mem_union_right _ hi)).1
        (hne3 i (Finset.mem_union_right _ hi)).2.1 (hne3 i (Finset.mem_union_right _ hi)).2.2⟩
  -- `TreeAt12` for `(u, st1)`
  have houtNd := List.nodup_cons.mp hm.outsideNd
  have huNotSibsUp : u ∉ focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++ up.outsideNodes :=
    houtNd.1
  have hndSibsUp := List.nodup_append.mp houtNd.2
  have hneU_up : ∀ v ∈ up.outsideNodes, v ≠ u := fun v hv eq => huNotSibsUp (List.mem_append_right _ (eq ▸ hv))
  have hneU_sib : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ∀ v ∈ treeNodes h ch.data, v ≠ u := fun f hf ch hch v hv eq =>
    huNotSibsUp (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, eq ▸ hv⟩⟩))
  have hneU_a : ∀ v ∈ treeNodes h a, v ≠ u := fun v hv eq =>
    Finset.disjoint_left.mp hm.liveDisj (List.mem_toFinset.mpr huOut) (List.mem_toFinset.mpr (eq ▸ hv))
  have hlive_up : ∀ v ∈ up.outsideNodes, v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hv))))
  have hlive_sib : ∀ f ∈ focus.path, ∀ ch ∈ frameItems f, ∀ v ∈ treeNodes h ch.data, v ∈ liveNodes := fun f hf ch hch v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, List.mem_flatMap.mpr ⟨ch, hch, hv⟩⟩)))))
  have hlive_a : ∀ v ∈ treeNodes h a, v ∈ liveNodes := fun v hv =>
    List.mem_toFinset.mp (hm.liveEq ▸ Finset.mem_union_right _ (List.mem_toFinset.mpr hv))
  have hnodeU' : NodeAt12 c addr loExt hiExt tickets owned' u (.ptr (pgSlot' u).root) (pgSlot' u).arenaW
      st1.arity st1.dir.low st1.dir.high := by
    simp only [pgSlot', Function.update_self, newSlot, st1]
    obtain ⟨r', rd', _, _, _⟩ := hkeepR rUrow hrURd
    have hr'Eq : r' = rUrow := by
      have hnotPg : addr u ∉ pgU.keys := fun m => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) m
      have hnotPg' : addr u ∉ pgU' := fun m => hnotPg (hpg'Keys ▸ Finmap.mem_keys.mpr m)
      simp only [owned', owned2, owned1] at rd'
      rw [Finmap.lookup_insert_of_ne _ hnU.hiNeAddr.symm, Finmap.lookup_insert_of_ne _ hnU.loNeAddr.symm,
        Finmap.lookup_union_right hnotPg', dropKeys_lookup, ite_eq_right hnotPg, hrURd] at rd'
      exact (Option.some.inj rd').symm
    subst r'
    exact ⟨⟨rUrow, rd', hrU0, hrU3, hrU4, hrU5, hrU6, hrU7, hrU8, hrU9, hrU11⟩,
      hloU_O2.mono (Finmap.lookup_insert_of_ne _ hnU.loNeHi), hhiU_O3,
      hnU.loNeHi, hnU.loNeAddr, hnU.hiNeAddr⟩
  have har1 : st1.arity = (pageItems q).length := by
    obtain ⟨pre, post, h1, h2⟩ := pageItems_close focus.path (.tip focus.entry) (.tip (RecordKeys.entry h a))
    rw [hclose] at h1
    have hl1 := congrArg List.length h1
    have hl2 := congrArg List.length h2
    simp only [pageItems, List.length_append, List.length_cons, List.length_nil] at hl1 hl2
    dsimp only [st1, q]; omega
  have hpgSubU' : ∀ i row, (pgSlot' u).rows.lookup i = some row → owned'.lookup i = some row := by
    intro i row rd
    simp only [pgSlot', Function.update_self, newSlot] at rd
    have hiIn : i ∈ pgU' := Finmap.mem_of_lookup_eq_some rd
    have hneHi : i ≠ hiExt u := fun eq => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ eq ▸ Finmap.mem_keys.mpr hiIn)
    have hneLo : i ≠ loExt u := fun eq => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr u huLive) (by simp) (hpg'Keys ▸ eq ▸ Finmap.mem_keys.mpr hiIn)
    simp only [owned', owned2, owned1]
    rw [Finmap.lookup_insert_of_ne _ hneHi, Finmap.lookup_insert_of_ne _ hneLo, Finmap.lookup_union_left hiIn, rd]
  have hfsLnk := pageLinked_close_frames focus.path (.tip focus.entry) (hclose.symm ▸ hlnkU)
  have hfsVal := pageValidKeys_close_frames focus.path (.tip focus.entry) (hclose.symm ▸ hvalU)
  have htreeU' : TreeAt12 c addr loExt hiExt pgSlot' tickets owned' extents' (h + 1) (u, st1) := by
    refine ⟨hnodeU', har1, by rw [hpubEq, Function.update_self],
      by simp only [pgSlot', Function.update_self, newSlot, st1]; exact hpg'At, hpgSubU', fun ch hch => ?_⟩
    have hperm := (pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))).mem_iff.mp hch
    rcases List.mem_append.mp hperm with hSib | hA
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib
      obtain ⟨h1, h2, _, _, htCh⟩ := hsibsU f hf ch hchF
      exact ⟨h1, h2, treeAt12_congr_full htCh (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v hv => Function.update_of_ne (hneU_sib f hf ch hchF v hv) ..)
        (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_sib f hf ch hchF v hv) ..)
        (fun v hv => hownUnchangedOutside v (hlive_sib f hf ch hchF v hv) (hneU_sib f hf ch hchF v hv))⟩
    · simp only [pageItems, List.mem_singleton] at hA; subst hA
      refine ⟨by cases h <;> rfl, by cases h <;> rfl, ?_⟩
      rw [entry_data_eq]
      exact treeAt12_congr_full htA (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
        (fun v hv => Function.update_of_ne (hneU_a v hv) ..)
        (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_a v hv) ..)
        (fun v hv => hownUnchangedOutside v (hlive_a v hv) (hneU_a v hv))
  have hlnkU' : treePageLinked (h + 1) (u, st1) := by
    refine ⟨pageLinked_close focus.path (.tip (RecordKeys.entry h a)) trivial
      (fun f hf => by cases f with | left r => exact hfsLnk _ hf | right l => exact hfsLnk _ hf), fun ch hch => ?_⟩
    have hperm := (pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))).mem_iff.mp hch
    rcases List.mem_append.mp hperm with hSib | hA
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib
      exact (hsibsU f hf ch hchF).2.2.1
    · simp only [pageItems, List.mem_singleton] at hA; subst hA; rw [entry_data_eq]; exact hlnkA
  have hvalU' : treeValidKeys tag (h + 1) (u, st1) := by
    refine ⟨pageValidKeys_close focus.path (.tip (RecordKeys.entry h a)) (treeValidKeys_entry hvalA)
      (fun f hf => by cases f with | left r => exact hfsVal _ hf | right l => exact hfsVal _ hf), fun ch hch => ?_⟩
    have hperm := (pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))).mem_iff.mp hch
    rcases List.mem_append.mp hperm with hSib | hA
    · obtain ⟨f, hf, hchF⟩ := List.mem_flatMap.mp hSib
      exact (hsibsU f hf ch hchF).2.2.2.1
    · simp only [pageItems, List.mem_singleton] at hA; subst hA; rw [entry_data_eq]; exact hvalA
  have hancUp' : AscentNodesOk c addr loExt hiExt pgSlot' tag tickets owned' extents' up :=
    hancUp.mono (fun _ _ => rfl) (fun _ _ => rfl) rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (fun v hv => Function.update_of_ne (hneU_up v hv) ..)
      (fun v hv => by rw [hpubEq]; exact Function.update_of_ne (hneU_up v hv) ..)
      (fun v hv => hownUnchangedOutside v (hlive_up v hv) (hneU_up v hv))
  -- Permutations for `liveEq`, `liveDisj`, `growthNd`
  have hqPerm : (treeNodes (h + 1) (u, st1)).Perm
      (u :: (focus.path.flatMap (fun f => (frameItems f).flatMap (fun c => treeNodes h c.data)) ++ treeNodes h a)) := by
    have hp := pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))
    have hf := hp.flatMap (f := fun c => treeNodes h c.data) (g := fun c => treeNodes h c.data) (fun _ _ => List.Perm.refl _)
    simp only [pageItems, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_assoc, entry_data_eq] at hf
    exact List.Perm.cons u hf
  have hgrowthNd' : (growthNodes (h + 1) b'.result).Nodup := by
    rw [hb'Eq]; dsimp only [growthNodes]; rw [hqPerm.nodup_iff]
    refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_append.mpr ⟨hndSibsUp.1, hm.growthNd, fun x hx1 y hy2 eq => ?_⟩⟩
    · rcases List.mem_append.mp hm with h1 | h2
      · exact huNotSibsUp (List.mem_append_left _ h1)
      · exact hneU_a u h2 rfl
    · exact Finset.disjoint_left.mp hm.liveDisj
        (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _ hx1)))
        (List.mem_toFinset.mpr (eq ▸ hy2))
  have hliveEq' : liveNodes.toFinset = up.outsideNodes.toFinset ∪ (growthNodes (h + 1) b'.result).toFinset := by
    rw [hm.liveEq, hb'Eq]; dsimp only [growthNodes]
    ext v; simp only [Finset.mem_union, List.mem_toFinset, hqPerm.mem_iff, AscentPath.outsideNodes,
      List.mem_cons, List.mem_append]
    constructor
    · rintro (((rfl | hS) | hU) | hA)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl hS))
      · exact .inl hU
      · exact .inr (.inr (.inr hA))
    · rintro (hU | rfl | hS | hA)
      · exact .inl (.inr hU)
      · exact .inl (.inl (.inl rfl))
      · exact .inl (.inl (.inr hS))
      · exact .inr hA
  have hliveDisj' : Disjoint up.outsideNodes.toFinset (growthNodes (h + 1) b'.result).toFinset := by
    rw [hb'Eq, Finset.disjoint_left]; intro v hv1 hv2
    dsimp only [growthNodes] at hv2
    have hvU := List.mem_toFinset.mp hv1
    have hvG := hqPerm.mem_iff.mp (List.mem_toFinset.mp hv2)
    rcases List.mem_cons.mp hvG with rfl | hSA
    · exact hneU_up v hvU rfl
    · rcases List.mem_append.mp hSA with hS | hA
      · exact hndSibsUp.2.2 v hS v hvU rfl
      · exact Finset.disjoint_left.mp hm.liveDisj
          (List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_right _ hvU)))
          (List.mem_toFinset.mpr hA)
  have hmid' : MidNavRep S c e addr loExt hiExt loBnd hiBnd tkAddr pgSlot' point tag tickets owned'
      resSet lineSet slot nodeArW lineArW nodeOrder lineOrder db bounds liveNodes rootPar
      up b' extents' :=
    ⟨hst', by rw [hb'Eq]; exact ⟨hlnkU', hvalU', htreeU'⟩, hancUp', hm.liveNd, hliveEq', hliveDisj',
      hgrowthNd', hndSibsUp.2.1, hm.liveFresh, hm.rootParLt⟩
  -- Sizes, costs, heap re-association, and registers
  have hs1Sz : s1.size = s.size := rfl
  have hsub1Sz : (Store.mk (s1.reg ∘ embPage S) s1.heap).size = s.size := rfl
  have hs2Sz : s2.size ≤ s.size := step2.output_size
  have hs3Sz : s3.size = s2.size := rfl
  have hs4Sz : s4.size = s3.size := by
    show s4.heap.keys.card = s3.heap.keys.card
    rw [hs4h, hs3HeapO1, rows_union_card hdisO2_FE, rows_union_card hdisO1_FE, hO2Keys]
  have hs5Sz : s5.size = s4.size := by
    show s5.heap.keys.card = s4.heap.keys.card
    rw [hs5h, hs4h, rows_union_card hdisO3_FE, rows_union_card hdisO2_FE, hO3Keys]
  have hcost1 : (ops [.assignment (.copy (nR S 0) (embPage S (pReg 0))),
           .assignment (.copy (nR S 1) (embPage S (pReg 2))),
           .assignment (.copy (nR S 12) (embPage S (pReg 3))),
           .read (nR S 12) 5 (embPage S (pReg 4)),
           .read (nR S 12) 6 (embPage S (pReg 5)),
           .assignment (.copy (nR S 19) (embPage S (pReg 19)))] : Script (NavRegs S) 12).cost ≤ 12 := by simp [ops, Script.cost]
  have hcost3 : (ops [.read (nR S 15) 0 (nR S 0),
           .read (nR S 0) 4 (nR S 1),
           .read (nR S 0) 5 (nR S 2),
           .read (nR S 15) 5 (nR S 3),
           .read (nR S 15) 6 (nR S 4)] : Script (NavRegs S) 12).cost ≤ 10 := by simp [ops, Script.cost]
  have hcost6 : (ops [.assignment (.copy (nR S 15) (nR S 12)),
           .assignment (.clear (nR S 13))] : Script (NavRegs S) 12).cost ≤ 4 := by simp [ops, Script.cost]
  have hdisR_O' : restStkRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp hdisO3_FE).1
  have hdisE_O' : evRows.Disjoint owned' := rows_disj_symm (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO3_FE).2).1
  have hdisO'_F : owned'.Disjoint frame := (rows_disj_union_right.mp (rows_disj_union_right.mp hdisO3_FE).2).2
  have htHeap : t.heap = restStkRows ∪ (evRows ∪ (owned' ∪ frame)) := by
    change s5.heap = _; rw [hs5h]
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
  have hiso' : PagesIsolated addr pgSlot' owned' resSet slot liveNodes := by
    intro v hv j row rd hjNF hjNotPg hjNeAddr f a0 hf
    have hpgKeysEqV : (pgSlot' v).rows.keys = (pgSlot v).rows.keys := by
      by_cases hvu : v = u
      · subst hvu; simp [pgSlot', newSlot, hpg'Keys, pgU]
      · simp [pgSlot', Function.update_of_ne hvu]
    rw [hpgKeysEqV] at hjNotPg ⊢
    have hpgVDisTk : Disjoint (pgSlot v).rows.keys tickets.keys :=
      (hm.inv.ticketsDisjStruct.mono_right (fun x hx => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨v, List.mem_toFinset.mpr hv, Finset.mem_union_right _ hx⟩)))).symm
    by_cases hjHi : j = hiExt u
    · subst j; exact fun hm0 => Finset.disjoint_left.mp hpgVDisTk hm0 (hhiU_O3.ptrs row rd (Fin.castAdd 4 f) a0 hf)
    · by_cases hjLo : j = loExt u
      · subst j
        have hloU_O3 : KeyOwned12 tickets owned' (loExt u) q.low :=
          hloU_O2.mono (Finmap.lookup_insert_of_ne _ hnU.loNeHi)
        exact fun hm0 => Finset.disjoint_left.mp hpgVDisTk hm0 (hloU_O3.ptrs row rd (Fin.castAdd 4 f) a0 hf)
      · by_cases hjPg : j ∈ pgU'
        · have hvu : v ≠ u := fun eq => hjNotPg (eq ▸ hpg'Keys ▸ Finmap.mem_keys.mpr hjPg)
          have rdPg : pgU'.lookup j = some row := by
            simp only [owned', owned2, owned1] at rd
            rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo, Finmap.lookup_union_left hjPg] at rd
          have hf10 : row (Fin.castAdd 2 (Fin.castAdd 4 f)) = .ptr a0 := by
            have : Fin.castAdd 2 (Fin.castAdd 4 f) = Fin.castAdd 6 f := Fin.ext rfl
            rwa [this]
          rcases hpg'At.tree.closed09 j (hpg'At.keys ▸ Finmap.mem_keys.mpr hjPg) row rdPg (Fin.castAdd 4 f) a0 hf10 with hInP | hInTk | ⟨e0, he0, rfl⟩
          · rw [← hpg'At.keys, hpg'Keys] at hInP
            exact fun hm0 => Finset.disjoint_left.mp (hm.inv.nodeOwnDisj u huLive v hv hvu.symm)
              (Finset.mem_union_right _ hInP) (Finset.mem_union_right _ hm0)
          · exact fun hm0 => Finset.disjoint_left.mp hpgVDisTk hm0 hInTk
          · have hvLive : nodeId h e0.data ∈ liveNodes := by
              have hperm := (pageItems_close_perm focus.path (.tip (RecordKeys.entry h a))).mem_iff.mp he0
              rw [← List.mem_toFinset, hm.liveEq, Finset.mem_union]
              rcases List.mem_append.mp hperm with hSib | hA
              · left; obtain ⟨fr, hfr, heFr⟩ := List.mem_flatMap.mp hSib
                exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_append_left _
                  (List.mem_flatMap.mpr ⟨fr, hfr, List.mem_flatMap.mpr ⟨e0, heFr, nodeId_mem_treeNodes h e0.data⟩⟩)))
              · right; simp only [pageItems, List.mem_singleton] at hA; subst hA
                rw [entry_data_eq]; exact List.mem_toFinset.mpr (nodeId_mem_treeNodes h a)
            by_cases heq : nodeId h e0.data = v
            · rw [heq]; exact fun hm0 => Finset.disjoint_left.mp (hm.inv.nodePageDisjHdr v hv) (by simp) hm0
            · exact fun hm0 => Finset.disjoint_left.mp (hm.inv.nodeOwnDisj _ hvLive v hv heq)
                (by simp [nodeOwnKeys]) (Finset.mem_union_right _ hm0)
        · have rdOld : owned.lookup j = some row := by
            have hnotPg : j ∉ pgU.keys := fun m => hjPg (Finmap.mem_keys.mp (hpg'Keys.symm ▸ m))
            simp only [owned', owned2, owned1] at rd
            rwa [Finmap.lookup_insert_of_ne _ hjHi, Finmap.lookup_insert_of_ne _ hjLo,
              Finmap.lookup_union_right hjPg, dropKeys_lookup, ite_eq_right hnotPg] at rd
          exact hiso v hv j row rdOld hjNF hjNotPg hjNeAddr f a0 hf
  refine ⟨t, pgSlot', owned', _,
    hfull.mono le_rfl (by simp only [max_le_iff]; rw [hsub1Sz]; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩),
    by omega, htHeap, hdisR_O', hdisE_O', hdisO'_F, hmid',
    fun v hv => Function.update_of_ne (hneU_up v hv) ..,
    fun v hv hvu => ⟨(hownUnchangedOutside v hv hvu).2.1, (hownUnchangedOutside v hv hvu).2.2.1⟩, hiso', hnf',
    by simp [t, Store.put, nR_eq_iff], by simp [t, Store.put], fun k hk => ?_⟩
  have h12 : k ≠ 12 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h13 : k ≠ 13 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h17 : k ≠ 17 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have h04 : k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 2 ∧ k ≠ 3 ∧ k ≠ 4 := by rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp [t, Store.put, nR_eq_iff, h12, h13, hs5Keep k h17, hs4Keep k h17, s3, h04.1, h04.2.1, h04.2.2.1, h04.2.2.2.1, h04.2.2.2.2, hs2_nR k]

end PutAscendOne

end DCH.Unified.Bootstrap.PolyNavPutStep
